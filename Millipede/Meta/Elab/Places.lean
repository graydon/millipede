module

public import Millipede.Meta.Elab.Context
public meta import Millipede.Meta.Elab.Context

@[expose] public meta section

/-! # Elaborator of `mp def`: places and the helpers of the translation of `do` statements. -/

namespace Millipede.Meta

open Lean Elab Command Term Meta

/-! ## Places -/

/-- The type of a place's selector target: its element type, its length and the selector that
applies. -/
def selOf (t : STy) : Option (STy × Expr × Name) :=
  match t with
  | .arr e n => some (e, n, `index)
  | .slots e n => some (e, n, `slot)
  | .slice e n => some (e, n, `slot)
  | _ => none

/-- The fields of a struct at the arguments `is` of its instance. A parameterised struct's field
types are stored with its parameters abstracted. -/
def fieldsAt (fs : Array FieldInfo) (is : Array Expr) : MetaM (Array FieldInfo) :=
  if is.isEmpty then pure fs else fs.mapM fun fi => do
    return { fi with ty := ← (fi.ty.mapExpr (·.instantiateRev is)).refresh }

/-- Field `f` of a place of type `t`. -/
def fieldOf (p : SPlace) (t : STy) (f : Name) (ref : Syntax) : M (SPlace × STy) := do
  match t with
  | .adt S _ _ is =>
    match lookupAdt (← getEnv) S with
    | some { kind := .struct fs _, .. } =>
      match (← fieldsAt fs is).find? (·.name == f) with
      | some fi => return (.field p (mkAppN (mkConst fi.lens) is) fi.idx fi.ty ref, fi.ty)
      | none => throwErrorAt ref "`{S}` has no field `{f}`"
    | _ => throwErrorAt ref "`{S}` is not a struct: it has no field `{f}`"
  | .pair a b =>
    if f == `fst || f == Name.mkSimple "1" then
      return (.field p (mkApp2 (mkConst ``Lens.fst) a.toTy b.toTy) 0 a ref, a)
    if f == `snd || f == Name.mkSimple "2" then
      return (.field p (mkApp2 (mkConst ``Lens.snd) a.toTy b.toTy) 1 b ref, b)
    throwErrorAt ref "a pair has the fields `fst` and `snd`, not `{f}`"
  | _ => throwErrorAt ref "type {t} has no field `{f}`"

/-- The place named by a dotted identifier, which is a local followed by fields. -/
def placeOfIdent (ctx : Ctx) (x : Syntax) : M (SPlace × STy) := do
  let comps := x.getId.components
  let some h := comps.head? | throwErrorAt x "expected a place"
  let some l := lookupLocal ctx h | throwErrorAt x "unknown variable `{h}`"
  let mut p := SPlace.var l.name x
  let mut t := l.ty
  for f in comps.tail do
    (p, t) ← fieldOf p t f x
  return (p, t)

/-- Whether `S` is a sealed struct, one whose Lean constructor is `private` to another module, as
in `structure S where private mk :: …`. Outside that module an `mp def` cannot build a value of
`S` or write its fields, so its values are unforgeable there, as the arena keys of
`Millipede/Lib/Pool.lean` are. -/
def sealedStruct (S : Name) : M Bool := do
  let env ← getEnv
  unless isStructure env S do return false
  -- An `import all` of the module makes the constructor accessible, and the struct stays sealed.
  let c := (getStructureCtor env S).name
  return isPrivateName c && (env.getModuleIdxFor? c).isSome

/-- Fail if `S` is sealed. -/
def requireUnsealed (ref : Syntax) (S : Name) (what : String) : M Unit := do
  if ← sealedStruct S then
    throwErrorAt ref "`{S}` is sealed (its constructor is private to its module): it cannot \
      {what} here"

/-- The struct that a derived field lens `S.f.lens` belongs to. -/
def lensStruct? (lens : Expr) : Option Name :=
  -- A parameterised struct's lens is applied to the struct's arguments.
  match lens.getAppFn with
  | .const n _ => match n with
    | .str (.str S _) "lens" => some S
    | _ => none
  | _ => none

/-- No field selector of `p` belongs to a sealed struct, since writing one would forge a value. -/
partial def requireUnsealedPath (p : SPlace) : M Unit := do
  match p with
  | .var _ _ => pure ()
  | .field q lens _ _ ref =>
    if let some S := lensStruct? lens then requireUnsealed ref S "have its fields written"
    requireUnsealedPath q
  | .index q _ _ | .slot q _ _ | .range q _ _ _ | .elem q _ _ | .pair2 q _ _ _ =>
    requireUnsealedPath q

/-- The root local of a place may be written, being a `let mut`, a `&mut` reference or a loop
accumulator, and no field on the path belongs to a sealed struct. -/
def requireMutable (ctx : Ctx) (p : SPlace) (what : String) : M Unit := do
  requireUnsealedPath p
  let some l := lookupVar ctx p.root | throwErrorAt p.ref "unknown variable `{p.root}`"
  match l.kind with
  | .ownMut | .mut => pure ()
  | .shr => throwErrorAt p.ref "cannot {what} through the shared reference `{l.srcName}`"
  | .own => throwErrorAt p.ref "`{l.srcName}` is not mutable: declare it with `let mut` (or take \
      it as `&mut`) to {what} it"
  -- The slice under a cursor is written only through the cursor while the cursor is in scope.
  unless (rootRef p).isOfKind cursorRootKind do
    if let some c := ctx.find? (·.cursor? == some p.root) then
      throwErrorAt p.ref "cannot {what} `{l.srcName}` while the cursor `{c.srcName.getPrefix}` \
        over it is in scope: write through the cursor"
where
  rootRef : SPlace → Syntax
    | .var _ r => r
    | .field q .. | .index q .. | .slot q .. | .range q .. | .elem q .. | .pair2 q .. => rootRef q

/-- Whether a surface type is `UInt8`. A byte is computed on and compared through the conversions
`Prim.zext8` and `Prim.trunc8`. -/
def STy.isU8 : STy → Bool
  | .other _ c _ _ => c.isConstOf ``UInt8
  | _ => false

/-- The surface type `UInt8`. -/
def u8STy : M STy := do
  let some t ← (exprToSTy (mkConst ``UInt8) : MetaM _) | throwError "internal: no `Data UInt8`"
  return t

/-- The atom of the numeral `v`, which is a byte where a `UInt8` is expected, a size where a
`usize` is expected and a word otherwise, and must fit. A size must be below `2^32`. -/
def numAtom (stx : Syntax) (v : Nat) (exp? : Option STy) : M (SAtom × STy) := do
  if let some t := exp? then
    if t.isU8 then
      unless v < 256 do throwErrorAt stx "literal {v} does not fit in UInt8"
      return (.lit t (toExpr (UInt8.ofNat v)), t)
    if t == .usize then
      -- A larger size fits only on a 64-bit target, so it is converted with its obligation.
      -- The seeded bug `size-lit-wide` admits every 64-bit literal as a size, which
      -- Tests/Usize.lean catches.
      unless v < (if ← doMutant "size-lit-wide" then 2 ^ 64 else 2 ^ 32) do
        throwErrorAt stx "the size literal {v} is above 2^32 - 1, the largest \
        size on every target; write `({v} : UInt64).toUsize`, whose obligation holds when \
        `Word.max = 2^64 - 1`"
      return (.lit .usize (wordLit v), .usize)
  unless v < 2 ^ 64 do throwErrorAt stx "literal {v} does not fit in UInt64"
  expect stx exp? .u64
  return (.lit .u64 (toExpr (UInt64.ofNat v)), .u64)

/-- The code of a character literal, which must be ASCII so that it is one byte. -/
def charCode (stx : Syntax) : M Nat := do
  let some c := stx.isCharLit? | throwErrorAt stx "expected a character literal"
  unless c.val < 128 do
    throwErrorAt stx "the character {repr c} is not ASCII: a character literal in `mp def` is \
      one byte"
  -- The seeded bug `char-off-by-one` gives each character the next code.
  return if ← doMutant "char-off-by-one" then c.val.toNat + 1 else c.val.toNat

/-- A source name for the temporary `x`, by which syntax that the elaborator writes refers to it.
It is one component, so that it can be the root of a place. -/
def tempSrc (x : Name) : Name := Name.mkSimple ((x.toString (escape := false)).replace "." "_")

/-- An identifier for the atom `a` of type `t`, by which syntax that the elaborator writes can
refer to it. It is the atom's variable when that is in scope under its own name. A temporary that
`elabAtom` bound for a compound operand is added to the context, and a literal is bound to a new
temporary. -/
def atomIdent (ctx : Ctx) (ref : Syntax) (a : SAtom) (t : STy) : M (Binds × Ctx × Syntax) := do
  let temp : M (Binds × Ctx × Syntax) := do
    let x ← fresh
    return (#[(x, t, .atom a)], { name := x, src := tempSrc x, ty := t } :: ctx,
      mkIdentFrom ref (tempSrc x))
  match a with
  | .var n _ =>
    match lookupVar ctx n with
    | some l => if (lookupLocal ctx l.srcName).map (·.name) == some n
        then return (#[], ctx, mkIdentFrom ref l.srcName) else temp
    | none => return (#[], { name := n, src := tempSrc n, ty := t } :: ctx, mkIdentFrom ref (tempSrc n))
  | _ => temp

/-- Whether `stx` is a range `lo...<hi` or `lo...hi`, which excludes its upper bound. -/
def isExclRange (stx : Syntax) : Bool :=
  stx.getKind == `Std.«term_...<_» || stx.getKind == `Std.«term_..._»

/-- Whether `stx` is a numeral or a character literal, whose type follows the other operand. -/
def isNumLit (stx : Syntax) : Bool := stx.isNatLit?.isSome || stx.isCharLit?.isSome

/-- A global Lean constant of type `UInt64` or `UInt8` without parameters, such as
`def maxTarget : UInt64 := 64`, as a literal whose value is the constant. -/
def constAtom? (x : Syntax) : M (Option (SAtom × STy)) := do
  let some cn ← (try some <$> resolveGlobalConstNoOverload x catch _ => pure none) | return none
  let some (.defnInfo d) := (← getEnv).find? cn | return none
  unless d.levelParams.isEmpty do return none
  -- The seeded bug `const-zero` reads every constant as zero.
  let v := if ← doMutant "const-zero" then none else some (Lean.mkConst cn)
  if d.type == Lean.mkConst ``UInt64 then
    return some (.lit .u64 (v.getD (toExpr (0 : UInt64))), .u64)
  if d.type == Lean.mkConst ``UInt8 then
    return some (.lit (← u8STy) (v.getD (toExpr (0 : UInt8))), ← u8STy)
  return none

/-- The primitive `zext8 : [U8] → U64` at the surface. -/
def zext8Info (u8 : STy) : PrimInfo := ⟨``Prim.zext8, [u8], .u64⟩
/-- The primitive `trunc8 : [U64] → U8` at the surface. -/
def trunc8Info (u8 : STy) : PrimInfo := ⟨``Prim.trunc8, [.u64], u8⟩

/-- Reads a loop bound written as a size expression, which is a numeric literal, a Lean constant
of type `Nat`, the length `s.len` of a slice view `s : [T; N]`, or `+ - * / %` of those, where `/`
and `%` take a positive literal. The expression has `Nat` meaning, so `-` truncates at 0.

The result is a static bound on the loop's iteration count, whether the expression depends on
run-time lengths, and the expression `e` to evaluate at run time as a `UInt64`, so that the loop
runs `bound` iterations with the condition `i < e`. In `e` every static subexpression is replaced
by its numeral and a dynamic `a - b` becomes `if b ≤ a then a -% b else 0`. Every subexpression's
static bound is below `2 ^ 64`, so no `UInt64` operation of `e` wraps, and `e` uses the wrapping
forms, which carry no obligation. -/
partial def sizeBound (ctx : Ctx) (stx : Term) : M (Option (Expr × Bool × Term)) := do
  go stx
where
  ok (n : Nat) (dyn : Bool) (e : Term) : M (Option (Expr × Bool × Term)) :=
    return if n < 2 ^ 64 then some (toExpr n, dyn, if dyn then e else Syntax.mkNumLit (toString n))
      else none
  /-- An open bound of a generic definition, such as `n` or `2 * n` over size variables. It has
  no run-time length in it. -/
  sym (e : Expr) (stx : Term) : M (Option (Expr × Bool × Term)) := return some (e, false, stx)
  go (stx : Term) : M (Option (Expr × Bool × Term)) := do
  match stx with
  | `(($e)) => go e
  | `($n:num) => ok n.getNat false stx
  | `($x:ident) =>
    match x.getId, viewLen? ctx x.getId with
    | .str v _, some _ => match (lookupLocal ctx v).map (·.ty) with
      | some (STy.slice _ m) =>
        -- The length is a size, and the run-time bound is a word.
        let w ← `(($stx).$(mkIdent `toUInt64):ident)
        match STy.natOf? m with
        | some m => ok m true w
        -- For a slice of a generic length, the length variable is the static cap.
        | none => return some (m, true, w)
      | _ => return none
    | _, _ =>
      if (lookupLocal ctx x.getId).isSome then return none
      -- A size variable of a generic definition, declared as `variable (n : Nat)`.
      if let some d := (← getLCtx).findFromUserName? x.getId then
        if (← instantiateMVars d.type) == Lean.mkConst ``Nat then return ← sym d.toExpr stx
        return none
      -- A size parameter, which is a Lean constant of type `Nat` that evaluates to a numeral.
      let some cn ← (try some <$> resolveGlobalConstNoOverload x catch _ => pure none)
        | return none
      let some c := (← getEnv).find? cn | return none
      unless c.type == Lean.mkConst ``Nat do return none
      let e ← (Meta.reduce (Lean.mkConst cn) : MetaM _)
      let some v ← (Meta.evalNat e).run | return none
      ok v false stx
  | `($a + $b) => do
    let (some (x, p, a'), some (y, q, b')) := (← go a, ← go b) | return none
    match STy.natOf? x, STy.natOf? y with
    | some x, some y => ok (x + y) (p || q) (← `(($a' +% $b')))
    | _, _ => if p || q then return none else sym (← mkAppM ``HAdd.hAdd #[x, y]) stx
  | `($a * $b) => do
    let (some (x, p, a'), some (y, q, b')) := (← go a, ← go b) | return none
    match STy.natOf? x, STy.natOf? y with
    | some x, some y => ok (x * y) (p || q) (← `(($a' *% $b')))
    | _, _ => if p || q then return none else sym (← mkAppM ``HMul.hMul #[x, y]) stx
  | `($a - $b) => do
    let (some (x, p, a'), some (y, q, b')) := (← go a, ← go b) | return none
    match STy.natOf? x, STy.natOf? y with
    | some x, some y =>
      -- A dynamic difference is at most `x`, since it truncates; a static one is the `Nat`
      -- difference.
      ok (if p || q then x else x - y) (p || q)
        (← `((if $b' ≤ $a' then $a' -% $b' else 0)))
    | _, _ => if p || q then return none else sym (← mkAppM ``HSub.hSub #[x, y]) stx
  | `($a / $b) => match b.raw.isNatLit? with
    | some k => if k == 0 then return none else do
        let some (x, p, a') ← go a | return none
        match STy.natOf? x with
        | some x => ok (x / k) p (← `(($a' / $b)))
        | none => if p then return none else sym (← mkAppM ``HDiv.hDiv #[x, toExpr k]) stx
    | none => return none
  | `($a % $b) => match b.raw.isNatLit? with
    | some k => if k == 0 then return none else do
        let some (x, p, a') ← go a | return none
        match STy.natOf? x with
        | some x => ok (if p then min x (k - 1) else x % k) p (← `(($a' % $b)))
        | none => if p then return none else sym (← mkAppM ``HMod.hMod #[x, toExpr k]) stx
    | none => return none
  | _ => return none

/-! ## Helpers of the translation of `do` statements -/


/-- A size term over the variables of a generic definition, as in `Slots.empty n` or
`Vector.replicate W v`, taken as the `Nat` term written. -/
def sizeTerm (stx : Syntax) : M Expr := do
  let e ← Term.elabTermEnsuringType stx (mkConst ``Nat)
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  unless e.hasFVar && !e.hasMVar do
    throwErrorAt stx "the length must be a numeral or a size variable"
  return e

/-- The unit value. -/
def unitAtom : SAtom := .lit .unit (mkConst ``Unit.unit)

/-- The innermost loop around a statement. `acc : accTy` is Core's accumulator, and `user` says
whether it is a variable of the program, whose assignment at the end of an iteration is the
iteration's value. `brk?` is the loop's `break` flag, present when a `break` other than the
leading `if c then break` sets one. -/
structure LoopJ where
  acc : Name
  accTy : STy
  user : Bool := false
  brk? : Option Name := none

/-- Where the jumps of a statement go. `ret?` is the function's result type, present where
`return` is allowed, which is in the body of an `mp def` but not in a nested `do` term.
`retVars?` holds the flag and value of a `return` inside a loop, and `loop?` the innermost
loop. -/
structure DoJ where
  ret? : Option STy := none
  retVars? : Option (Name × Name) := none
  loop? : Option LoopJ := none
  /-- Inside a statement that `joinStmt` joins and that jumps, a jump ends the statement with
  `true`, after setting `rv` to the value of a `return` outside a loop. The end of a branch that
  continues is `false`, and the join tests the flag. -/
  join? : Option (Option Name) := none
  /-- The loop enclosing the innermost one, used only by the seeded bug `inner-break-outer`. -/
  outer? : Option LoopJ := none

/-- The end of an iteration of the loop `l`: its accumulator's value. -/
def endOf (l : LoopJ) : AExp := .atom (if l.accTy == .unit then unitAtom else .var l.acc .missing)

/-- The literal `b`. -/
def boolAtom (b : Bool) : SAtom := .lit .bool (toExpr b)

/-- The end of a jump, which is `true` inside a joined statement and otherwise the end of the
innermost loop's iteration. -/
def jumpEnd (j : DoJ) : AExp × STy :=
  if j.join?.isSome then (.atom (boolAtom true), .bool) else match j.loop? with
    | some l => (endOf l, l.accTy)
    | none => (.atom unitAtom, .unit)

/-- The variable a jump writes, such as a flag or the result of a `return`, as the context names
it. A joined statement writes copies, which keep the original's name as their source name. -/
def ctxVar (ctx : Ctx) (z : Name) : Name := ((lookupLocal ctx z).map (·.name)).getD z

/-- The elements of a `doSeq`, indented or bracketed. -/
def doSeqItems (seq : Syntax) : List Syntax :=
  let items := if seq.getKind == ``Lean.Parser.Term.doSeqBracketed then seq[1] else seq[0]
  items.getArgs.toList.map (·[0])

/-- The arms `if c then s (else if c then s)*` and the `else` block of a `doIf`. -/
def doIfParts (stx : Syntax) : M (List (Syntax × Syntax) × Option Syntax) := do
  let cond (c : Syntax) : M Syntax := do
    unless c.getKind == ``Lean.Parser.Term.doIfProp && c[0].isNone do
      throwErrorAt c "`if let` and `if h : c` are not supported in `mp def`"
    return c[1]
  let mut arms := [(← cond stx[1], stx[3])]
  for g in stx[4].getArgs do
    arms := arms ++ [(← cond g[1], g[3])]
  return (arms, if stx[5].isNone then none else some stx[5][1])

/-- The negation of a loop's exit test `c`, where `if c then break` leads the body. The negation
of `!d` is `d` and that of a comparison is the opposite comparison, so `if i ≥ n then break` gives
the loop condition `i < n` itself. Anything else becomes `!(c)`. -/
partial def negCond (c : Syntax) : M Syntax := do
  if ← doMutant "neg-cond" then return c
  match c with
  | `(($d)) => negCond d
  | `(!$d) => pure d
  | `($a == $b) => `($a != $b)
  | `($a != $b) => `($a == $b)
  | `($a ≠ $b) => `($a == $b)
  | `($a < $b) => `($a ≥ $b)
  | `($a ≤ $b) => `($a > $b)
  | `($a > $b) => `($a ≤ $b)
  | `($a ≥ $b) => `($a < $b)
  | _ => `(!($(⟨c⟩)))

/-- Whether `stx` contains a jump of kind `k` for the loop around it. A jump inside a nested `do`
term does not count, nor, when `intoLoops` is false, one inside an inner loop. -/
partial def hasJump (k : Name) (intoLoops : Bool) (stx : Syntax) : Bool :=
  if stx.getKind == k then true
  else if stx.getKind == ``Lean.Parser.Term.do then false
  else if !intoLoops && stx.getKind == ``Lean.Parser.Term.doFor then false
  else stx.getArgs.any (hasJump k intoLoops)

/-- Whether a statement leaves its block by a `break`, `continue` or `return` on some path. -/
def jumps (stx : Syntax) : Bool :=
  hasJump ``Lean.Parser.Term.doBreak false stx || hasJump ``Lean.Parser.Term.doContinue false stx ||
    hasJump ``Lean.Parser.Term.doReturn true stx

/-- Whether the statements `items` end on every path by assigning the variable `x` or by a jump.
Then `x` can be the loop's accumulator, since the assignment ending an iteration is its value. -/
partial def endsAssigning (x : Name) (items : List Syntax) : Bool :=
  match items.getLast? with
  | none => false
  | some it =>
    match it.getKind with
    | ``Lean.Parser.Term.doReassign =>
      it[0].getKind == ``Lean.Parser.Term.letIdDeclNoBinders && it[0][0][0].getId == x
    | ``Lean.Parser.Term.doBreak | ``Lean.Parser.Term.doContinue | ``Lean.Parser.Term.doReturn =>
      true
    | ``Lean.Parser.Term.doIf =>
      -- A missing `else` keeps `x`, so `if c then x := e` ends an accumulating iteration.
      endsAssigning x (doSeqItems it[3]) &&
        it[4].getArgs.all (fun g => endsAssigning x (doSeqItems g[3])) &&
        (it[5].isNone || endsAssigning x (doSeqItems it[5][1]))
    | ``Lean.Parser.Term.doMatch =>
      it[6][0].getArgs.all fun alt => endsAssigning x (doSeqItems alt[3])
    | ``Lean.Parser.Term.doNested => endsAssigning x (doSeqItems it[1])
    | _ => false

/-- The root names of the places that the statements of `stx` assign, as in `x := e`, `x.f := e`
or `x[i] := e`, outside any nested `do` term. -/
partial def assignedRoots (stx : Syntax) : List Name :=
  if stx.getKind == ``Lean.Parser.Term.do then [] else
  if stx.getKind == ``Lean.Parser.Term.doReassign then
    let d := stx[0]
    let lhs := if d.getKind == ``Lean.Parser.Term.letIdDeclNoBinders then d[0][0] else d[0]
    root lhs :: assignedRoots d[4]
  else stx.getArgs.toList.flatMap assignedRoots
where
  root (s : Syntax) : Name :=
    if s.isIdent then s.getId.getRoot else if s.getNumArgs > 0 then root s[0] else .anonymous

/-- Whether the statements `items` leave their block by a jump on every path. -/
partial def alwaysJumps (items : List Syntax) : Bool :=
  match items.getLast? with
  | none => false
  | some it =>
    match it.getKind with
    | ``Lean.Parser.Term.doBreak | ``Lean.Parser.Term.doContinue | ``Lean.Parser.Term.doReturn =>
      true
    | ``Lean.Parser.Term.doIf =>
      alwaysJumps (doSeqItems it[3]) && it[4].getArgs.all (fun g => alwaysJumps (doSeqItems g[3])) &&
        !it[5].isNone && alwaysJumps (doSeqItems it[5][1])
    | ``Lean.Parser.Term.doMatch => it[6][0].getArgs.all fun alt => alwaysJumps (doSeqItems alt[3])
    | ``Lean.Parser.Term.doNested => alwaysJumps (doSeqItems it[1])
    | _ => false

/-- How many copies of the rest of the block a statement `if` or `match` would hold if the rest
were put at the end of each branch. That is one per branch that does not always jump, and a
missing `else` is such a branch. A `match` over three or more constructors counts one more,
because `elabEnumMatch` elaborates its last arm into two `case` branches. -/
def contArms (it : Syntax) : Nat :=
  let n (seq : Syntax) : Nat := if alwaysJumps (doSeqItems seq) then 0 else 1
  if it.getKind == ``Lean.Parser.Term.doIf then
    n it[3] + (it[4].getArgs.map (fun g => n g[3])).sum + (if it[5].isNone then 1 else n it[5][1])
  else
    let alts := it[6][0].getArgs
    let c := (alts.map fun alt => n alt[3]).sum
    if alts.size ≥ 3 && c > 0 then c + 1 else c

/-- Whether `stx` is `()`. -/
def isUnitLit (stx : Syntax) : Bool :=
  match stx with
  | `(()) => true
  | _ => false

/-- The initial value of the result of a `return` inside a loop, which is read only after the
`return` has set it. -/
def defaultAtom (ref : Syntax) (t : STy) : M SAtom := do
  match t with
  | .u64 => return .lit .u64 (toExpr (0 : UInt64))
  | .usize => return .lit .usize (wordLit 0)
  | .bool => return .lit .bool (toExpr false)
  | .unit => return unitAtom
  | _ =>
    if t.linear then
      throwErrorAt ref "a `return` inside a loop needs a result type that is not linear: the \
        result is kept in a variable until the loop ends (here {t})"
    let some inst ← synthInstance? (mkApp (mkConst ``Inhabited [1]) t.carrier)
      | throwErrorAt ref "a `return` inside a loop needs an `Inhabited` result type (the result \
          is kept in a variable until the loop ends); {t} has none"
    return .lit t (mkApp2 (mkConst ``Inhabited.default [1]) t.carrier inst)

/-- The largest continuation, counted in `AExp` nodes and with no branch, that a statement `if` or
`match` copies into each branch instead of joining after it. -/
def joinCopyLimit : Nat := 8

/-- The place `y.2.2…2.1` of component `j` of `y : (h, (t₀, (t₁, … ())))`. -/
def tupCompPlace (y : Name) (h : STy) (tys : List STy) (j : Nat) : SPlace :=
  let t := tupX tys
  let p0 := SPlace.field (.var y .missing) (mkApp2 (mkConst ``Lens.snd) h.toTy t.toTy) 1 t
    .missing
  go p0 tys j
where
  go (p : SPlace) : List STy → Nat → SPlace
    | [], _ => p
    | t :: ts, 0 => .field p (mkApp2 (mkConst ``Lens.fst) t.toTy (tupX ts).toTy) 0 t .missing
    | t :: ts, j + 1 => go (.field p (mkApp2 (mkConst ``Lens.snd) t.toTy (tupX ts).toTy) 1
        (tupX ts) .missing) ts j

/-- A type whose values take one word. A join copies the variables of such types. -/
def STy.slotSized : STy → Bool
  | .u64 | .usize | .bool | .unit | .qty .. => true
  | t => t.isU8

/-- The size budget of a statement `if` or `match` with the rest of its block, in `AExp` nodes. -/
def stmtBudget : Nat := 100000

/-- Refuse a statement whose translation exceeds `stmtBudget`. -/
def checkBudget (ref : Syntax) (r : AExp × STy) : M (AExp × STy) := do
  let n := r.1.size.1
  if n > stmtBudget then
    throwErrorAt ref "this statement and the rest of its block translate to {n} nodes, more than \
      the limit of {stmtBudget}: split the function into smaller ones"
  return r

/-- A statement `if` or `match` followed by the rest of its block `next`. `stmt j c false` builds
the statement in the context `c` with `next` at the end of each branch, and `stmt j c true` puts
the end of a joined branch there, which is `()`, or `false` when the statement jumps.

A continuation that branches or is larger than `joinCopyLimit` is elaborated once, after a join
`let y := (let z' := z; …; stmt; (v, (z', …))); z := y.2.1; …; next`, where `z, …` are the outer
variables the statement writes. The value of a `let` writes nothing bound outside it, so the
statement writes the copies `z'` and hands their final values back in a tuple, and they are
assigned to `z, …` before the rest. A statement that jumps is joined the same way. Inside it a
jump sets its flags and ends the statement with `v = true`, a branch that continues ends with
`v = false`, and after the join `if y.1 then e else next` takes the jump. Here `e` is the end of
the loop's iteration, the variable `rv` that a `return` outside a loop sets before the join, or
`true` in an enclosing joined statement. A small continuation, or a statement that writes a
reference or a linear variable or moves a linear variable, is copied into each branch instead. -/
def joinStmt (j : DoJ) (ctx : Ctx) (ref : Syntax) (jumping : Bool)
    (stmt : DoJ → Ctx → Bool → M (AExp × STy)) (next : M (AExp × STy)) : M (AExp × STy) := do
  let n0 ← get
  let s0 ← Term.saveState
  let copy : M (AExp × STy) := do set n0; s0.restore; checkBudget ref (← stmt j ctx false)
  -- For a statement that jumps, where its jumps go and the variable of a `return` outside a loop.
  let (jj, rv?) ← if !jumping || j.join?.isSome then pure (j, none) else
    if j.loop?.isSome then pure ({ j with join? := some none }, none) else do
      let some rt := j.ret? | return ← copy
      let d? ← try some <$> defaultAtom ref rt catch _ => pure none
      let some d := d? | return ← copy
      let rv ← fresh
      pure ({ j with join? := some (some rv) }, some (rv, rt, d))
  let ctxS := match rv? with
    | some (rv, rt, _) => { name := rv, ty := rt, kind := .ownMut : Local } :: ctx
    | none => ctx
  -- The outer variables the statement writes.
  let s1 ← Term.saveState
  -- A statement that can only be copied may fail to elaborate as a joined one.
  let some (sa, _) ← try some <$> stmt jj ctxS true catch _ => pure none
    | return ← copy
  s1.restore
  let names := sa.writes.foldl (fun l z =>
    if l.contains z || (lookupVar ctxS z).isNone then l else l ++ [z]) []
  let outer ← names.mapM fun z => do
    let some l := lookupVar ctxS z | throwErrorAt ref "internal error: unbound `{z}`"
    pure l
  if outer.any (fun l => l.ty.linear || l.kind != .ownMut) ||
      ctx.any (fun l => l.ty.linear && sa.atomVars.contains l.name) then
    return ← copy
  let (ka, kt) ← next
  let (sz, br) := ka.size
  if !br && sz ≤ joinCopyLimit then return ← copy
  -- One variable larger than a word is written in place, through a `&mut` borrow `r` of it
  -- around the statement, and the others are copied.
  let big : Option Local := match outer.filter (fun l => !l.ty.slotSized) with
    | [b] => some b
    | _ => none
  let outer : List Local := match big with
    | some b => outer.filter (fun l => l.name != b.name)
    | none => outer
  let rb? ← big.mapM fun b => do
    pure ({ name := ← fresh, src := b.srcName, ty := b.ty, kind := .mut,
            len? := placeLen? ctxS (.var b.name .missing) } : Local)
  -- The statement again, writing the copies.
  let copies ← outer.mapM fun l => do pure (l, { l with name := ← fresh, src := l.srcName })
  let ctx' := rb?.toList ++ copies.map (·.2) ++ ctxS
  let (sa, _) ← stmt jj ctx' true
  let carried := copies.map fun (_, c) => (c.name, c.ty)
  let h : STy := if jumping then .bool else .unit
  let sa ← mapTail sa h fun a => tupleE h a carried
  let sa := copies.foldr (fun (l, c) e => .let_ c.name .missing c.ty (.atom (.var l.name .missing)) e) sa
  let y ← fresh
  let tys := carried.map (·.2)
  -- After the join, the jump or the rest.
  let ka ← if !jumping || (← doMutant "jump-join-lost") then pure ka else do
    let tail : AExp := match j.join?, j.loop?, rv? with
      | some _, _, _ => .atom (boolAtom true)
      | none, some l, _ => endOf l
      | none, none, some (rv, _, _) => .atom (.var rv .missing)
      | none, none, none => ka
    let f ← fresh
    let fp := SPlace.field (.var y .missing) (mkApp2 (mkConst ``Lens.fst) h.toTy (tupX tys).toTy) 0
      h .missing
    pure (.let_ f .missing .bool (.read ref fp .bool) (.ite ref (.var f .missing) tail ka))
  let back ← if ← doMutant "join-lost" then pure ka else
    (outer.zipIdx).foldrM (init := ka) fun (l, j) k => do
      let v ← fresh
      return .let_ v .missing l.ty (.read ref (tupCompPlace y h tys j) l.ty)
        (.assign ref (.var l.name .missing) l.ty (.var v .missing) k)
  let u := STy.pair h (tupX tys)
  let e ← match big, rb? with
    | some b, some rb =>
      let body ← mapTail sa u fun a => pure (mkPairE u b.ty a (.var rb.name .missing))
      pure (AExp.borrow ref true (.var b.name .missing) b.ty rb.name ref body u y back)
    | _, _ => pure (AExp.let_ y ref u sa back)
  let e := match rv? with
    | some (rv, rt, d) => .let_ rv .missing rt (.atom d) e
    | none => e
  checkBudget ref (e, kt)


end Millipede.Meta
