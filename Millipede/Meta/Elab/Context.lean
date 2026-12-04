module

public import Lean
public import Millipede.Meta.ANF
public import Millipede.Meta.Syntax
public import Millipede.Meta.Derive
public import Millipede.Meta.Units
public import Millipede.Meta.Overflow
public import Millipede.Meta.NatContract
public import Millipede.Meta.Analyse
public import Millipede.Meta.Cap
public import Millipede.Core.SiteFacts
public import Millipede.Core.CloseCoh
public meta import Millipede.Meta.ANF
public meta import Millipede.Meta.Syntax
public meta import Millipede.Meta.Derive
public meta import Millipede.Meta.Units
public meta import Millipede.Meta.Overflow
public meta import Millipede.Meta.NatContract
public meta import Millipede.Meta.Analyse
public meta import Millipede.Meta.Cap
public meta import Millipede.Core.SiteFacts
public meta import Millipede.Core.CloseCoh


@[expose] public meta section

/-! # Elaborator of `mp def`: contexts, names of loop states, types and names. -/

namespace Millipede.Meta

open Lean Elab Command Term Meta


/-- The `mp def`s of this file whose elaboration failed, so that a caller's error can say that
`f` was not defined because of an earlier error. -/
initialize failedDefs : IO.Ref NameSet ← IO.mkRef {}

/-! ## Contexts -/

/-- How a local may be used: as an immutable `let` or parameter, a `let mut` or loop accumulator,
a `&` reference or a `&mut` reference. -/
inductive LKind where
  | own
  | ownMut
  | shr
  | mut
deriving BEq, Inhabited

/-- A local variable of the elaborator. -/
structure Local where
  /-- The name of the variable in the ANF term. -/
  name : Name
  /-- The source name, when it differs from `name`. A binder that shadows a variable in scope is
  renamed, so that a continuation elaborated outside its scope cannot be captured by it. -/
  src : Name := .anonymous
  ty : STy
  kind : LKind := .own
  /-- For a loop counter, the loop bound, which the counter stays below. -/
  bound : Option Expr := none
  /-- For a slice parameter or slice borrow, its length `r.len`. That is the hidden parameter
  `s.len` of a slice parameter, or the length atom of the borrowed slice. -/
  len? : Option SAtom := none
  /-- For the upper bound `x.hi` of a cursor `x`, the variable of the slice the cursor views. -/
  cursor? : Option Name := none
deriving Inhabited

/-- A typing context, innermost (de Bruijn index 0) first. -/
abbrev Ctx := List Local

/-- The source name of a local. -/
def Local.srcName (l : Local) : Name := if l.src.isAnonymous then l.name else l.src

/-- Look up a local variable by its source name. -/
def lookupLocal (ctx : Ctx) (n : Name) : Option Local := ctx.find? (·.srcName == n)

/-- Look up a local variable by its name in the ANF term. -/
def lookupVar (ctx : Ctx) (n : Name) : Option Local := ctx.find? (·.name == n)

/-- The length of a slice place, which is the length atom of `a[lo...<hi]` or the length of a view
binder. -/
def placeLen? (ctx : Ctx) : SPlace → Option SAtom
  | .range _ _ len _ => some len
  | .var v _ => (lookupVar ctx v).bind (·.len?)
  | _ => none

/-- The length `r.len` of a slice view `r` in scope. -/
def viewLen? (ctx : Ctx) (n : Name) : Option SAtom :=
  match n with
  | .str v "len" => (lookupLocal ctx v).bind (·.len?)
  | _ => none

/-- The upper-bound variable `x.hi` of the cursor `x` in scope. A variable named `x` bound after
the cursor hides it. -/
def cursorOf? (ctx : Ctx) (x : Name) : Option Local :=
  (ctx.findSome? fun l =>
    if l.srcName == x then some none
    else if l.srcName == .str x "hi" && l.cursor?.isSome then some (some l)
    else none).join

/-- The cursor and the field of `x.len` or `x.offset` for a cursor `x` in scope. -/
def cursorField? (ctx : Ctx) (n : Name) : Option (Name × String) :=
  match n with
  | .str c f => if (f == "len" || f == "offset") && (cursorOf? ctx c).isSome then some (c, f)
    else none
  | _ => none

/-- The kind of the node that wraps the root of a place built from a cursor. A write through the
cursor is allowed, while a write that names the root directly is refused while the cursor is in
scope. -/
def cursorRootKind : SyntaxNodeKind := `Millipede.Meta.cursorRoot

/-- The hidden bound `x.lo` or `x.hi` of the cursor `x`, as an identifier. -/
def cursorId (ref : Syntax) (x : Name) (b : String) : Ident := mkIdentFrom ref (.str x b)

/-- The argument `&mut x` that passes the cursor `x` to a cursor parameter. -/
def cursorArg (ref : Syntax) (x : Name) : Syntax :=
  Syntax.node .none ``mpRefMut #[mkAtom "&mut ", mkIdentFrom ref x]

/-- The expansion of `x.len`, which is `x.hi - x.lo`, or of `x.offset`, which is `x.lo`. -/
def cursorFieldStx {m : Type → Type} [Monad m] [MonadQuotation m] (ref : Syntax) (x : Name)
    (f : String) : m Syntax := do
  if f == "len" then `(($(cursorId ref x "hi") - $(cursorId ref x "lo")))
  else return cursorId ref x "lo"

/-- The slice type `[T; n]` of the cursor type `cursor [T; n]`. Lean parses the cursor type as the
application of `cursor` to the slice type, so that `cursor` stays an ordinary identifier. -/
def cursorTy? (stx : Syntax) : Option Syntax :=
  if stx.getKind == ``Lean.Parser.Term.app && stx[0].isIdent && stx[0].getId == `cursor &&
      stx[1].getNumArgs == 1 && stx[1][0].getKind == ``mpSliceTy then some stx[1][0]
  else none

/-- The parameter `s` of the result type `view s`, which Lean parses as an application of `view`,
so that `view` stays an ordinary identifier. -/
def viewTy? (stx : Syntax) : Option Syntax :=
  if stx.getKind == ``Lean.Parser.Term.app && stx[0].isIdent && stx[0].getId == `view &&
      stx[1].getNumArgs == 1 && stx[1][0].isIdent then some stx[1][0]
  else none

/-- A cursor parameter `c` is passed as the slice `c.root` under it, the length of that slice and
the bounds `c.lo` and `c.hi`, which are `&mut usize` parameters, so the callee hands its narrowed
bounds back. These are the names of the slice and of the bounds. -/
def cursorRootParam? : Name → Option Name
  | .str (.str .anonymous c) "root" => some (.mkSimple c)
  | _ => none

/-- Whether parameter `k` of a function is the bound `c.lo` or `c.hi` of a cursor parameter `c`,
which a caller does not write. A source parameter name is a simple identifier, so only a cursor
gives a parameter this name. -/
def isCursorBound (ps : Array (Name × STy × PMode)) (k : Nat) : Bool :=
  match ps[k]? with
  | some (.str (.str .anonymous _) b, .usize, .mut) => b == "lo" || b == "hi"
  | _ => false

/-- The hidden length parameter of a slice parameter `s` is named `s.len`. -/
def lenParamName (s : Name) : Name := .str s "len"

/-- Whether parameter `k` is the hidden length of the slice parameter before it. -/
def isLenParam (ps : Array (Name × STy × PMode)) (k : Nat) : Bool :=
  match k with
  | 0 => false
  | k + 1 => match ps[k]?, ps[k + 1]? with
    | some (s, .slice _ _, m), some (l, .usize, .own) => m != .own && l == lenParamName s
    | _, _ => false

/-- Whether parameter `k` of a function is passed without an argument of its own: the length of a
slice parameter or a bound of a cursor parameter. -/
def isHiddenParam (ps : Array (Name × STy × PMode)) (k : Nat) : Bool :=
  isLenParam ps k || isCursorBound ps k

/-- The elaboration monad: a counter for fresh temporaries. -/
abbrev M := StateRefT Nat TermElabM

/-- A fresh temporary name; it cannot clash with source names. -/
def fresh : M Name := modifyGet fun n => (Name.mkNum `_mp_tmp n, n + 1)

/-- A bug seeded into the translation of `do` notation. Only the differential self-test sets it,
to show that the bug is caught. -/
register_option mp.selftest.publicEqns : Bool := {
  defValue := false
  descr := "test only: `mp def` leaves the equation lemmas of `f.exp` and `f` to Lean, which \
    exports them with the body, a seeded bug that scripts/check/modules-check.sh --selftest catches" }

register_option mp.selftest.badProof : String := {
  defValue := ""
  descr := "test only: give the generated theorems of this last name component, such as \
    `exp_run`, a proof that the kernel rejects"
}

register_option mp.selftest.doMutant : String := {
  defValue := ""
  descr := "test only: seed a bug in the `do` translation: break-ignored, \
    continue-falls-through, return-lost, return-falls-through, incl-off-by-one, lo-ignored, join-lost, \
    jump-join-lost, bind-name, neg-cond, acc-lost, inner-break-outer, char-off-by-one, const-zero, \
    temp-wrong, whole-short, match-lit-ne, enum-default-first, enum-eq-ne, rco-incl, \
    cursor-unchecked, cursor-arg-swap, cursor-whole-from-0, and in `mp_inst_posts` premise-simp-first"
}

/-- Whether the seeded bug `m` is on. The option is refused outside the module of the self-test,
and `scripts/check/audit.sh` checks the sources for it too. -/
def doMutant {m : Type → Type} [Monad m] [MonadOptions m] [MonadEnv m] [MonadError m]
    (mu : String) : m Bool := do
  let v := mp.selftest.doMutant.get (← getOptions)
  if v.isEmpty then return false
  unless [`Tests.Differential.DoFuncs, `Tests.Overflow, `Tests.Sugar, `Tests.Usize,
      `Tests.Cursor, `Tests.CursorParam, `Tests.Usability, `Tests.Widths, `Tests.ByName,
      `Tests.LibClash, `Tests.BuiltTypes, `Tests.IfaceGen].contains
        (← getMainModule) do
    throwError "`mp.selftest.doMutant` seeds a bug into the translation of `mp def`: it is \
      allowed only in Tests/Differential/DoFuncs.lean, Tests/Overflow.lean, Tests/Sugar.lean, \
      Tests/Usize.lean, Tests/Cursor.lean, Tests/CursorParam.lean, Tests/Usability.lean, \
      Tests/Widths.lean, Tests/ByName.lean, Tests/LibClash.lean, Tests/BuiltTypes.lean and \
      Tests/IfaceGen.lean"
  return v == mu

/-- The ANF name of a new binder with source name `x`, which is `x` itself, or a fresh variant of
it when `x` is already in scope. -/
def bindName (ctx : Ctx) (x : Name) : M Name := do
  if ((lookupLocal ctx x).isSome || (lookupVar ctx x).isSome) && !(← doMutant "bind-name") then
    modifyGet fun n => (Name.mkNum x n, n + 1)
  else pure x

/-- The context entry of a new binder with ANF name `x'` and source name `x`. -/
def mkLocal (x x' : Name) (t : STy) (kind : LKind := .own) : Local :=
  { name := x', src := if x == x' then .anonymous else x, ty := t, kind := kind }

/-- Whether a name is a temporary. -/
def isTemp : Name → Bool
  | .num `_mp_tmp _ => true
  | _ => false

/-! ## Names of loop states -/

/-- The roles of the flags a loop carries, by their temporaries: "left the loop" for `break`, and
"returned" and "returned value" for `return`. `elabFor` sets it for the `mp def` being
elaborated. -/
initialize flagRolesRef : IO.Ref (NameMap String) ← IO.mkRef {}

/-- The display names of each loop's state components, the accumulator followed by the carried
variables and flags. Loops are listed in pre-order of the Core term, so a loop comes before its
body's loops and those before its continuation's. `emit` fills it. -/
initialize loopNamesRef : IO.Ref (Array (Array String)) ← IO.mkRef #[]

/-- The cursors of the `mp def` being elaborated, as the source names of their bounds `x.lo` and
`x.hi` and of the slice they view. The automatic attempt adds their bounds to its loop
invariants. -/
initialize cursorsRef : IO.Ref (Array (String × String × String)) ← IO.mkRef #[]

/-- For the `mp def` being elaborated, when it is declared `: view s`, the parameter `s` and the
variable of the slice under `s`, which is `s` itself for a slice and `s.root` for a cursor. -/
initialize viewRetRef : IO.Ref (Option (Name × Name)) ← IO.mkRef none

/-- The loop state names of each `mp def`, saved when it is emitted. `mp_safe` names a loop's
state components after them and takes its loop invariants in this order. -/
initialize loopNamesExt : SimplePersistentEnvExtension (Name × Array (Array String))
    (NameMap (Array (Array String))) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m (n, a) => m.insert n a
    addImportedFn := fun as => as.foldl (fun m a => a.foldl (fun m (n, v) => m.insert n v) m) {}
  }

/-- The display name of a variable of a loop state: its source name, or the flag's role. -/
def loopVarName (z : Name) : IO String := do
  if isTemp z then return ((← flagRolesRef.get).find? z).getD "_"
  return (match z with | .num p _ => p | _ => z).toString

/-- Let-bindings produced by ANF conversion, in evaluation order. -/
abbrev Binds := Array (Name × STy × AExp)

/-- Whether evaluating a term has no obligations and no effects, as for an atom, a primitive
other than the obligated `+ - *`, a division by a literal other than zero, a constructor, or a
`let` of these. The right operand of `&&` or `||` may then be evaluated strictly. -/
def AExp.isInert : AExp → Bool
  | .atom _ | .mk _ _ _ _ => true
  | .prim p as =>
    -- A division by a literal other than zero has an obligation that holds by itself.
    if p.con == ``Prim.udivNz || p.con == ``Prim.umodNz then
      match as with
      | [_, .lit _ e] => !e.hasFVar && !e.hasMVar &&
          (e.find? fun x => match x with | .lit (.natVal k) => k != 0 | _ => false).isSome
      | _ => false
    else ![``Prim.addNuw, ``Prim.subNuw, ``Prim.mulNuw, ``Prim.trunc8Nuw].contains p.con
  | .let_ _ _ _ e₁ e₂ => e₁.isInert && e₂.isInert
  | _ => false

/-- Whether the continuation `k` of a call returns the call's result `y`. -/
def returnsVar (y : Name) : AExp → Bool
  | .atom (.var z _) => y == z
  | _ => false

/-- Whether a call's arguments include a `&mut` borrow, which writes a place of the caller. -/
def borrowsMut (args : List RArg) : Bool := args.any fun | .mut _ => true | _ => false

/-- Whether `a` ends, after temporary `let`s, in a statement-like term, which is a call or borrow
returning its result, an assignment, a `put` or a `take`, or starts with a call that borrows
an argument with `&mut`. Only such terms are spliced. -/
partial def needsSplice : AExp → Bool
  | .callRef _ _ args y k => borrowsMut args || returnsVar y k
  | .borrow _ _ _ _ _ _ _ _ y (.atom (.var z _)) | .borrow2 _ _ _ _ _ _ _ _ _ y (.atom (.var z _))
  | .take _ _ _ y _ _ (.atom (.var z _)) | .extMut _ _ _ y (.atom (.var z _))
  | .loop _ _ _ _ _ _ _ _ _ y (.atom (.var z _)) => y == z
  | .assign .. | .put .. => true
  | .let_ y _ _ _ e₂ => isTemp y && needsSplice e₂
  | _ => false

/-- `let x := a; rest`, with the statement-like terms of `a` spliced in front of `rest`. A call or
borrow whose continuation just returns its result binds `x` directly, and assignments, `put` and
temporary `let`s float out. A call that borrows an argument with `&mut` and is followed by more, as
in `!rest.skip c`, floats out too, and `x` is bound to the rest of `a`. `Exp.wf` makes the enclosing
binders read-only inside a `let`'s bound term, so splicing keeps these statements at block level,
with the same value. -/
partial def splice (a : AExp) (x : Name) (s : STy) (rest : AExp) : AExp :=
  let dflt := AExp.let_ x .missing s a rest
  if !needsSplice a then dflt else
  match a with
  | .callRef ref f args y k =>
    if returnsVar y k then .callRef ref f args x rest else .callRef ref f args y (splice k x s rest)
  | .extMut ref f args y (.atom (.var z _)) =>
    if y == z then .extMut ref f args x rest else dflt
  | .borrow ref ex p t r rr body u y (.atom (.var z _)) =>
    if y == z then .borrow ref ex p t r rr body u x rest else dflt
  | .borrow2 ref p t r rr r' rr' body u y (.atom (.var z _)) =>
    if y == z then .borrow2 ref p t r rr r' rr' body u x rest else dflt
  | .take ref p i y yr t (.atom (.var z _)) =>
    if y == z then .take ref p i x yr t rest else dflt
  | .loop ref n s' init i acc cr c b y (.atom (.var z _)) =>
    if y == z then .loop ref n s' init i acc cr c b x rest else dflt
  | .let_ y r t e₁ e₂ => if isTemp y then .let_ y r t e₁ (splice e₂ x s rest) else dflt
  | .assign ref p t a k => .assign ref p t a (splice k x s rest)
  | .put ref p i a k => .put ref p i a (splice k x s rest)
  | _ => dflt

/-- Wrap `e` in the let-bindings `bs`. -/
def wrap (bs : Binds) (e : AExp) : AExp :=
  bs.foldr (fun (x, s, a) e => splice a x s e) e

/-- Strip parentheses. -/
partial def unparen (stx : Syntax) : Syntax :=
  if stx.getKind == ``Lean.Parser.Term.paren then unparen stx[1] else stx

/-- Fail with a type mismatch at `stx` unless `t` is the expected type. -/
def expect (stx : Syntax) (exp? : Option STy) (t : STy) : M Unit := do
  if let some e := exp? then
    unless e == t do
      throwErrorAt stx "type mismatch: expected {e}, but this has type {t}{qtyHint e t}"

/-- A binder must not shadow a reference, because the write-back of a `&mut` reads it by name. -/
def checkShadow (ctx : Ctx) (x : Name) (ref : Syntax) : M Unit := do
  if let some l := lookupLocal ctx x then
    if l.kind == .mut || l.kind == .shr then
      throwErrorAt ref "`{x}` shadows the reference `{x}`; choose another name"

/-- Replace the tail values of `e`, of type `ty`, by `k a`. It is used to hand back the final
values of `&mut` references with the result. -/
partial def mapTail (e : AExp) (ty : STy) (k : SAtom → M AExp) : M AExp := do
  match e with
  | .atom a => k a
  | .let_ x r s e₁ e₂ => return .let_ x r s e₁ (← mapTail e₂ ty k)
  | .ite r c e₁ e₂ => return .ite r c (← mapTail e₁ ty k) (← mapTail e₂ ty k)
  | .match_ r ε α s x eE y eO => return .match_ r ε α s x (← mapTail eE ty k) y (← mapTail eO ty k)
  | .case r s sp t pt qt x xr eP y eQ =>
    return .case r s sp t pt qt x xr (← mapTail eP ty k) y (← mapTail eQ ty k)
  | .assign r p t a k' => return .assign r p t a (← mapTail k' ty k)
  | .put r p i a k' => return .put r p i a (← mapTail k' ty k)
  | .take r p i x xr t k' => return .take r p i x xr t (← mapTail k' ty k)
  | .borrow r ex p t rr rref body u x k' => return .borrow r ex p t rr rref body u x (← mapTail k' ty k)
  | .borrow2 r p t a ar b br body u x k' => return .borrow2 r p t a ar b br body u x (← mapTail k' ty k)
  | .callRef r f args x k' => return .callRef r f args x (← mapTail k' ty k)
  | .extMut r f args x k' => return .extMut r f args x (← mapTail k' ty k)
  | .loop r n s init i acc cr c b x k' => return .loop r n s init i acc cr c b x (← mapTail k' ty k)
  | e => do
    let x ← fresh
    return .let_ x .missing ty e (← k (.var x .missing))

/-- The pair `(a, b)`. -/
def mkPairE (a b : STy) (x y : SAtom) : AExp :=
  .mk (mkApp2 (mkConst ``Ctor.pairMk) a.toTy b.toTy) [a, b] (.pair a b) [x, y]

/-- The nested pair `(a, (x, y))`, built by the one constructor `Ctor.pair2Mk`, so that the memory
lowering keeps `x` and `y` in place. -/
def mkPair2E (u t : STy) (a x y : SAtom) : AExp :=
  .mk (mkApp2 (mkConst ``Ctor.pair2Mk) u.toTy t.toTy) [u, t, t] (.pair u (.pair t t)) [a, x, y]

/-- `Ty.tup ts` expanded to pairs `pair t₁ (pair t₂ … unit)`. The body of a function with `&mut`
parameters is built with these, and its normal form and obligations are computed from it, while
its declared type and the lemmas callers use keep `Ty.tup` folded as `Exp.callRef` does. -/
def tupX : List STy → STy
  | [] => .unit
  | t :: ts => .pair t (tupX ts)

/-- `(a, (m₁, (m₂, … ())))`, the result with the final values of the references `ms`, built by
the one tuple constructor `Ctor.tupMk`. The handed-back references are then the references
themselves, which the memory lowering keeps in place. -/
def tupleE (resTy : STy) (a : SAtom) (ms : List (Name × STy)) (folded := false) : M AExp := do
  let tys := ms.map (·.2)
  -- With `folded`, the type is `pair resTy (Ty.tup tys)`, as for the body of `Exp.loop`.
  let out : STy := .pair resTy (if folded then .tup tys else tupX tys)
  -- `Ctor.tupMk resTy tys`, typed with the tuple expanded like the rest of the body. The two
  -- types agree by unfolding `Ty.tup`.
  let law ← mkAppM ``PLift.up #[mkApp2 (mkConst ``Flat.CtorLaw.tuple) resTy.toTy (tyList tys)]
  let law ← mkAppOptM ``Option.some #[none, some law]
  let occs ← mkAppM ``PLift.up #[mkApp (mkConst ``Flat.tupBuild_occs) (tyList (resTy :: tys))]
  let occs ← mkAppOptM ``Option.some #[none, some occs]
  let c ← mkAppOptM ``Ctor.mk #[some (tyList (resTy :: tys)), some out.toTy, some (toExpr "tuple"),
    some (mkConst ``CtorKind.tuple), some (mkApp (mkConst ``Flat.tupBuild) (tyList (resTy :: tys))),
    some law, some occs]
  return .mk c (resTy :: tys) out (a :: ms.map fun (m, _) => .var m .missing)

/-! ## Types -/

/-- Parse a surface type. -/
partial def elabTy (stx : Syntax) : M STy := do
  match stx with
  | `(($t)) => elabTy t
  -- [flow labels] `Sec ℓ T` is `T` labelled `ℓ`: the label is read by the flow checker of
  -- Millipede/Meta/Label.lean and erased here.
  | `(Sec $_ $t) => elabTy t
  | `(UInt64) | `(U64) => return .u64
  | `(Bool) => return .bool
  | `(Unit) => return .unit
  | `(Result $e $a) | `(Except $e $a) => return .result (← elabTy e) (← elabTy a)
  | `(Bytes) => throwErrorAt stx "a string (`Bytes`) can only be passed to an extern \
      (`mp extern … (buf : Bytes)`); an `mp def` cannot take or return one: choose the string \
      at the extern's call, or pass a byte slice `&[U8; n]`"
  | `(Arr $t $n:num) | `(Vector $t $n:num) => return .arr (← elabTy t) (toExpr n.getNat)
  | `(Slots $t $n:num) => return .slots (← elabTy t) (toExpr n.getNat)
  | `(Slice $t $n:num) => return .slice (← elabTy t) (toExpr n.getNat)
  | `($a × $b) => return .pair (← elabTy a) (← elabTy b)
  | `([$_]) =>
    throwErrorAt stx "a slice type needs the length of the arrays it views: `[T; n]` (the view \
      of `a[lo...<hi]` for an array `a : Arr T n`; its own length is `s.len`)"
  | _ =>
    if stx.getKind == ``mpSliceTy then
      let n ← match stx[3].isNatLit? with
        | some n => pure (toExpr n)
        | none =>
          -- A size term under `variable` binders, in a generic definition.
          let e ← Term.elabTermEnsuringType stx[3] (mkConst ``Nat)
          Term.synthesizeSyntheticMVarsNoPostponing
          let e ← instantiateMVars e
          unless e.hasFVar && !e.hasMVar do
            throwErrorAt stx[3] "the bound of a slice type `[T; n]` must be a numeric literal or \
              a size variable"
          pure e
      return .slice (← elabTy stx[1]) n
    if stx.getKind == ``mpRefMut || stx.getKind == ``mpRefShr then
      throwErrorAt stx "a reference type `&T` / `&mut T` is only allowed as a parameter type"
    let e ← try Term.elabType stx catch _ =>
      throwErrorAt stx "unsupported type: expected UInt64, Bool, Unit, Result ε α, Arr T n, \
        Slots T n, a type with `deriving Data`, or another type with a `Data` instance"
    Term.synthesizeSyntheticMVarsNoPostponing
    match ← exprToSTy (← instantiateMVars e) with
    | some t => return t
    | none => throwErrorAt stx "unsupported type `{e}`: it has no `Data` instance"

/-- Parse a parameter type with its mode (`&T`, `&mut T` or `T`). -/
def elabParamTy (stx : Syntax) : M (STy × PMode) := do
  if stx.getKind == ``mpRefMut then return (← elabTy stx[1], .mut)
  if stx.getKind == ``mpRefShr then return (← elabTy stx[1], .shr)
  return (← elabTy stx, .own)

/-! ## Names -/

/-- Resolve a global name to a registered `mp def` or `mp extern`. -/
def resolveEntry (id : Syntax) : M (Option Entry) := do
  let env ← getEnv
  -- `A.op`, for a variable `A : I args` of an interface whose operation `I.op` is registered by
  -- `mp interface_op`, is `I.op` at `args` and `A`.
  if let .str (.str .anonymous a) op := id.getId then
    if let some d := (← getLCtx).findFromUserName? (Name.mkSimple a) then
      let ty ← whnfR (← instantiateMVars d.type)
      if let .const I _ := ty.getAppFn then
        if let some (.fn i) := lookupEntry env (I ++ Name.mkSimple op) then
          if i.nGen == ty.getAppNumArgs + 1 then
            let r := i.instantiate (ty.getAppArgs.push d.toExpr)
            let ps ← r.params.mapM fun (x, t, m) => return (x, ← t.refresh, m)
            return some (.fn { r with params := ps, ret := ← r.ret.refresh })
  let cands ← resolveGlobalName id.getId
  for (n, fields) in cands do
    if fields.isEmpty then
      if let some e := lookupEntry env n then
        if let .adt _ := e then continue
        return some e
  -- A function declared under `mp.normalForm false` has no constant `f`, so it is found through
  -- its term `f.exp`.
  for (n, fields) in ← resolveGlobalName (id.getId ++ `exp) do
    if fields.isEmpty then
      if let some e@(.fn _) := lookupEntry env n.getPrefix then return some e
  -- `X.f`, for an abbreviation `X := C a…` of a type such as `abbrev Pool8 := Pool UInt64 8 1`,
  -- is the function `C.f`, since Lean's dot notation looks through the abbreviation. A generic
  -- `C.f` is instantiated at the call.
  if let .str p f := id.getId then
    if !p.isAnonymous then
      for (n, fields) in ← resolveGlobalName p do
        unless fields.isEmpty do continue
        let some (.defnInfo dv) := env.find? n | continue
        let some C := dv.value.getAppFn.constName? | continue
        if let some e@(.fn _) := lookupEntry env (C ++ Name.mkSimple f) then return some e
  return none

/-- Resolve a global name to a constructor of a derived type: the type and constructor. -/
def resolveCtor (id : Name) : M (Option (AdtInfo × Name)) := do
  let env ← getEnv
  let cands ← try resolveGlobalName id catch _ => pure []
  for (n, fields) in cands do
    if fields.isEmpty then
      if let some (.ctorInfo cv) := env.find? n then
        if let some i := lookupAdt env cv.induct then return some (i, n)
  return none

/-- The surface type of a `Ty` term. -/
partial def tyExprToSTy (t : Expr) : MetaM (Option STy) := do
  -- `⟨C, inst⟩` gives the carrier as written, because an open `A.S` must not become a kernel
  -- projection.
  if t.isAppOfArity ``Ty.mk 2 && t.hasFVar then return ← exprToSTy t.appFn!.appArg!
  -- A slice view and a size are recognised before their carriers, `Slots` and `UInt64`.
  if t.isConstOf ``Ty.usize then return some .usize
  if t.isConstOf ``Ty.unit then return some .unit
  if t.isAppOfArity ``Ty.view 2 then
    let some e ← tyExprToSTy t.appFn!.appArg! | return none
    return some (.slice e t.appArg!)
  -- `Ty.result ε α` and `Ty.pair a b` over open types give their parts as written.
  if t.hasFVar then
    if t.isAppOfArity ``Ty.result 2 then
      let some e ← tyExprToSTy t.appFn!.appArg! | return none
      let some a ← tyExprToSTy t.appArg! | return none
      return some (.result e a)
    if t.isAppOfArity ``Ty.pair 2 then
      let some a ← tyExprToSTy t.appFn!.appArg! | return none
      let some b ← tyExprToSTy t.appArg! | return none
      return some (.pair a b)
  exprToSTy (← whnf (mkApp (mkConst ``Ty.carrier) t))

/-- The elements of a `List Ty` term. -/
partial def tyListElems (l : Expr) : MetaM (Option (List Expr)) := do
  let l ← whnf l
  if l.isAppOfArity ``List.nil 1 then return some []
  if l.isAppOfArity ``List.cons 3 then
    let some rest ← tyListElems l.appArg! | return none
    return some (l.appFn!.appArg! :: rest)
  return none

/-- Resolve a global name to a `Ctor` constant, which is a Lean constant of type `Ctor ps t`,
with its parameter and result types. `mp def` applies such a constant like a function, so that
`c a b` is `Exp.mk c [a, b]`. This is how a library supplies constructors beyond the derived
ones, such as the private `Key.mint` and `Key.burn` of `Millipede/Lib/Pool.lean`. -/
def resolveCtorConst (id : Name) : M (Option (Name × List STy × STy × Nat)) := do
  let env ← getEnv
  let cands ← try resolveGlobalName id catch _ => pure []
  for (n, fields) in cands do
    if fields.isEmpty then
      if let some ci := env.find? n then
        unless ci.levelParams.isEmpty do continue
        -- A `Ctor` constant, or a function of Lean parameters returning one such as a generic
        -- type's constructor: the number of its explicit parameters.
        let r ← forallTelescope ci.type fun xs ty => do
          let ty ← whnfR ty
          unless ty.isAppOfArity ``Ctor 2 do return none
          let nExp ← xs.foldlM (fun k x => do
            return if (← x.fvarId!.getDecl).binderInfo.isExplicit then k + 1 else k) 0
          if !xs.isEmpty then return some ([], STy.unit, nExp)
          let some ps ← tyListElems ty.appFn!.appArg! | return none
          let ins ← ps.mapM fun p => (tyExprToSTy p : MetaM _)
          let some out ← (tyExprToSTy ty.appArg! : MetaM _) | return none
          if ins.all Option.isSome then return some (ins.filterMap fun x => x, out, 0)
          return none
        if let some (ins, out, k) := r then return some (n, ins, out, k)
  return none

/-- The binary operators, each with its source spelling, operand type, `Prim` and result type. -/
def binOps : List (String × PrimInfo) :=
  let w (c : Name) : PrimInfo := ⟨c, [.u64, .u64], .u64⟩
  let cmp (c : Name) : PrimInfo := ⟨c, [.u64, .u64], .bool⟩
  let b (c : Name) : PrimInfo := ⟨c, [.bool, .bool], .bool⟩
  arithOps.map (fun (o, c) => (o, w c)) ++  -- `+ - * / %` carry an obligation, `+% -% *%` wrap
  [("&&&", w ``Prim.band), ("|||", w ``Prim.bor),
   ("^^^", w ``Prim.bxor), ("<<<", w ``Prim.shl), (">>>", w ``Prim.shr),
   ("<", cmp ``Prim.ult), ("≤", cmp ``Prim.ule), ("<=", cmp ``Prim.ule),
   (">", cmp ``Prim.ugt), ("≥", cmp ``Prim.uge), (">=", cmp ``Prim.uge),
   ("&&", b ``Prim.and), ("||", b ``Prim.or)]  -- `elabE` handles `&&` and `||` before this table

/-- The operators on sizes, each with its source spelling, `Prim` and whether its operands are
swapped, as `a > b` is `b < a`. Sizes have no wrapping, bitwise or shift operators. -/
def wordOps : List (String × PrimInfo × Bool) :=
  let w (c : Name) : PrimInfo := ⟨c, [.usize, .usize], .usize⟩
  let cmp (c : Name) : PrimInfo := ⟨c, [.usize, .usize], .bool⟩
  [("+", w ``Prim.addW, false), ("-", w ``Prim.subW, false), ("*", w ``Prim.mulW, false),
   ("/", w ``Prim.divW, false), ("%", w ``Prim.modW, false),
   ("<", cmp ``Prim.ltW, false), ("≤", cmp ``Prim.leW, false), ("<=", cmp ``Prim.leW, false),
   (">", cmp ``Prim.ltW, true), ("≥", cmp ``Prim.leW, true), (">=", cmp ``Prim.leW, true)]

/-- A hint for an operand of type `usize` where a checked form needs a word or a byte. -/
def wordHint (t : STy) : String :=
  if t == .usize then ": sizes have no checked forms `+? -? *?`; convert with `.toUInt64`" else ""

/-- The UTF-8 bytes of a string literal. -/
def strBytes (s : String) : List UInt8 := s.toUTF8.toList


end Millipede.Meta
