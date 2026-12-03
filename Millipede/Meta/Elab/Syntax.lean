module

public import Millipede.Meta.Elab.Places
public meta import Millipede.Meta.Elab.Places

@[expose] public meta section

/-! # Elaborator of `mp def`: the elaboration from syntax, one mutual group, with the structures it uses. -/

namespace Millipede.Meta

open Lean Elab Command Term Meta

/-! ## Elaboration from syntax -/

/-- The counter, range and bound kind of a `for` loop. It is data the elaborator computes with. -/
structure ForHead where
  /-- The syntax of the counter. -/
  iStx : Syntax
  /-- The counter's name. -/
  iSrc : Name
  /-- The range syntax `lo...<hi` or `lo...=hi`. -/
  range : Syntax
  /-- Whether the upper bound is included. -/
  incl : Bool
  deriving Inhabited

/-- The bounds of a `for` loop and what is evaluated before it. It is data the elaborator computes
with. -/
structure ForBounds where
  /-- The bindings evaluated before the loop. -/
  pre : Binds
  /-- The context after those bindings. -/
  ctx : Ctx
  /-- The static lower bound, when it is a numeral. -/
  lo? : Option Nat
  /-- The lower bound as an atom. -/
  loA : SAtom
  /-- The static cap on the upper bound. -/
  hc : Expr
  /-- Whether the upper bound is tested at run time. -/
  hdyn : Bool
  /-- The upper bound as a term. -/
  hiE : Term
  /-- Whether the counter is a size. -/
  overW : Bool
  /-- The cap on the number of iterations, with the upper bound's inclusion. -/
  cap : Expr
  /-- The number of iterations of Core's counter. -/
  n : Expr
  deriving Inhabited

/-- What the rest of a `for` statement needs to know of its loop. It is data the elaborator
computes with. -/
structure ForLoop where
  /-- The accumulator in Core. -/
  acc : Name
  /-- The accumulator's name in the source. -/
  accSrc : Name
  /-- The accumulator's type. -/
  accTy : STy
  /-- Whether the accumulator is a variable of the user. -/
  user : Bool
  /-- Whether the loop absorbed a `let mut` before it. -/
  absorbed : Bool
  /-- Whether the accumulator is a variable the body assigns. -/
  userAcc : Bool
  /-- The flag and value of an enclosing `return`, when there is one. -/
  retVars? : Option (Name × Name)
  /-- Whether the body may `return`. -/
  hasReturn : Bool

/-- The flags a loop body needs, which `forReturnFlags` computes. It is data the elaborator computes
with. -/
structure ForFlags where
  /-- Whether the body has a `break`. -/
  hasBreak : Bool
  /-- Whether the body has a `return`. -/
  hasReturn : Bool
  /-- The flag and value variables of an own `return`, declared before the loop. -/
  flagLets : Binds
  /-- The flag and value of the `return` that applies in the body. -/
  retVars? : Option (Name × Name)
  /-- The context with those variables. -/
  ctx : Ctx

/-- The result of `forAbsorb`. It is data the elaborator computes with. -/
structure ForAbsorb where
  /-- The bindings before the loop. -/
  pre : Binds
  /-- The context with the declared variable. -/
  ctx : Ctx
  /-- The absorbed variable's source name, Core name, type and initial value. -/
  absorbed : Option (Name × Name × STy × SAtom)

/-- The position of one statement in a block, which the helpers of `elabSeq` share: the statement
`it`, the statements `rest` after it, the continuation `k?` and the facts derived from them. It is
data the elaborator computes with. -/
structure SeqPos where
  /-- The jump context of the block. -/
  j : DoJ
  /-- The context in which the block started. -/
  ctx : Ctx
  /-- The statement. -/
  it : Syntax
  /-- The statements after `it`. -/
  rest : List Syntax
  /-- The continuation after the block. -/
  k? : Option (M (AExp × STy))
  /-- The expected type of the block's value. -/
  exp? : Option STy
  /-- Whether the block is the body of a loop iteration. -/
  iterEnd : Bool
  /-- Whether `it` is the last statement. -/
  last : Bool
  /-- Whether `it` is the value of the block. -/
  valuePos : Bool
  /-- The rest of the block after `it`, elaborated in `ctx`. -/
  next : Option (M (AExp × STy))
  /-- Whether the rest of the block is the end of a loop iteration. -/
  nextEnd : Bool
  /-- Whether `it` is the last statement of a unit loop body. -/
  unitEnd : Bool

/-- Rejects a statement after a jump or `return` in the same block. -/
def seqNoRest (p : SeqPos) : M Unit := do
  if let some r := p.rest.head? then
    throwErrorAt r "unreachable: a statement after `{p.it[0].getAtomVal}` in the same block"

set_option maxHeartbeats 4000000 in
mutual

/-- Elaborate an operand to an atom, let-binding it to a fresh temporary if it is compound. -/
partial def elabAtom (ctx : Ctx) (stx : Syntax) (exp? : Option STy) : M (Binds × SAtom × STy) := do
  match stx with
  | `(($e)) => elabAtom ctx e exp?
  | `($n:num) =>
    let (a, t) ← numAtom stx n.getNat exp?
    return (#[], a, t)
  | `($c:char) =>
    -- A character is the numeral of its code, so it is a byte where a byte is expected.
    let (a, t) ← numAtom stx (← charCode c) exp?
    return (#[], a, t)
  | `(()) =>
    expect stx exp? .unit
    return (#[], .lit .unit (mkConst ``Unit.unit), .unit)
  | `($x:ident) =>
    if let some (c, f) := cursorField? ctx x.getId then
      return ← elabAtom ctx (← cursorFieldStx x c f) exp?
    if let some l := lookupLocal ctx x.getId then
      expect stx exp? l.ty
      return (#[], .var l.name stx, l.ty)
    if let some a := viewLen? ctx x.getId then
      expect stx exp? .usize
      return (#[], (match a with | .var n _ => .var n stx | a => a), .usize)
    if x.getId == `true || x.getId == `false then
      expect stx exp? .bool
      return (#[], .lit .bool (toExpr (x.getId == `true)), .bool)
    -- A size variable of a generic definition, as a size where a size is expected and as a
    -- word otherwise.
    if let some d := (← getLCtx).findFromUserName? x.getId then
      if (← instantiateMVars d.type) == Lean.mkConst ``Nat then
        let t : STy := if exp? == some .usize then .usize else .u64
        expect stx exp? t
        return (#[], .lit t (mkApp (Lean.mkConst ``UInt64.ofNat) d.toExpr), t)
    -- A Lean constant of a word type, which is a literal like a numeral.
    if (← resolveEntry x).isNone then
      if let some (a, t) ← constAtom? x then
        expect stx exp? t
        return (#[], a, t)
    bindCompound
  | _ => bindCompound
where
  bindCompound : M (Binds × SAtom × STy) := do
    -- `KiB e` and `q.val` are atoms, which are erased and need no temporary.
    if let some (bs, .atom a, t) ← elabQty? ctx stx then
      expect stx exp? t
      return (bs, a, t)
    let (a, t) ← elabE ctx stx exp?
    let x ← fresh
    return (#[(x, t, a)], .var x stx, t)

/-- Elaborate a list of operands, left to right, with the given expected types. -/
partial def elabAtoms (ctx : Ctx) (stxs : List Syntax) (tys : List (Option STy)) :
    M (Binds × List (SAtom × STy)) := do
  let mut bs : Binds := #[]
  let mut out := #[]
  for s in stxs, t in tys do
    let (b, a, ty) ← elabAtom ctx s t
    bs := bs ++ b
    out := out.push (a, ty)
  return (bs, out.toList)

/-- Elaborate a place. -/
partial def elabPlace (ctx : Ctx) (stx : Syntax) : M (Binds × SPlace × STy) := do
  match stx with
  | `(($e)) => elabPlace ctx e
  | `($x:ident) =>
    if let some c := cursorOf? ctx x.getId then return ← cursorPlace ctx c x.getId stx
    let (p, t) ← placeOfIdent ctx x; return (#[], p, t)
  | `($e.$f:ident) =>
    let (bs, p, t) ← elabPlace ctx e
    let (p, t) ← fieldOf p t f.getId f
    return (bs, p, t)
  | `($e.$i:fieldIdx) =>
    let (bs, p, t) ← elabPlace ctx e
    let (p, t) ← fieldOf p t (Name.mkSimple (toString (i.raw.isFieldIdx?.getD 0))) i
    return (bs, p, t)
  | `($a[$i]) =>
    if i.raw.getKind == `Std.«term_..._» then
      throwErrorAt i "the slice `a[lo...hi]` is written `a[lo...<hi]`"
    let a' := unparen a
    if a'.isIdent then
      if let some c := cursorOf? ctx a'.getId then
        if isExclRange i then
          return ← cursorPlace ctx c a'.getId stx (some (i.raw[0], i.raw[2]))
        return ← cursorElem ctx c a'.getId i stx
    if isExclRange i then return ← elabSlice ctx stx a i.raw[0] i.raw[2]
    -- The element of an array carries the obligation that the index is in range, and the cell
    -- of a `Slots` that it is full. A slice element is a cell of the slice's view, which is full
    -- when `i < s.len` because the view of `a[lo...<hi]` holds `len` elements.
    let (bs, p, t) ← elabPlace ctx a
    let some (e, _, sel) := selOf t
      | throwErrorAt a "`[…]` needs an array, `Slots` or slice, but this has type {t}"
    let (bi, ia, _) ← elabAtom ctx i (some .usize)
    let p := if sel == `index then SPlace.index p ia stx
      else if sel == `slot then .slot p ia stx else .elem p ia stx
    return (bs ++ bi, p, e)
  | `($_[$_]!) =>
    throwErrorAt stx "`a[i]` carries the obligation that the index is in range; write it without `!`"
  | `(($x, $y)) =>
    -- Two elements of one array, `(a[i], a[j])`, which only `let (x, y) := &mut (a[i], a[j])`
    -- borrows together.
    let elemOf (z : Syntax) : M (Syntax × Syntax) := match z with
      | `($b[$k]) => pure (b, k)
      | _ => throwErrorAt z "a pair of places `(a[i], a[j])` needs two elements of one array"
    let (b₁, i) ← elemOf (unparen x)
    let (b₂, j) ← elemOf (unparen y)
    unless b₁.prettyPrint.pretty == b₂.prettyPrint.pretty do
      throwErrorAt y "a pair of places `(a[i], a[j])` needs two elements of the same array"
    let (bs, p, t) ← elabPlace ctx b₁
    -- Two cells of a slice view, `Place.pair2S`. The view must be a variable.
    let e ← match t, p with
      | .arr e _, _ => pure e
      | .slice e _, .var .. => pure e
      | .slice _ _, _ => throwErrorAt b₁ "a pair of two elements of a slice needs the slice \
          itself (a slice parameter or binder), not a place inside another value"
      | _, _ => throwErrorAt b₁ "a pair `(a[i], a[j])` needs an array or a slice, but this has \
          type {t}"
    let (b, as) ← elabAtoms ctx [i, j] [some .usize, some .usize]
    return (bs ++ b, .pair2 p as[0]!.1 as[1]!.1 stx, .pair e e)
  | _ => elabPlaceRange stx

/-- The place of a reference argument `&a` or `&mut a`, passed to a slice parameter when
`toSlice` is set. A shared reference may also be taken to a value that is not a place, such as a
constant text or a call, and to a slice `e[lo...<hi]` of one. The value is then bound to a fresh
temporary, which nothing else can name, so the borrow aliases nothing. A whole array passed where
a slice is expected is the slice of all its elements. -/
partial def elabRefArg (ctx : Ctx) (a : Syntax) (excl toSlice : Bool) :
    M (Binds × SPlace × STy) := do
  let a := unparen a
  let isSliceForm := a.getKind == `Array.«term__[_:_]» ||
    (match a with | `($_[$_]) => true | _ => false)
  if excl && !isPlaceSyntax ctx a then
    throwErrorAt a "`&mut` needs a place; a call's value can only be passed by a shared reference"
  let (bs, p, t) ← if excl || isPlaceSyntax ctx a then elabPlace ctx a
    else if isSliceForm && !isPlaceSyntax ctx a[0] then do
      let (b, ctx', x) ← bindTemp ctx a[0]
      let (b', p, t) ← elabPlace ctx' (a.setArg 0 x)
      pure (b ++ b', p, t)
    else do
      let (b, ctx', x) ← bindTemp ctx a
      let (b', p, t) ← elabPlace ctx' x
      pure (b ++ b', p, t)
  if let .pair2 .. := p then
    throwErrorAt a "two elements of one array are passed as two references: bind them with \
      `let (x, y) := {if excl then "&mut" else "&"} {a.prettyPrint}` and pass each"
  match toSlice, t with
  | true, .arr e n =>
    -- The seeded bug `whole-short` leaves out the last element.
    let n' := if ← doMutant "whole-short" then mkApp2 (mkConst ``Nat.sub) n (toExpr 1) else n
    let len : SAtom := match STy.natOf? n' with
      | some k => .lit .usize (toExpr (UInt64.ofNat k))
      | none => .lit .usize (mkApp (mkConst ``UInt64.ofNat) n')
    return (bs, .range p (.lit .usize (toExpr (0 : UInt64))) len a, .slice e n)
  | _, _ => return (bs, p, t)
where
  /-- Whether the root of `stx` is a variable in scope, so that `stx` names a place. -/
  isPlaceSyntax (ctx : Ctx) (stx : Syntax) : Bool :=
    let stx := unparen stx
    if stx.isIdent then
      match stx.getId.components.head? with
      | some h => (lookupLocal ctx h).isSome || (cursorOf? ctx stx.getId).isSome
      | none => false
    else if stx.getKind == ``Lean.Parser.Term.proj || stx.getKind == `Array.«term__[_:_]» ||
        (match stx with | `($_[$_]) => true | _ => false) then
      isPlaceSyntax ctx stx[0]
    else if stx.getKind == ``Lean.Parser.Term.app then isPlaceSyntax ctx stx[0]
    else stx.getKind == ``Lean.Parser.Term.tuple
  /-- Bind the value of `e` to a fresh temporary, which is in scope in the returned context. -/
  bindTemp (ctx : Ctx) (e : Syntax) : M (Binds × Ctx × Syntax) := do
    let (v, t) ← elabE ctx e none
    if t.linear then
      throwErrorAt e "a reference to a temporary of the linear type {t} would leave it unused: \
        bind it with `let` and use it once"
    let x ← fresh
    -- The seeded bug `temp-wrong` binds the temporary to the type's default value.
    let v ← if ← doMutant "temp-wrong" then pure (.atom (← defaultAtom e t)) else pure v
    let src := tempSrc x
    return (#[(x, t, v)], { name := x, src := src, ty := t } :: ctx, mkIdentFrom e src)

/-- The syntax that `elabPlace` does not match by a quotation pattern, which is refused: the
old slice spelling `a[lo:hi]` gets a message naming the new one. -/
partial def elabPlaceRange (stx : Syntax) : M (Binds × SPlace × STy) := do
  if stx.getKind == `Array.«term__[_:_]» then
    throwErrorAt stx "the slice `a[lo:hi]` is written `a[lo...<hi]`"
  else throwErrorAt stx "expected a place: a variable, `p.f`, `a[i]` or `a[lo...<hi]`"

/-- The slice `a[lo...<hi]` of the elements of `a` from `lo` up to, but not including, `hi`. -/
partial def elabSlice (ctx : Ctx) (stx a lo hi : Syntax) : M (Binds × SPlace × STy) := do
    let (bs, p, t) ← elabPlace ctx a
    -- A sub-slice of a slice view, `Place.rangeS`, whose view must be a variable. Its obligation
    -- is that the cells below `hi` are full, which is `hi ≤ s.len`.
    let (e, n) ← match t, p with
      | .arr e n, _ => pure (e, n)
      | .slice e n, .var .. => pure (e, n)
      | .slice _ _, _ => throwErrorAt a "a sub-slice needs the slice itself (a slice parameter \
          or binder), not a place inside another value"
      | _, _ => throwErrorAt a "a slice `a[lo...<hi]` needs an array or a slice, but this has \
          type {t}"
    -- Every view has one form, the view of `lo` and the length `hi - lo`, with two cases folded:
    -- `s[0...<s.len]` of a slice variable `s` is `s` itself, and the length of `a[0...<hi]` is
    -- `hi`.
    let a' := unparen a
    let hi' := unparen hi
    if lo.isNatLit? == some 0 && t matches .slice .. && a'.isIdent && hi'.isIdent &&
        hi'.getId == lenParamName a'.getId then
      return (bs, p, t)
    let (b₁, loA, _) ← elabAtom ctx lo (some .usize)
    match lo.isNatLit?, hi.isNatLit? with
    | some l, some h =>
      unless l ≤ h do throwErrorAt stx "empty or reversed range"
      return (bs ++ b₁, .range p loA (.lit .usize (wordLit (h - l))) stx, .slice e n)
    | some 0, _ =>
      let (b₂, hiA, _) ← elabAtom ctx hi (some .usize)
      return (bs ++ b₁ ++ b₂, .range p loA hiA stx, .slice e n)
    | _, _ =>
      let (b₂, hiA, _) ← elabAtom ctx hi (some .usize)
      let len ← fresh
      -- The length is the checked difference, whose obligation `lo ≤ hi` keeps it a size.
      let lenE := AExp.prim ⟨``Prim.subW, [.usize, .usize], .usize⟩ [hiA, loA]
      return (bs ++ b₁ ++ b₂ ++ #[(len, .usize, lenE)], .range p loA (.var len .missing) stx,
        .slice e n)

/-- The value of `stx` as a size, elaborated once, and syntax that names it. -/
partial def sizeIdent (ctx : Ctx) (stx : Syntax) : M (Binds × Ctx × Syntax) := do
  if isNumLit stx then return (#[], ctx, (← `(($(⟨stx⟩) : usize))).raw)
  let (b, a, t) ← elabAtom ctx stx (some .usize)
  let (b', ctx', x) ← atomIdent ctx stx a t
  return (b ++ b', ctx', x)

/-- The obligation `a ≤ b` on sizes, as the subtraction `b - a`, whose value is unused. -/
partial def sizeLe (ctx : Ctx) (a b : Syntax) : M Binds := do
  let (bs, _, _) ← elabAtom ctx (← `($(⟨b⟩) - $(⟨a⟩))) (some .usize)
  return bs

/-- The root of the cursor whose upper bound is `hi`, as a place, with the root's type. -/
partial def cursorRoot (ctx : Ctx) (hi : Local) (ref : Syntax) : M (SPlace × STy) := do
  let some r := hi.cursor? | throwErrorAt ref "internal error: not a cursor"
  let some rl := lookupVar ctx r | throwErrorAt ref "internal error: a cursor's slice is out of scope"
  return (.var r (Syntax.node .none cursorRootKind #[ref]), rl.ty)

/-- The part `x[a...<b]` of the cursor `x`, as the slice `r[x.lo + a...<x.lo + b]` of its root
`r`, with the obligation `a ≤ b ≤ x.len`. Without `a` and `b` it is all of `x`, the slice
`r[x.lo...<x.hi]`. -/
partial def cursorPlace (ctx : Ctx) (hi : Local) (x : Name) (ref : Syntax)
    (ab? : Option (Syntax × Syntax) := none) : M (Binds × SPlace × STy) := do
  let (root, rt) ← cursorRoot ctx hi ref
  let lo := cursorId ref x "lo"
  let h := cursorId ref x "hi"
  match ab? with
  | none =>
    let (b, lenA, _) ← elabAtom ctx (← `($h - $lo)) (some .usize)
    -- The seeded bug `cursor-whole-from-0` starts the slice at the root's first element, which
    -- Tests/CursorParam.lean catches.
    let lo' ← if ← doMutant "cursor-whole-from-0" then `(0) else pure lo
    let (b', loA, _) ← elabAtom ctx lo' (some .usize)
    return (b ++ b', .range root loA lenA ref, rt)
  | some (a, b) =>
    let (ba, ctx, a) ← sizeIdent ctx a
    let (bb, ctx, b) ← sizeIdent ctx b
    let c₁ ← sizeLe ctx b (← `($h - $lo))
    let (bl, lenA, _) ← elabAtom ctx (← `($(⟨b⟩) - $(⟨a⟩))) (some .usize)
    let (b', loA, _) ← elabAtom ctx (← `($lo + $(⟨a⟩))) (some .usize)
    return (ba ++ bb ++ c₁ ++ bl ++ b', .range root loA lenA ref, rt)

/-- The element `x[i]` of the cursor `x`, as the element `r[x.lo + i]` of its root `r`, with the
obligation `i < x.len`. -/
partial def cursorElem (ctx : Ctx) (hi : Local) (x : Name) (i ref : Syntax) :
    M (Binds × SPlace × STy) := do
  let (root, rt) ← cursorRoot ctx hi ref
  let lo := cursorId ref x "lo"
  let h := cursorId ref x "hi"
  -- The first element `x[0]` is `r[x.lo]`.
  let i0 := i.isNatLit? == some 0
  let (bi, ctx, i) ← sizeIdent ctx i
  let c ← sizeLe ctx (← `($(⟨i⟩) + 1)) (← `($h - $lo))
  let ie : Syntax ← if i0 then pure lo.raw else pure (← `($lo + $(⟨i⟩))).raw
  let (b, ia, _) ← elabAtom ctx ie (some .usize)
  let some (e, _, sel) := selOf rt | throwErrorAt ref "internal error: a cursor over {rt}"
  let p := if sel == `index then SPlace.index root ia ref
    else if sel == `slot then .slot root ia ref else .elem root ia ref
  return (bi ++ c ++ b, p, e)

/-- `let mut x := v` for a slice `v`, which binds the cursor `x`. The value `v` is a slice
variable `s`, which gives the bounds `0` and `s.len`; another cursor `y`, which gives `y.lo` and
`y.hi`; or a part `s[a...<b]` or `y[a...<b]` of either, with the obligation that it lies inside
`s` or `y`. Returns `none` when `v` is not a slice. -/
partial def elabCursorDecl? (ctx : Ctx) (x : TSyntax `ident) (v : Syntax)
    (body : Ctx → M (AExp × STy)) : M (Option (AExp × STy)) := do
  let v := unparen v
  -- The slice under `v` and the syntax of `v`'s bounds, before the obligation on a part.
  let whole? (s : Syntax) : M (Option (Name × Syntax × Syntax)) := do
    let s := unparen s
    unless s.isIdent do return none
    if let some c := cursorOf? ctx s.getId then
      return some (c.cursor?.get!, cursorId s s.getId "lo", cursorId s s.getId "hi")
    match lookupLocal ctx s.getId with
    | some l => if l matches { ty := .slice .., .. } then
        return some (l.name, ← `(0), mkIdentFrom s (lenParamName s.getId)) else return none
    | none => return none
  let mut bs : Binds := #[]
  let mut ctx' := ctx
  let mut loS : Syntax := v
  let mut hiS : Syntax := v
  let mut root := Name.anonymous
  if let `($a[$r]) := v then
    unless isExclRange r do return none
    let some (rt, lo, hi) ← whole? a | return none
    let (ba, c, a') ← sizeIdent ctx r.raw[0]
    let (bb, c, b') ← sizeIdent c r.raw[2]
    let c₁ ← sizeLe c b' (← `($(⟨hi⟩) - $(⟨lo⟩)))
    let c₂ ← sizeLe c a' b'
    bs := ba ++ bb ++ c₁ ++ c₂; ctx' := c; root := rt
    loS := (← `($(⟨lo⟩) + $(⟨a'⟩))).raw
    hiS := (← `($(⟨lo⟩) + $(⟨b'⟩))).raw
  else
    let some (rt, lo, hi) ← whole? v | return none
    root := rt; loS := lo; hiS := hi
  let (bl, loA, _) ← elabAtom ctx' loS (some .usize)
  let (bh, hiA, _) ← elabAtom ctx' hiS (some .usize)
  let loN := Name.str x.getId "lo"
  let hiN := Name.str x.getId "hi"
  let lo' ← bindName ctx' loN
  let ctx₁ := mkLocal loN lo' .usize .ownMut :: ctx'
  let hi' ← bindName ctx₁ hiN
  let ctx₂ := { mkLocal hiN hi' .usize .ownMut with cursor? := some root } :: ctx₁
  if let some rl := lookupVar ctx root then
    cursorsRef.modify (·.push (lo'.toString, hi'.toString, rl.srcName.toString))
  let (ba, bt) ← body ctx₂
  return some (wrap (bs ++ bl ++ bh) (splice (.atom loA) lo' .usize
    (splice (.atom hiA) hi' .usize ba)), bt)

/-- `let x := f a…` or `let mut x := f a…` for a function `f` declared `: view s`, which binds the
cursor `x` over the slice under the argument of `s`. The argument is a cursor `&mut y`, whose
bounds the result is in, a cursor `&y`, whose lower bound the result is added to, or a slice
variable `&r`. A cursor bound by `let` does not narrow. Returns `none` when `v` is not such a
call. -/
partial def elabViewDecl? (ctx : Ctx) (x : TSyntax `ident) (v : Syntax) (isMut : Bool)
    (body : Ctx → M (AExp × STy)) : M (Option (AExp × STy)) := do
  let v := unparen v
  unless v.getKind == ``Lean.Parser.Term.app && v[0].isIdent do return none
  let (f, args) : Syntax × Array Syntax := match v[0].getId with
    | .str y m => if (cursorOf? ctx y).isSome then ((mkIdentFrom v[0] (.mkSimple m)).raw,
        #[cursorArg v[0] y] ++ v[1].getArgs) else (v[0], v[1].getArgs)
    | _ => (v[0], v[1].getArgs)
  let some (.fn info) ← resolveEntry f | return none
  let some s := info.view? | return none
  let vis := (List.range info.params.size).filter (!isHiddenParam info.params ·)
  let isS (k : Nat) : Bool := match info.params[k]? with
    | some (pn, _, _) => pn == s || pn == Name.str s "root"
    | none => false
  let some j := vis.findIdx? isS
    | throwErrorAt v "internal error: no parameter `{s}`"
  let some a := args[j]? | return none
  let a := unparen a
  let bad : MessageData := m!"the argument of `{s}` in this call is a slice variable or a cursor, \
    which the cursor `{x.getId}` it returns views"
  unless (a.getKind == ``mpRefMut || a.getKind == ``mpRefShr) && (unparen a[1]).isIdent do
    throwErrorAt a bad
  let y := (unparen a[1]).getId
  -- The slice under the result and the offset of the result's bounds in it.
  let (root, base?) : Name × Option Ident ← match cursorOf? ctx y with
    | some { cursor? := some r, .. } =>
      pure (r, if info.params.any (·.1 == .str s "root") then none else some (cursorId a y "lo"))
    | some _ => throwErrorAt a "internal error: not a cursor"
    | none => match lookupLocal ctx y with
      | some { name, ty := .slice .., .. } => pure (name, none)
      | _ => throwErrorAt a bad
  let pairT : STy := .pair .usize .usize
  let (ve, _) ← elabE ctx (v.setArg 0 f |>.setArg 1 (mkNullNode args)) (some pairT)
  let pN := Name.mkSimple (x.getId.toString ++ ".view")
  let p' ← bindName ctx pN
  let ctxP := mkLocal pN p' pairT :: ctx
  let bound (b : String) : M Syntax := do
    let c := mkIdentFrom x (.str pN b)
    match base? with
    | some o => return (← `($o + $c)).raw
    | none => return c.raw
  let (bl, loA, _) ← elabAtom ctxP (← bound "fst") (some .usize)
  let (bh, hiA, _) ← elabAtom ctxP (← bound "snd") (some .usize)
  let kind : LKind := if isMut then .ownMut else .own
  let loN := Name.str x.getId "lo"
  let hiN := Name.str x.getId "hi"
  let lo' ← bindName ctxP loN
  let ctx₁ := mkLocal loN lo' .usize kind :: ctxP
  let hi' ← bindName ctx₁ hiN
  let ctx₂ := { mkLocal hiN hi' .usize kind with cursor? := some root } :: ctx₁
  if let some rl := lookupVar ctx root then
    cursorsRef.modify (·.push (lo'.toString, hi'.toString, rl.srcName.toString))
  let (ba, bt) ← body ctx₂
  return some (splice ve p' pairT (wrap (bl ++ bh) (splice (.atom loA) lo' .usize
    (splice (.atom hiA) hi' .usize ba))), bt)

/-- A narrowing of the cursor `x` to its part from `a` up to `b`, where a missing `a` is `0` and a
missing `b` is `x.len`, with the obligation `a ≤ b ≤ x.len`. The statement `x.advance k` is the
part from `k`, `x.truncate k` the part up to `k`, and `x := x[a...<b]` the part from `a` up to
`b`. -/
partial def elabNarrow (ctx : Ctx) (it : Syntax) (x : Name) (a? b? : Option Syntax)
    (k : Ctx → M (AExp × STy)) : M (AExp × STy) := do
  if let some hi := cursorOf? ctx x then
    unless hi.kind == .ownMut || hi.kind == .mut do
      throwErrorAt it "the cursor `{x}` does not narrow: bind it with `let mut` to narrow it"
  let lo := cursorId it x "lo"
  let h := cursorId it x "hi"
  let len ← `($h - $lo)
  let mut bs : Binds := #[]
  let mut ctx := ctx
  let mut a? := a?
  let mut b? := b?
  if let some a := a? then
    let (b', ctx', a') ← sizeIdent ctx a
    bs := bs ++ b'; ctx := ctx'; a? := some a'
  if let some b := b? then
    let (b', ctx', b'') ← sizeIdent ctx b
    bs := bs ++ b'; ctx := ctx'; b? := some b''
  -- The seeded bug `cursor-unchecked` drops the obligation, which Tests/Cursor.lean catches.
  unless ← doMutant "cursor-unchecked" do
    match a?, b? with
    | some a, some b => bs := bs ++ (← sizeLe ctx b len) ++ (← sizeLe ctx a b)
    | some a, none => bs := bs ++ (← sizeLe ctx a len)
    | none, some b => bs := bs ++ (← sizeLe ctx b len)
    | none, none => pure ()
  -- Both new bounds are computed from the old `x.lo` before either is assigned.
  let mut sets : Array (Name × SAtom) := #[]
  if let some b := b? then
    let (b', hA, _) ← elabAtom ctx (← `($lo + $(⟨b⟩))) (some .usize)
    bs := bs ++ b'; sets := sets.push (ctxVar ctx (.str x "hi"), hA)
  if let some a := a? then
    let (b', lA, _) ← elabAtom ctx (← `($lo + $(⟨a⟩))) (some .usize)
    bs := bs ++ b'; sets := sets.push (ctxVar ctx (.str x "lo"), lA)
  let (ka, kt) ← k ctx
  return (wrap bs (sets.foldr (fun (z, v) e => .assign it (.var z it) .usize v e) ka), kt)

/-- A slice `a[lo...<hi]` of a byte array `Arr U8 n`, used as an extern's buffer. -/
partial def elabByteSlice (ctx : Ctx) (stx : Syntax) (excl : Bool) :
    M (Binds × SPlace × Expr) := do
  let (bs, p, t) ← elabRefArg ctx stx excl true
  if let .slice _ _ := t then
    unless p matches .range .. do
      throwErrorAt stx "a slice view (a slice parameter or borrow) is not an extern buffer yet: \
        Core's extern buffer `Buf.slice` is a slice `a[lo...<hi]` of a byte array place"
  let .range q .. := p | throwErrorAt stx "an extern buffer is a slice `a[lo...<hi]` of a byte array"
  if let some (STy.slice _ _) := (lookupVar ctx q.root).map (·.ty) then
    if q matches .var .. then
      throwErrorAt stx "a sub-slice of a slice view is not an extern buffer yet: Core's extern \
        buffer `Buf.slice` is a slice `a[lo...<hi]` of a byte array place"
  let .slice e n := t | throwErrorAt stx "an extern buffer is a slice `a[lo...<hi]` of a byte array"
  unless (match e with | .other _ c _ _ => c.isConstOf ``UInt8 | _ => false) do
    throwErrorAt stx "an extern buffer is a slice of a byte array (`Arr U8 n`), but its \
      elements have type {e}"
  return (bs, p, n)

/-- Read a place, copying its value. -/
partial def readPlace (ctx : Ctx) (stx : Syntax) (exp? : Option STy) : M (AExp × STy) := do
  let (bs, p, t) ← elabPlace ctx stx
  expect stx exp? t
  if t.linear then
    throwErrorAt stx "cannot copy the linear value of type {t} out of a place (it would be used \
      twice); move a whole variable, or `take` it out of a `Slots`"
  return (wrap bs (.read stx p t), t)

/-- Elaborate a term of the surface language to named ANF, checking it against `exp?`. -/
partial def elabE (ctx : Ctx) (stx : Syntax) (exp? : Option STy) : M (AExp × STy) := do
  if let some (bs, e, t) ← elabQty? ctx stx then
    expect stx exp? t
    return (wrap bs e, t)
  match stx with
  | `(($e)) => elabE ctx e exp?
  | `(($e : $ty)) =>
    let t ← elabTy ty
    expect stx exp? t
    elabE ctx e (some t)
  | `($_:num) | `($_:char) | `(()) =>
    let (_, a, t) ← elabAtom ctx stx exp?
    return (.atom a, t)
  | `($x:ident) => elabIdent ctx stx x exp?
  | `(let $x:ident := $v; $b) => elabLet ctx x none v (elabE · b exp?) .own
  | `(let $x:ident : $ty := $v; $b) => elabLet ctx x (some ty) v (elabE · b exp?) .own
  | `(let ($x:ident, $y:ident) := $v; $b) => elabLet2 ctx x y v (elabE · b exp?)
  | `(let _ := $v; $b) =>
    let x ← fresh
    elabLet ctx (mkIdentFrom v x) none v (elabE · b exp?) .own
  | `(if $c then $t else $e) =>
    let (bs, ca, _) ← elabAtom ctx c (some .bool)
    let (ta, tt) ← elabE ctx t exp?
    let (ea, _) ← elabE ctx e (some tt)
    return (wrap bs (.ite stx ca ta ea), tt)
  | `($a[$i]?) =>
    let (bs, p, t) ← elabPlace ctx (← `($a[$i]))
    unless p.checkable do
      throwErrorAt stx "`[…]?` has no checked form on a `Slots` cell or a slice element: occupancy \
        is not observable at run time (doc/design/arenas.md (Slots)); write `[…]` and prove the obligation"
    expect stx exp? (.result .unit t)
    if t.linear then throwErrorAt stx "cannot copy the linear value of type {t} out of a place"
    let g ← fresh; let e ← fresh; let o ← fresh; let v ← fresh
    let rt := STy.result .unit .unit
    return (wrap bs (.let_ g .missing rt (.guard stx (.valid p))
      (.match_ stx .unit .unit (.var g .missing) e (.err .unit t (.lit .unit (mkConst ``Unit.unit)))
        o (.let_ v .missing t (.read stx p t) (.ok .unit t (.var v .missing))))), .result .unit t)
  | `($e.$f:ident) =>
    -- `e.toUInt64`, also after fields, where `e.g.toUInt8.toUInt64` is `e` with the identifier
    -- `g.toUInt8.toUInt64`.
    match f.getId.components.reverse with
    | c :: rest =>
      if c == `toUInt64 || c == `toUInt8 || c == `toUsize then
        let base ← if rest.isEmpty then pure e.raw
          else `($e.$(mkIdentFrom f (rest.reverse.foldl (· ++ ·) .anonymous)):ident)
        elabConv ctx stx base c exp?
      else readPlace ctx stx exp?
    | [] => readPlace ctx stx exp?
  | `($_[$_]) | `($_[$_]!) | `($_.$_:fieldIdx) =>
    readPlace ctx stx exp?
  | `($f:ident $args*) => elabApp ctx stx f args exp?
  | `(match $s:term with $alts:matchAlt*) => elabMatch ctx stx s alts exp? (elabE · · ·)
  | `(!$c) =>
    let (bs, as) ← elabAtoms ctx [c] [some .bool]
    expect stx exp? .bool
    return (wrap bs (.prim ⟨``Prim.not, [.bool], .bool⟩ (as.map (·.1))), .bool)
  | `(~~~$c) =>
    let (bs, as) ← elabAtoms ctx [c] [none]
    if as.any (·.2 == .usize) then
      throwErrorAt stx "`~~~` is not an operation on usize, which has only the checked \
        `+ - * / %` and the comparisons: convert with `.toUInt64` for wrapping or bitwise arithmetic"
    for (_, t) in as do expect c (some .u64) t
    expect stx exp? .u64
    return (wrap bs (.prim ⟨``Prim.bnot, [.u64], .u64⟩ (as.map (·.1))), .u64)
  | `(⟨$args,*⟩) =>
    let some t := exp? | throwErrorAt stx "cannot infer the type of `⟨…⟩`; add a type ascription"
    elabPositional ctx stx t args.getElems
  | `(#v[$args,*]) =>
    let args := args.getElems
    let et? := match exp? with | some (.arr e _) => some e | _ => none
    let (bs, as) ← elabAtoms ctx (args.toList.map (·.raw)) (args.toList.map fun _ => et?)
    let e := (as.head?.map (·.2)).getD (et?.getD .u64)
    for (_, t) in as, s in args do unless t == e do
      throwErrorAt s "type mismatch: expected {e}, but this has type {t}"
    let t := STy.arr e (toExpr args.size)
    expect stx exp? t
    return (wrap bs (.mk (mkApp2 (mkConst ``Ctor.vec) e.toTy (toExpr args.size))
      (List.replicate args.size e) t (as.map (·.1))), t)
  | _ => elabEOther ctx stx exp?

/-- The forms that `elabE` does not match by a quotation pattern: loops, `let mut`, assignment,
references, structure instances, `.c` constructors and binary operators. They are a function of
their own because a quotation `match` copies its fallback branch into every failure path, which
makes the compiled code of one large function very large. -/
partial def elabEOther (ctx : Ctx) (stx : Syntax) (exp? : Option STy) : M (AExp × STy) := do
  match stx.getKind with
  | `Array.«term__[_:_]» => readPlace ctx stx exp?
  -- A nested block `(do …)`, in which `return` is not supported.
  | ``Lean.Parser.Term.do => elabSeq {} ctx (doSeqItems stx[1]) none exp?
  | ``mpRefMut | ``mpRefShr =>
    throwErrorAt stx "a reference `&p` / `&mut p` can only be passed to a function or bound by \
      `let r := &mut p; …`"
  | ``Lean.Parser.Term.structInst => elabStructInst ctx stx exp?
  | ``Lean.Parser.Term.dotIdent => elabDotCtor ctx stx stx[1] #[] exp?
  | ``Lean.Parser.Term.app =>
    if stx[0].getKind == ``Lean.Parser.Term.dotIdent then
      elabDotCtor ctx stx stx[0][1] stx[1].getArgs exp?
    else throwErrorAt stx "unsupported syntax in `mp def`"
  | _ =>
  if stx.isStrLit?.isSome then
    throwErrorAt stx "a string literal can only be passed to a `Bytes` parameter of an extern"
  -- Binary operators `a op b`.
  if stx.getNumArgs == 3 && stx[1].isAtom then
    let op := stx[1].getAtomVal
    -- `a && b` and `a || b` short-circuit as in Lean, so `b` is evaluated, and its obligations
    -- such as those of `s[i]` must hold, only when `a` does not decide the result. A right
    -- operand whose evaluation has no obligations and no effects keeps the strict primitive.
    if op == "&&" || op == "||" then
      let (bs₁, a, _) ← elabAtom ctx stx[0] (some .bool)
      let (bs₂, b, _) ← elabAtom ctx stx[2] (some .bool)
      expect stx exp? .bool
      if bs₂.all (·.2.2.isInert) then
        let p : PrimInfo := ⟨if op == "&&" then ``Prim.and else ``Prim.or, [.bool, .bool], .bool⟩
        return (wrap (bs₁ ++ bs₂) (.prim p [a, b]), .bool)
      let rhs := wrap bs₂ (.atom b)
      let lit (v : Bool) : AExp := .atom (.lit .bool (toExpr v))
      return (wrap bs₁ (if op == "&&" then .ite stx a rhs (lit false) else .ite stx a (lit true) rhs),
        .bool)
    -- The checked forms, such as `a +? b`.
    if (checkedOps.lookup op).isSome then
      let (bs, a, b, t, _) ← elabOperands ctx stx[0] stx[2] (op := op) fun s t => do
        unless t == .u64 || t.isU8 do
          throwErrorAt s "`{op}` needs UInt64 or UInt8 operands, but this has type {t}{wordHint t}"
      expect stx exp? (.result .unit t)
      let some e ← checkedAExp fresh op t (if t.isU8 then some (zext8Info t, trunc8Info t) else none)
        a b | throwErrorAt stx "internal error: checked operator {op}"
      return (wrap bs e, .result .unit t)
    if let some p := binOps.lookup op then
      -- The seeded bug `plain-wraps` drops the obligation of `+`, which Tests/Overflow.lean catches.
      let p := if op == "+" && (← doMutant "plain-wraps") then { p with con := ``Prim.add } else p
      unless p.ins == [.u64, .u64] do
        let (bs, as) ← elabAtoms ctx [stx[0], stx[2]] (p.ins.map some)
        expect stx exp? p.out
        return (wrap bs (.prim p (as.map (·.1))), p.out)
      let (bs, a, b, t, tb) ← elabOperands ctx stx[0] stx[2] (op := op) fun s t => do
        unless t == .u64 || t.isU8 || t.isQty || t == .usize do
          throwErrorAt s "`{op}` needs UInt64, usize or UInt8 operands, but this has type {t}"
      if t == .usize then
        let some (pw, swap) := wordOps.lookup op
          | throwErrorAt stx "`{op}` is not an operation on usize, which has only the checked \
              `+ - * / %` and the comparisons: convert with `.toUInt64` for wrapping or bitwise \
              arithmetic"
        expect stx exp? pw.out
        -- The seeded bug `size-sub-swap` swaps the operands of `-`, which Tests/Usize.lean catches.
        let swap := swap != (op == "-" && (← doMutant "size-sub-swap"))
        -- The seeded bug `size-mul-wide` multiplies sizes with the wrapping product, without the
        -- check against `Word.max`, which Tests/Usize.lean catches.
        let pw := if op == "*" && (← doMutant "size-mul-wide") then
          { pw with con := ``Prim.mulWrap } else pw
        return (wrap bs (.prim pw (if swap then [b, a] else [a, b])), pw.out)
      if t.isQty || tb.isQty then
        let out ← ofExceptAt stx (qtyBinOp op t tb)
        expect stx exp? out
        return (wrap bs (.prim p [a, b]), out)
      if t == .u64 then
        expect stx exp? p.out
        return (wrap bs (.prim p [a, b]), p.out)
      -- For bytes, both operands are widened with `zext8`, the operation is done on words, and an
      -- arithmetic result is narrowed to its low byte with `trunc8`, which is the byte
      -- operation's result. `+% -% *%` wrap modulo 2^8 because 2^8 divides 2^64, and `/ %` and
      -- the bitwise operations of bytes below 2^8 stay below 2^8.
      if op == "<<<" || op == ">>>" then
        throwErrorAt stx "shifts of UInt8 are not in the language (a UInt8 shift takes its \
          amount mod 8): widen with `.toUInt64`, shift, and narrow with `.toUInt8`"
      let (zb, x, y) ← widen8 t a b
      -- For `+ - *` of bytes the word operation wraps and the narrowing carries the obligation.
      -- `/ %` keep their word obligation, since a widened divisor is zero exactly when it was.
      let (p, nuw) := bytePrim p
      let e := AExp.prim p [x, y]
      if p.out == .bool then
        expect stx exp? .bool
        return (wrap (bs ++ zb) e, .bool)
      expect stx exp? t
      let z ← fresh
      let narrow : PrimInfo := if nuw then { trunc8Info t with con := ``Prim.trunc8Nuw } else trunc8Info t
      return (wrap (bs ++ zb ++ #[(z, .u64, e)]) (.prim narrow [.var z .missing]), t)
    if op == "==" || op == "!=" || op == "≠" then
      let (bs, a, b, t, tb) ← elabOperands ctx stx[0] stx[2] (op := op) fun _ _ => pure ()
      expect stx exp? .bool
      if let .adt E .. := t then
        return ← elabEnumEq ctx stx bs a b t E (op == "==")
      if t.isQty || tb.isQty then
        discard <| ofExceptAt stx (qtyBinOp op t tb)
        let p := if op == "==" then ``Prim.eq else ``Prim.ne
        return (wrap bs (.prim ⟨p, [.u64, .u64], .bool⟩ [a, b]), .bool)
      if t.isU8 then
        let (zb, x, y) ← widen8 t a b
        let p := if op == "==" then ``Prim.eq else ``Prim.ne
        return (wrap (bs ++ zb) (.prim ⟨p, [.u64, .u64], .bool⟩ [x, y]), .bool)
      if t == .usize then
        let p := if op == "==" then ``Prim.eqW else ``Prim.neW
        return (wrap bs (.prim ⟨p, [.usize, .usize], .bool⟩ [a, b]), .bool)
      let p : PrimInfo ← match t with
        | .u64 => pure ⟨``Prim.eq, [.u64, .u64], .bool⟩
        | .bool => pure ⟨``Prim.beq, [.bool, .bool], .bool⟩
        | _ => throwErrorAt stx "equality is only available on UInt64, usize, UInt8, Bool and enums, \
            not {t}"
      let e := AExp.prim p [a, b]
      if op == "==" then return (wrap bs e, .bool)
      if t == .u64 then
        return (wrap bs (.prim ⟨``Prim.ne, [.u64, .u64], .bool⟩ [a, b]), .bool)
      let x ← fresh
      return (wrap bs (.let_ x .missing .bool e
        (.prim ⟨``Prim.not, [.bool], .bool⟩ [.var x .missing])), .bool)
  throwErrorAt stx "unsupported syntax in `mp def`"

/-- `a == b` on an enum whose constructors have no fields. When the enum has tests, it is the test
of the other side when one side is a constructor, and otherwise the `match` of `a` whose arm for
each constructor is the test of `b` for it. Without tests it is the `match` of `a` whose arm for
each constructor `c` is `match b with | c => true | _ => false`. With `eq` unset it is `a != b`,
the negation. -/
partial def elabEnumEq (ctx : Ctx) (stx : Syntax) (bs : Binds) (a b : SAtom) (t : STy) (E : Name)
    (eq : Bool) : M (AExp × STy) := do
  let some { kind := .enum vs _, .. } := lookupAdt (← getEnv) E
    | throwErrorAt stx "equality is only available on UInt64, UInt8, Bool and enums, not {t}"
  if let some v := vs.find? (·.hasField) then
    throwErrorAt stx "equality on an enum needs constructors without fields, but `{v.ctor}` \
      has one"
  -- The seeded bug `enum-eq-ne` answers `true` for different constructors.
  let mutant ← doMutant "enum-eq-ne"
  if (← getEnv).contains (E ++ `test0) then
    -- The test of `s` for constructor `i`, whose arms answer for equal and different tags.
    let test (s : SAtom) (i : Nat) : M AExp := do
      let lit (v : Bool) : AExp := .atom (.lit .bool (toExpr v))
      return .case stx s (mkConst (E ++ Name.mkSimple s!"test{i}")) t .unit .unit (← fresh)
        .missing (lit eq) (← fresh) (lit (if mutant then eq else !eq))
    -- The constructor that an operand `.c` or `E.c` names, whose other operand is elaborated
    -- again alone, so that the constructor is not built.
    let ctorOf (s : Syntax) : Option Nat :=
      let s := unparen s
      let n? := if s.getKind == ``Lean.Parser.Term.dotIdent then some s[1].getId
        else if s.isIdent && s.getId.components.length ≥ 2 &&
          (lookupLocal ctx s.getId.components.head!).isNone then some s.getId
        else none
      n?.bind fun n => vs.findIdx? fun v => v.ctor == n || n.isSuffixOf v.ctor
    for (c, o) in [(stx[2], stx[0]), (stx[0], stx[2])] do
      if let some i := ctorOf c then
        let (bs', x, _) ← elabAtom ctx o (some t)
        return (wrap bs' (← test x i), .bool)
    let alts ← (vs.zipIdx).mapM fun (v, i) => do
      let alt ← `(Parser.Term.matchAltExpr| | $(mkIdent v.ctor):ident => $(quote i):num)
      return (⟨alt.raw⟩ : TSyntax ``Parser.Term.matchAlt)
    return ← elabEnumMatch ctx stx bs a E t alts (some .bool) fun _ rhs _ => do
      return (← test b rhs.isNatLit?.get!, .bool)
  let (b₁, ctx, xa) ← atomIdent ctx stx[0] a t
  let (b₂, ctx, xb) ← atomIdent ctx stx[2] b t
  let tt := mkIdent `true
  let ne := if mutant then tt else mkIdent `false
  let alts ← vs.mapM fun v => do
    let c := mkIdent v.ctor
    let inner ← `(match $(⟨xb⟩):term with | $c:ident => $tt | _ => $ne)
    `(Parser.Term.matchAltExpr| | $c:ident => $inner)
  let m ← `(match $(⟨xa⟩):term with $alts:matchAlt*)
  let (e, _) ← elabE ctx (← if eq then pure m else `(!$m)) (some .bool)
  return (wrap (bs ++ b₁ ++ b₂) e, .bool)

/-- The two operands of a binary operator `op`, which have one type, and their types. The type is
inferred from the operand that is not a numeric literal, so `32 == s[i]` compares bytes. With a
quantity the types may differ, as in `q * 3`, `n * q` or a unit mismatch that `qtyBinOp`
reports, and a numeral next to a quantity is a `UInt64`. -/
partial def elabOperands (ctx : Ctx) (l r : Syntax) (check : Syntax → STy → M Unit)
    (op := "") : M (Binds × SAtom × SAtom × STy × STy) := do
  let isLit (s : Syntax) := isNumLit (unparen s)
  let other (t : STy) (s : Syntax) : Option STy :=
    if t.isQty then (if isLit s then some .u64 else none)
    else if t == .u64 && (op == "*" || op == "*%") && !isLit s then none else some t
  let same (t tb : STy) (s : Syntax) : M Unit := do
    unless t.isQty || tb.isQty do expect s (some t) tb
  -- A size variable of a generic definition takes the type of the other operand, as a numeral
  -- does.
  let sizeVar (s : Syntax) : M Bool := do
    let s := unparen s
    unless s.isIdent && (lookupLocal ctx s.getId).isNone do return false
    let some d := (← getLCtx).findFromUserName? s.getId | return false
    return (← instantiateMVars d.type) == Lean.mkConst ``Nat
  let litL := isLit l || (← sizeVar l)
  let litR := isLit r || (← sizeVar r)
  if litL && !litR then
    let (bs₂, b, t) ← elabAtom ctx r none
    check r t
    let (bs₁, a, ta) ← elabAtom ctx l (other t l)
    return (bs₁ ++ bs₂, a, b, ta, t)
  let (bs₁, a, t) ← elabAtom ctx l none
  check l t
  let (bs₂, b, tb) ← elabAtom ctx r (other t r)
  same t tb r
  return (bs₁ ++ bs₂, a, b, t, tb)

/-- The quantity forms, which are erased to `UInt64`. They are a count `U e` of a unit `U`, the
count `q.val`, and the conversions `q.to V`, `q.to? V`, `q.toFloor V` and `q.toCeil V`. Any other
syntax gives `none`. -/
partial def elabQty? (ctx : Ctx) (stx : Syntax) : M (Option (Binds × AExp × STy)) := do
  -- The receiver and method of `q.m args` or `(e).m args`.
  let recv? (f : Syntax) : Option (Syntax × Name) :=
    if f.isIdent then
      let cs := f.getId.components
      if cs.length ≥ 2 && (lookupLocal ctx cs.head!).isSome then
        some (mkIdentFrom f (cs.dropLast.foldl (· ++ ·) .anonymous), cs.getLast!)
      else none
    else if f.getKind == ``Lean.Parser.Term.proj && f[2].isIdent then some (f[0], f[2].getId)
    else none
  let (f, args) :=
    if stx.getKind == ``Lean.Parser.Term.app then (stx[0], stx[1].getArgs) else (stx, #[])
  match recv? f with
  | some (q, `val) =>
    unless args.isEmpty do return none
    let (bs, a, t) ← elabAtom ctx q none
    unless t.isQty do return none
    return some (bs, .atom a, .u64)
  | some (q, meth) =>
    unless qtyMethods.contains meth && args.size == 1 do return none
    let (bs, a, t) ← elabAtom ctx q none
    unless t.isQty do
      throwErrorAt q "`.{meth}` converts quantities, but this has type {t}"
    let some tgt ← unitSTy? args[0]!
      | throwErrorAt args[0]! "`.{meth}` needs a unit (declared by `mp unit`)"
    let c ← ofExceptAt stx (qtyConv meth t tgt)
    return some (bs, ← qtyConvE fresh c a tgt, qtyConvTy meth tgt)
  | none =>
    unless f.isIdent && args.size == 1 && (lookupLocal ctx f.getId).isNone do return none
    let some t ← unitSTy? f | return none
    let (bs, a, _) ← elabAtom ctx args[0]! (some .u64)
    return some (bs, .atom a, t)

/-- Widen two byte atoms to words with `zext8`, binding each to a fresh temporary. -/
partial def widen8 (u8 : STy) (a b : SAtom) : M (Binds × SAtom × SAtom) := do
  let x ← fresh; let y ← fresh
  return (#[(x, .u64, .prim (zext8Info u8) [a]), (y, .u64, .prim (zext8Info u8) [b])],
    .var x .missing, .var y .missing)

/-- The conversions `e.toUInt64`, which widens a `UInt8` with `Prim.zext8`, turns a `usize` into a
word and is the identity on `UInt64`, `e.toUInt8`, which takes the low byte of a `UInt64` with
`Prim.trunc8`, takes that of a `usize` with the obligation that it fits, and is the identity on
`UInt8`, and `e.toUsize`, which turns a `UInt64` into a size with the obligation that it fits,
widens a `UInt8` and is the identity on `usize`. On any other type `e.toUInt64` is read as a field
of a place. -/
partial def elabConv (ctx : Ctx) (stx base : Syntax) (conv : Name) (exp? : Option STy) :
    M (AExp × STy) := do
  let (bs, a, t) ← elabAtom ctx base none
  let prim (c : Name) (out : STy) : M (AExp × STy) := do
    expect stx exp? out
    return (wrap bs (.prim ⟨c, [t], out⟩ [a]), out)
  if conv == `toUInt64 then
    if t == .u64 then expect stx exp? .u64; return (wrap bs (.atom a), .u64)
    if t.isU8 then expect stx exp? .u64; return (wrap bs (.prim (zext8Info t) [a]), .u64)
    if t == .usize then return ← prim ``Prim.wordToU64 .u64
  else if conv == `toUsize then
    if t == .usize then expect stx exp? .usize; return (wrap bs (.atom a), .usize)
    if t == .u64 then return ← prim ``Prim.wordOfU64 .usize
    if t.isU8 then return ← prim ``Prim.wordOfU8 .usize
  else
    if t.isU8 then expect stx exp? t; return (wrap bs (.atom a), t)
    if t == .u64 then
      let u8 ← u8STy
      expect stx exp? u8
      return (wrap bs (.prim (trunc8Info u8) [a]), u8)
    if t == .usize then return ← prim ``Prim.wordToU8 (← u8STy)
  match t with
  | .adt .. | .pair .. => readPlace ctx stx exp?
  | _ => throwErrorAt stx "`.{conv}` converts between UInt8, UInt64 and usize, not from {t}"

/-- An identifier, which is a local, a field path of a local that is read, `true` or `false`, a
constructor without a field, or a call of a function without parameters. -/
partial def elabIdent (ctx : Ctx) (stx : Syntax) (x : TSyntax `ident) (exp? : Option STy) :
    M (AExp × STy) := do
  let n := x.getId
  if (cursorField? ctx n).isSome then
    let (bs, a, t) ← elabAtom ctx stx exp?
    return (wrap bs (.atom a), t)
  if let some c := cursorOf? ctx n then
    -- The result of a function declared `: view s` is a cursor over the slice under `s`, as the
    -- pair of its bounds.
    if let some (s, root) ← viewRetRef.get then
      if exp? == some (.pair .usize .usize) then
        unless c.cursor? == some root do
          throwErrorAt x "the result is a view of `{s}`: return a cursor over `{s}`"
        return ← elabPositional ctx stx (.pair .usize .usize)
          #[cursorId x n "lo", cursorId x n "hi"]
    throwErrorAt x "the cursor `{n}` is a view of a slice and has no value of its own: pass it as \
      `&{n}`, or read `{n}.len` or `{n}[i]`"
  if (lookupLocal ctx n).isSome || (viewLen? ctx n).isSome || n == `true || n == `false then
    let (_, a, t) ← elabAtom ctx stx exp?
    return (.atom a, t)
  if let some h := n.components.head? then
    if n.components.length ≥ 2 && (lookupLocal ctx h).isSome then
      if let some c := n.components.getLast? then
        if c == `toUInt64 || c == `toUInt8 || c == `toUsize then
          let base := mkIdentFrom x (n.components.dropLast.foldl (· ++ ·) .anonymous)
          return ← elabConv ctx stx base c exp?
      return ← readPlace ctx stx exp?
  if let some (adt, c) ← resolveCtor n then
    return ← elabCtorApp ctx stx adt c #[] exp?
  if let some r ← elabCtorConst ctx stx x #[] exp? then return r
  if (← resolveEntry x).isNone then
    -- A size variable `n` of a generic definition, as the literal `UInt64.ofNat n`, which is a
    -- size where a size is expected and a word otherwise.
    if let some d := (← getLCtx).findFromUserName? n then
      if (← instantiateMVars d.type) == Lean.mkConst ``Nat then
        let t : STy := if exp? == some .usize then .usize else .u64
        expect stx exp? t
        return (.atom (.lit t (mkApp (Lean.mkConst ``UInt64.ofNat) d.toExpr)), t)
    if let some (a, t) ← constAtom? x then
      expect stx exp? t
      return (.atom a, t)
    throwErrorAt x "unknown variable `{n}`"
  elabApp ctx stx x #[] exp?

/-- `let x := v; b`, with an optional type and `kind` either `let` or `let mut`, and the scoped
borrows `let r := &mut p; b` and `let r := &p; b`. -/
partial def elabLet (ctx : Ctx) (x : TSyntax `ident) (ty? : Option Syntax) (v : Syntax)
    (body : Ctx → M (AExp × STy)) (kind : LKind) : M (AExp × STy) := do
  checkShadow ctx x.getId x
  let v := unparen v
  if v.getKind == ``mpRefMut || v.getKind == ``mpRefShr then
    if ty?.isSome then throwErrorAt v "a borrow takes no type ascription"
    return ← elabBorrow ctx x (v.getKind == ``mpRefMut) v v[1] body
  let vt? ← ty?.mapM elabTy
  let (va, vt) ← elabE ctx v vt?
  let x' ← bindName ctx x.getId
  let (ba, bt) ← body (mkLocal x.getId x' vt kind :: ctx)
  return (splice va x' vt ba, bt)

/-- `let (x, y) := &mut (a[i], a[j]); b`, which binds two references to two elements of one
array or slice for the rest of the block `b`, with the obligation that the indices differ, or
`let (x, y) := &(a[i], a[j]); b`, which is two nested shared borrows and needs no such obligation.
The body of the mutable form hands back its result with the final `x` and `y`. -/
partial def elabLet2 (ctx : Ctx) (x y : TSyntax `ident) (v : Syntax)
    (k : Ctx → M (AExp × STy)) : M (AExp × STy) := do
  checkShadow ctx x.getId x
  checkShadow ctx y.getId y
  if x.getId == y.getId then throwErrorAt y "`{y.getId}` is bound twice"
  let v := unparen v
  unless v.getKind == ``mpRefMut || v.getKind == ``mpRefShr do
    throwErrorAt v "`let (x, y) := …` in `mp def` binds two references, \
      `&mut (a[i], a[j])` or `&(a[i], a[j])`"
  let pStx := unparen v[1]
  unless v.getKind == ``mpRefMut do
    let `(($a, $b)) := pStx | throwErrorAt pStx "expected two places `(p, q)`"
    return ← elabBorrow ctx x false v a fun ctx' => elabBorrow ctx' y false v b k
  let (bs, p, pt) ← elabPlace ctx pStx
  let .pair2 .. := p | throwErrorAt pStx "`let (x, y) := &mut …` borrows two elements of one \
    array or slice, `(a[i], a[j])`"
  let .pair t _ := pt | throwError "internal error: borrow of two places at {pt}"
  requireMutable ctx p "borrow mutably"
  let x' ← bindName ctx x.getId
  let y' ← bindName ctx y.getId
  -- `y` is innermost, as `Exp.borrowMut2` binds it at index 0
  let ctx' := mkLocal y.getId y' t .mut :: mkLocal x.getId x' t .mut :: ctx
  let (ba, u) ← k ctx'
  let body ← mapTail ba u fun a => pure (mkPair2E u t a (.var x' .missing) (.var y' .missing))
  let z ← fresh
  return (wrap bs (.borrow2 v p t x' x y' y body u z (.atom (.var z .missing))), u)

/-- `let r := &mut p; b` or `let r := &p; b`, where the borrow lasts for `b`, the rest of the
block. -/
partial def elabBorrow (ctx : Ctx) (r : TSyntax `ident) (excl : Bool) (ref pStx : Syntax)
    (k : Ctx → M (AExp × STy)) : M (AExp × STy) := do
  let (bs, p, t) ← elabPlace ctx pStx
  if let .pair2 .. := p then
    throwErrorAt pStx "two elements are borrowed as two references, \
      `let ({r.getId}₁, {r.getId}₂) := {if excl then "&mut" else "&"} {pStx.prettyPrint}`"
  if excl then requireMutable ctx p "borrow mutably"
  let r' ← bindName ctx r.getId
  let ctx' := { mkLocal r.getId r' t (if excl then .mut else .shr) with len? := placeLen? ctx p }
    :: ctx
  let (ba, u) ← k ctx'
  let body ← if excl then
      mapTail ba u fun a => pure (mkPairE u t a (.var r' .missing))
    else pure ba
  let y ← fresh
  return (wrap bs (.borrow ref excl p t r' r body u y (.atom (.var y .missing))), u)

/-- A constructor application `E.c a` or `S.mk a b`, or a constructor without a field. -/
partial def elabCtorApp (ctx : Ctx) (stx : Syntax) (adt : AdtInfo) (c : Name)
    (args : Array Syntax) (exp? : Option STy) : M (AExp × STy) := do
  -- A parameterised type is taken at the expected type's arguments.
  let t ← if adt.params.isEmpty then pure (STy.adt adt.name adt.lin #[] #[]) else
    match exp? with
    | some t@(.adt n _ _ _) => if n == adt.name then pure t else
        throwErrorAt stx "expected {t}, but `{c}` builds a `{adt.name}`"
    | _ => throwErrorAt stx "the arguments of the parameterised type `{adt.name}` are not known \
        here: give the expected type (`let x : {adt.name} … := …`)"
  let is := match t with | .adt _ _ _ is => is | _ => #[]
  expect stx exp? t
  match adt.kind with
  | .enum vs _ =>
    let some v := vs.find? (·.ctor == c) | throwErrorAt stx "internal error: constructor {c}"
    let mkC := mkAppN (mkConst v.mkC) is
    if v.hasField then
      unless args.size == 1 do throwErrorAt stx "`{c}` takes one argument"
      let pay ← (v.payload.mapExpr (·.instantiateRev is)).refresh
      let (bs, a, _) ← elabAtom ctx args[0]! (some pay)
      return (wrap bs (.mk mkC [pay] t [a]), t)
    unless args.isEmpty do throwErrorAt stx "`{c}` takes no argument"
    return (.mk mkC [.unit] t [.lit .unit (mkConst ``Unit.unit)], t)
  | .struct _ _ => elabPositional ctx stx t args

/-- A struct or pair from its fields in order, as in `S.mk a b` or `⟨a, b⟩`. -/
partial def elabPositional (ctx : Ctx) (stx : Syntax) (t : STy) (args : Array Syntax) :
    M (AExp × STy) := do
  match t with
  | .pair a b =>
    unless args.size == 2 do throwErrorAt stx "a pair has two components"
    let (bs, as) ← elabAtoms ctx args.toList [some a, some b]
    return (wrap bs (mkPairE a b as[0]!.1 as[1]!.1), t)
  | .adt S _ _ is =>
    let some { kind := .struct fs ctorC, .. } := lookupAdt (← getEnv) S
      | throwErrorAt stx "`{S}` is not a struct"
    let fs ← fieldsAt fs is
    let some cc := ctorC
      | throwErrorAt stx "`{S}` has proof fields: it cannot be built in `mp def`"
    requireUnsealed stx S "be built"
    unless args.size == fs.size do
      throwErrorAt stx "`{S}` has {fs.size} field(s), got {args.size}"
    let (bs, as) ← elabAtoms ctx args.toList (fs.toList.map (some ·.ty))
    return (wrap bs (.mk (mkAppN (mkConst cc) is) (fs.toList.map (·.ty)) t (as.map (·.1))), t)
  | _ => throwErrorAt stx "`⟨…⟩` builds a struct or a pair, but the expected type is {t}"

/-- The structure instances `{ x := a, y := b }`, `{ x := a : S }` and `{ p with x := v }`. -/
partial def elabStructInst (ctx : Ctx) (stx : Syntax) (exp? : Option STy) : M (AExp × STy) := do
  let t ← if stx[4].getNumArgs == 2 then elabTy stx[4][1] else
    match exp? with
    | some t => pure t
    | none => throwErrorAt stx "cannot infer the struct type; write `\{ x := a : S }`"
  expect stx exp? t
  let .adt S _ _ is := t | throwErrorAt stx "a struct literal needs a struct type, not {t}"
  let some { kind := .struct fs ctorC, .. } := lookupAdt (← getEnv) S
    | throwErrorAt stx "`{S}` is not a struct"
  let fs ← fieldsAt fs is
  let some cc := ctorC | throwErrorAt stx "`{S}` has proof fields: it cannot be built in `mp def`"
  requireUnsealed stx S "be built"
  -- the given fields
  let mut given : Array (Name × Syntax × Syntax) := #[]
  for f in stx[2][0].getSepArgs do
    let lv := f[0][0]
    let some defn := f[1].getArgs.find? (·.getKind == ``Lean.Parser.Term.structInstFieldDef)
      | throwErrorAt f "expected `field := value`"
    unless fs.any (·.name == lv.getId) do throwErrorAt lv "`{S}` has no field `{lv.getId}`"
    if given.any (·.1 == lv.getId) then throwErrorAt lv "field `{lv.getId}` given twice"
    given := given.push (lv.getId, lv, defn[2])
  let src? := if stx[1].getNumArgs == 2 then some stx[1][0][0] else none
  let mut bs : Binds := #[]
  let mut atoms : Array SAtom := #[]
  for fi in fs do
    match given.find? (·.1 == fi.name) with
    | some (_, _, v) =>
      let (b, a, _) ← elabAtom ctx v (some fi.ty)
      bs := bs ++ b; atoms := atoms.push a
    | none =>
      let some src := src? | throwErrorAt stx "missing field `{fi.name}`"
      let (b, p, st) ← elabPlace ctx src
      unless st == t do throwErrorAt src "type mismatch: expected {t}, but this has type {st}"
      if fi.ty.linear then
        throwErrorAt src "field `{fi.name}` is linear: it cannot be copied from `{src}`"
      let x ← fresh
      bs := bs ++ b ++ #[(x, fi.ty, .read src (.field p (mkAppN (mkConst fi.lens) is) fi.idx fi.ty
        src) fi.ty)]
      atoms := atoms.push (.var x .missing)
  return (wrap bs (.mk (mkAppN (mkConst cc) is) (fs.toList.map (·.ty)) t atoms.toList), t)

/-- `.c a`, a constructor of the expected enum type. -/
partial def elabDotCtor (ctx : Ctx) (stx c : Syntax) (args : Array Syntax) (exp? : Option STy) :
    M (AExp × STy) := do
  let some (.adt E _ _ _) := exp?
    | throwErrorAt stx "cannot infer the type of `.{c.getId}`; write `E.{c.getId}`"
  let some adt := lookupAdt (← getEnv) E | throwErrorAt stx "internal error: {E}"
  elabCtorApp ctx stx adt (E ++ c.getId) args exp?

/-- A call of a function of the program, with the signature `info`: the arguments are bound by the function's parameter modes and the call is a `callB` or `callRefB` node. -/
partial def elabCallFn (ctx : Ctx) (stx : Syntax) (f : TSyntax `ident) (args : Array Syntax)
    (exp? : Option STy) (info : FnInfo) : M (AExp × STy) := do
  let fname := f.getId
  -- A generic callee's variables may be given by name, as in `f (A := impl) x`.
  let named := args.filter (·.getKind == ``Lean.Parser.Term.namedArgument)
  let args := args.filter (·.getKind != ``Lean.Parser.Term.namedArgument)
  if !named.isEmpty && (info.nGen == 0 || !info.genArgs.isEmpty) then
    throwErrorAt named[0]! "`{fname}` takes no named argument here"
  let info ← if info.nGen > 0 && info.genArgs.isEmpty then inferGen ctx stx info args exp? named
    else pure info
  let nVis := (List.range info.params.size).countP fun k => !isHiddenParam info.params k
  unless args.size == nVis do
    throwErrorAt stx "`{fname}` expects {nVis} argument(s), got {args.size}"
  expect stx exp? info.ret
  if !info.isRef then
    for a in args do
      let a := unparen a
      if a.getKind == ``mpRefMut || a.getKind == ``mpRefShr then
        throwErrorAt a "`{fname}` takes its arguments by value; drop the `&`"
    let (bs, as) ← elabAtoms ctx args.toList (info.params.toList.map (some ·.2.1))
    return (wrap bs (.call info (as.map (·.1))), info.ret)
  let mut bs : Binds := #[]
  let mut rargs : Array RArg := #[]
  let mut lastLen : Option SAtom := none
  let mut lastCursor : Option (Name × Syntax) := none
  let mut ai := 0
  for k in [0:info.params.size] do
    let (pn, pt, m) := info.params[k]!
    if isLenParam info.params k then
      -- The hidden length of the slice argument before it, which is the callee's `s.len`.
      let some l := lastLen | throwErrorAt stx "internal error: no slice length"
      rargs := rargs.push (.own l)
      continue
    if isCursorBound info.params k then
      -- The bound of the cursor argument before it, which the callee narrows in place.
      let some (x, ref) := lastCursor | throwErrorAt stx "internal error: no cursor argument"
      let b := match pn with | .str _ b => b | _ => "lo"
      -- The seeded bug `cursor-arg-swap` passes the bounds in the wrong order, which
      -- Tests/CursorParam.lean catches.
      let b := if ← doMutant "cursor-arg-swap" then (if b == "lo" then "hi" else "lo") else b
      rargs := rargs.push (.mut (.var (ctxVar ctx (.str x b)) ref))
      continue
    let a := unparen args[ai]!
    ai := ai + 1
    if let some c := cursorRootParam? pn then
      -- A cursor argument `&mut x` passes the slice under `x` and `x`'s bounds.
      let bad : MessageData := m!"parameter `{c}` of `{fname}` is a cursor: pass \
        `&mut x` for a cursor `x`, which `let mut x := s` binds over a slice `s`"
      unless a.getKind == ``mpRefMut && (unparen a[1]).isIdent do throwErrorAt a bad
      let xs := unparen a[1]
      let some hi := cursorOf? ctx xs.getId | throwErrorAt a bad
      unless hi.kind == .ownMut || hi.kind == .mut do
        throwErrorAt a "the cursor `{xs.getId}` does not narrow: bind it with `let mut` to pass \
          it as `&mut`"
      let (root, rt) ← cursorRoot ctx hi xs
      unless rt == pt do throwErrorAt a[1] "type mismatch: expected a cursor over {pt}, but \
        this is a cursor over {rt}"
      lastLen := placeLen? ctx root
      lastCursor := some (xs.getId, xs)
      rargs := rargs.push (.shr root)
      continue
    match m with
    | .own =>
      if a.getKind == ``mpRefMut || a.getKind == ``mpRefShr then
        throwErrorAt a "parameter `{pn}` of `{fname}` is passed by value; drop the `&`"
      let (b, atm, _) ← elabAtom ctx a (some pt)
      bs := bs ++ b; rargs := rargs.push (.own atm)
    | .shr | .mut =>
      let want := if m == .mut then ``mpRefMut else ``mpRefShr
      unless a.getKind == want do
        throwErrorAt a "parameter `{pn}` of `{fname}` is `{m.fmt pt}`: pass \
          `{if m == .mut then "&mut" else "&"} p` for a place `p`"
      let (b, p, t) ← elabRefArg ctx a[1] (m == .mut) (pt matches .slice ..)
      unless t == pt do
        if let (.slice _ n, .slice _ n') := (pt, t) then
          throwErrorAt a[1] "parameter `{pn}` of `{fname}` is a slice of an array of {n} \
            elements (`[T; {n}]`), but this is a slice of an array of {n'} elements"
        throwErrorAt a[1] "type mismatch: expected {pt}, but this has type {t}"
      if let .slice _ _ := pt then
        lastLen := placeLen? ctx p
        if lastLen.isNone then
          throwErrorAt a[1] "internal error: the length of this slice is unknown"
      if m == .mut then requireMutable ctx p "borrow mutably"
      bs := bs ++ b; rargs := rargs.push (if m == .mut then .mut p else .shr p)
  let x ← fresh
  return (wrap bs (.callRef stx info rargs.toList x (.atom (.var x .missing))), info.ret)

/-- A call of an extern function with the signature `info`. -/
partial def elabCallExt (ctx : Ctx) (stx : Syntax) (f : TSyntax `ident) (args : Array Syntax)
    (exp? : Option STy) (info : ExtInfo) : M (AExp × STy) := do
  let fname := f.getId
  let ins := info.params.filter fun (_, k) => k != .outByte
  unless args.size == info.caps.size + ins.size do
    throwErrorAt stx "extern `{fname}` expects {info.caps.size + ins.size} argument(s), got \
      {args.size}"
  -- The leading token arguments are not passed to the extern. Each is borrowed around the
  -- call, so that the borrow checker rejects a token that was moved.
  let mut toks : Array (Binds × SPlace × STy × Syntax) := #[]
  for (pn, cls) in info.caps, a in args do
    let a := unparen a
    let bad : MessageData := m!"the parameter `{pn}` of `{fname}` is a token: pass `&t` for a \
      token `t` of the capability `{cls}`"
    unless a.getKind == ``mpRefShr do throwErrorAt a bad
    let (tb, p, t) ← elabPlace ctx a[1]
    unless (← capClassOf? t) == some cls do throwErrorAt a bad
    toks := toks.push (tb, p, t, a)
  let holdToks (e : AExp) : M AExp := toks.foldrM (init := e) fun (tb, p, t, a) e => do
    let r ← fresh
    let y ← fresh
    return wrap tb (.borrow a false p t r a e .u64 y (.atom (.var y .missing)))
  let args := args.extract info.caps.size args.size
  let mut bs : Binds := #[]
  let mut eas := #[]
  let mut i := 0
  for (pn, k) in info.params do
    match k with
    | .word =>
      let a := args[i]!
      i := i + 1
      let (b, wa, _) ← elabAtom ctx a (some .u64)
      bs := bs ++ b
      eas := eas.push (EArg.word wa)
    | .bytes =>
      let a := args[i]!
      i := i + 1
      if let some s := a.isStrLit? then
        eas := eas.push (EArg.bytes (strBytes s))
      else
        let a := unparen a
        unless a.getKind == ``mpRefShr do
          throwErrorAt a "the buffer `{pn}` of `{fname}` is a string literal or a shared slice \
            `&a[lo...<hi]` of a byte array"
        let (b, p, _) ← elabByteSlice ctx a[1] false
        bs := bs ++ b
        eas := eas.push (EArg.slice p)
    | .sliceOut =>
      let a := unparen args[i]!
      i := i + 1
      unless a.getKind == ``mpRefMut do
        throwErrorAt a "the buffer `{pn}` of `{fname}` is a mutable slice `&mut a[lo...<hi]` of a \
          byte array"
      let (b, p, _) ← elabByteSlice ctx a[1] true
      requireMutable ctx p "pass as a mutable slice"
      bs := bs ++ b
      eas := eas.push (EArg.sliceOut p)
    | .wordOut =>
      let a := unparen args[i]!
      i := i + 1
      unless a.getKind == ``mpRefMut do
        throwErrorAt a "the second result `{pn}` of `{fname}` is a mutable place `&mut x` of type \
          `UInt64`"
      let (b, p, t) ← elabPlace ctx a[1]
      unless t == .u64 do
        throwErrorAt a "the second result `{pn}` of `{fname}` is a place of type `UInt64`, and this \
          one has type {t}"
      requireMutable ctx p "pass as a second result"
      bs := bs ++ b
      eas := eas.push (EArg.wordOut p)
    | .outByte => eas := eas.push EArg.outByte
  expect stx exp? .u64
  if info.params.any (fun (_, k) => k == .sliceOut || k == .wordOut) then
    let x ← fresh
    return (wrap bs (← holdToks (.extMut stx info eas.toList x (.atom (.var x .missing)))), .u64)
  return (wrap bs (← holdToks (.ext info eas.toList)), .u64)

/-- An operation on a place written `p.op args`, such as a read, a write or a length of a slots value. -/
partial def elabPlaceOp (ctx : Ctx) (stx : Syntax) (f : TSyntax `ident) (args : Array Syntax)
    (exp? : Option STy) : M (AExp × STy) := do
  let comps := f.getId.components
  let meth := comps.getLast!
  let pid := mkIdentFrom f (comps.dropLast.foldl (· ++ ·) .anonymous)
  let (p, pt) ← placeOfIdent ctx pid
  let .slots t _ := pt
    | throwErrorAt f "`{meth}` is an operation on `Slots`, but `{pid.getId}` has type {pt}"
  let arity := if meth == `put then 2 else 1
  unless args.size == arity do throwErrorAt stx "`{meth}` takes {arity} argument(s)"
  let (bi, ia, _) ← elabAtom ctx args[0]! (some .usize)
  match meth.toString with
  | "put" =>
    requireMutable ctx p "write"
    let (bv, va, _) ← elabAtom ctx args[1]! (some t)
    expect stx exp? .unit
    return (wrap (bi ++ bv) (.put stx p ia va (.atom (.lit .unit (mkConst ``Unit.unit)))), .unit)
  | "take" =>
    requireMutable ctx p "write"
    expect stx exp? t
    let x ← fresh
    return (wrap bi (.take stx p ia x stx t (.atom (.var x .missing))), t)
  | "vacant?" | "full?" =>
    throwErrorAt f "`Slots` have no checked forms (doc/design/arenas.md (Slots): cells have no tags, \
      occupancy is known only to proofs); use `put`/`take`/`s[i]` with their obligations, or \
      an arena's checked operations"
  | _ => throwErrorAt f "unknown operation `{meth}` on `Slots` (`put`, `take`)"


/-- An application `f a b`. It is `ok` or `err`, an operation on a place such as `s.put i v`,
`s.take i`, `s.vacant? i` or `s.full? i`, a constructor, `Vector.replicate`, `Slots.empty`, a
call of an earlier `mp def`, or an extern call. -/
partial def elabApp (ctx : Ctx) (stx : Syntax) (f : TSyntax `ident) (args : Array Syntax)
    (exp? : Option STy) : M (AExp × STy) := do
  let fname := f.getId
  if fname == `ok || fname == `err then
    if let some t := exp? then
      if !(t matches .result _ _) then
        throwErrorAt stx "type mismatch: expected {t}, but `{fname} …` is a Result"
    let some (.result ε α) := exp?
      | throwErrorAt stx "cannot infer the Result type of `{fname}`; add a type ascription \
          `(… : Result ε α)`"
    unless args.size == 1 do throwErrorAt stx "`{fname}` takes one argument"
    let (bs, a, _) ← elabAtom ctx args[0]! (some (if fname == `ok then α else ε))
    return (wrap bs (if fname == `ok then .ok ε α a else .err ε α a), .result ε α)
  -- `x.f a…` for a cursor `x` is the call `f (&mut x) a…`.
  if let .str y m := fname then
    if (cursorOf? ctx y).isSome && !(y.isAnonymous) then
      return ← elabApp ctx stx (mkIdentFrom f (.mkSimple m))
        (#[cursorArg f y] ++ args) exp?
  if (lookupLocal ctx fname).isSome then
    throwErrorAt f "`{fname}` is a variable, not a function"
  -- Operations on places.
  let comps := fname.components
  if comps.length ≥ 2 && (lookupLocal ctx comps.head!).isSome then
    return ← elabPlaceOp ctx stx f args exp?
  -- Constructors and container builders.
  if let some (adt, c) ← resolveCtor fname then
    return ← elabCtorApp ctx stx adt c args exp?
  if fname == `Vector.replicate || fname == `Arr.replicate then
    unless args.size == 2 do throwErrorAt stx "`{fname}` takes a length and a value"
    let n ← match args[0]!.isNatLit? with
      | some n => pure (toExpr n)
      | none => sizeTerm args[0]!
    let et? := match exp? with | some (.arr e _) => some e | _ => none
    let (bs, a, e) ← elabAtom ctx args[1]! et?
    let t := STy.arr e n
    expect stx exp? t
    return (wrap bs (.mk (mkApp2 (mkConst ``Ctor.fill) e.toTy n) [e] t [a]), t)
  if fname == `Slots.empty then
    unless args.size == 1 do throwErrorAt stx "`Slots.empty` takes the number of cells"
    let some (.slots e m) := exp?
      | throwErrorAt stx "cannot infer the cell type of `Slots.empty`; add a type ascription"
    let n ← match args[0]!.isNatLit? with
      | some n => pure (toExpr n)
      | none => sizeTerm args[0]!
    unless m == n do throwErrorAt stx "type mismatch: expected {exp?.get!}, but this has {fmtN n} cells"
    return (.mk (mkApp2 (mkConst ``Ctor.slotsEmpty) e.toTy n) [] (.slots e n) [], .slots e n)
  if let some r ← elabCtorConst ctx stx f args exp? then return r
  match ← resolveEntry f with
  | some (.fn info) =>
    elabCallFn ctx stx f args exp? info
  | some (.ext info) =>
    elabCallExt ctx stx f args exp? info
  | _ =>
    let failed ← failedDefs.get
    let ns ← getCurrNamespace
    if failed.contains (ns ++ fname) || failed.contains fname then
      throwErrorAt f "`{fname}` was not defined because of the error above (at its `mp def`)"
    throwErrorAt f "unknown function `{fname}` (not an earlier `mp def` or `mp extern`)"

/-- The arguments of a generic callee at a call. The callee's variables become metavariables,
those given by name as `(x := e)` are elaborated, and the result's type is unified with the
expected type. Each visible argument whose parameter type still has a variable is then
elaborated in a throw-away state and its type unified with the parameter's. After that the
`Data` and other instances are synthesised, each hypothesis such as `hn : n < 2 ^ 64` is found in
the context or proved by `decide`, and a variable still open is the one free variable of its type
in the context, such as a section's `A : Alloc UInt64`. The callee is instantiated at the
result. -/
partial def inferGen (ctx : Ctx) (stx : Syntax) (info : FnInfo) (args : Array Syntax)
    (exp? : Option STy) (named : Array Syntax := #[]) : M FnInfo := do
  let some ci := (← getEnv).find? (info.declName ++ `exp)
    | throwErrorAt stx "internal error: no `{info.declName}.exp`"
  let (ms, _, _) ← forallMetaBoundedTelescope ci.type info.nGen
  -- The variables given by name, elaborated against their binder types.
  let names ← forallBoundedTelescope ci.type info.nGen fun xs _ =>
    xs.mapM fun x => return (← x.fvarId!.getDecl).userName
  for na in named do
    let some k := names.findIdx? (· == na[1].getId)
      | throwErrorAt na[1] "`{info.declName}` has no variable `{na[1].getId}`"
    let ty ← instantiateMVars (← inferType ms[k]!)
    let v ← Term.elabTermEnsuringType na[3] ty
    Term.synthesizeSyntheticMVarsNoPostponing
    unless ← isDefEq ms[k]! (← instantiateMVars v) do
      throwErrorAt na[3] "type mismatch for the variable `{na[1].getId}` of `{info.declName}`"
  let gi := info.instantiate ms
  let s ← (saveState : TermElabM _)
  let n ← get
  -- First the expected type, from a struct literal's field or an ascription, then each argument
  -- whose parameter type still has a variable.
  if let some e := exp? then discard <| isDefEq gi.ret.toTy e.toTy
  let mut ai := 0
  for k in [0:gi.params.size] do
    if isHiddenParam gi.params k then continue
    let (_, pt, m) := gi.params[k]!
    let a := unparen args[ai]!
    ai := ai + 1
    unless (← instantiateMVars pt.toTy).hasMVar do continue
    let aty? ← try
        match m with
        | .own => some <$> (do let (_, _, t) ← elabAtom ctx a none; pure t)
        | m => some <$> (do let (_, _, t) ← elabRefArg ctx a[1] (m == .mut) (pt matches .slice ..); pure t)
      catch _ => pure none
    if let some aty := aty? then
      discard <| isDefEq pt.toTy aty.toTy
  let assigned ← ms.mapM fun mv => instantiateMVars mv
  (s.restore : TermElabM Unit)
  set n
  -- What unification found, then instances, then hypotheses, in binder order.
  for k in [0:ms.size] do
    if !assigned[k]!.hasMVar then ms[k]!.mvarId!.assign assigned[k]!
  let cannot (k : Nat) (ty : Expr) : M Unit := do
    let x := names[k]!
    throwErrorAt stx "cannot infer the variable `{x}` of the generic `{info.declName}` from the \
      arguments' types, the expected type or the context; give it by name, as the argument \
      `({x} := …)`, of type{indentExpr ty}"
  for k in [0:ms.size] do
    let mv := ms[k]!
    if ← mv.mvarId!.isAssigned then continue
    let ty ← instantiateMVars (← inferType mv)
    if ty.hasMVar then cannot k ty
    if (← isClass? ty).isSome then
      let some inst ← synthInstance? ty
        | throwErrorAt stx "cannot instantiate `{info.declName}`: no instance{indentExpr ty}"
      mv.mvarId!.assign inst; continue
    if ← isProp ty then
      let hyp? ← (← getLCtx).foldlM (init := none) fun acc d => do
        if acc.isSome || d.isImplementationDetail then return acc
        if ← isDefEq d.type ty then return some d.toExpr else return none
      if let some h := hyp? then mv.mvarId!.assign h; continue
      if !ty.hasFVar then
        let r ← withAtLeastTransparency .default <| whnf (← mkDecide ty)
        if r.isConstOf ``Bool.true then
          mv.mvarId!.assign (mkApp3 (mkConst ``of_decide_eq_true) ty
            (← synthInstance (mkApp (mkConst ``Decidable) ty))
            (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)))
          continue
      throwErrorAt stx "cannot instantiate `{info.declName}`: its hypothesis{indentExpr ty}\
        \nis neither in the context nor decided"
    -- A variable of the caller's section is the one free variable of this type in the context.
    let cands ← (← getLCtx).foldlM (init := #[]) fun acc d => do
      if d.isImplementationDetail || d.isLet then return acc
      if ← isDefEq d.type ty then return acc.push d.toExpr else return acc
    if cands.size == 1 then mv.mvarId!.assign cands[0]!; continue
    cannot k ty
  let out ← ms.mapM instantiateMVars
  let r := info.instantiate out
  let ps ← r.params.mapM fun (x, t, m) => return (x, ← t.refresh, m)
  return { r with params := ps, ret := ← r.ret.refresh }

/-- `c a b` for a `Ctor` constant `c`. A constructor whose result is a sealed struct may only be
applied where the struct is not sealed, or when the constant itself is `private`, declared next
to the struct. -/
partial def elabCtorConst (ctx : Ctx) (stx : Syntax) (f : Syntax) (args : Array Syntax)
    (exp? : Option STy) : M (Option (AExp × STy)) := do
  let some (cn, ins, out, k) ← resolveCtorConst f.getId | return none
  -- For a function of Lean parameters, its first `k` arguments are Lean terms.
  let (ctorE, ins, out, args) ← if k == 0 then pure (Lean.mkConst cn, ins, out, args) else do
    unless args.size ≥ k do
      throwErrorAt stx "`{f.getId}` takes {k} parameter(s) before its arguments"
    let c ← Term.elabTerm (← `($(⟨f⟩) $(args.extract 0 k |>.map (⟨·⟩))*)) none
    Term.synthesizeSyntheticMVarsNoPostponing
    let c ← instantiateMVars c
    let ty ← whnfR (← inferType c)
    let some ps ← tyListElems ty.appFn!.appArg! | throwErrorAt stx "internal error: `{cn}`"
    let ins ← ps.mapM fun p => do
      let some t ← (tyExprToSTy p : MetaM _) | throwErrorAt stx "internal error: `{cn}`"
      pure t
    let some out ← (tyExprToSTy ty.appArg! : MetaM _) | throwErrorAt stx "internal error: `{cn}`"
    pure (c, ins, out, args.extract k args.size)
  if let .adt S _ _ _ := out then
    -- `Cap.mint c` is accepted only in the `init` wrapper of `mp program`, for a class it grants.
    let granted ← if cn == ``Millipede.Lib.Cap.mint then do
        pure ((← capClassOf? out).any (← grantRef.get).contains)
      else pure false
    unless isPrivateName cn || granted do requireUnsealed stx S "be built"
  unless args.size == ins.length do
    throwErrorAt stx "`{f.getId}` takes {ins.length} argument(s), got {args.size}"
  expect stx exp? out
  let (bs, as) ← elabAtoms ctx args.toList (ins.map some)
  return some (wrap bs (.mk ctorE ins out (as.map (·.1))), out)

/-- `match s with …` on a `Result`, with the arms `ok a` and `err e` in either order, or on a
derived enum, with one arm per constructor. -/
partial def elabMatch (ctx : Ctx) (stx s : Syntax) (alts : Array (TSyntax ``Parser.Term.matchAlt))
    (exp? : Option STy) (arm : Ctx → Syntax → Option STy → M (AExp × STy)) : M (AExp × STy) := do
  let (bs, sa, st) ← elabAtom ctx s none
  if let .adt E _ _ _ := st then
    return ← elabEnumMatch ctx stx bs sa E st alts exp? arm
  if st == .u64 || st.isU8 then
    return ← elabLitMatch ctx stx s bs sa st alts exp? arm
  let .result ε α := st
    | throwErrorAt s "`match` needs a Result, an enum, a word or a byte, but this has type {st}"
  unless alts.size == 2 do
    throwErrorAt stx "`match` on a Result needs exactly two arms, `ok a` and `err e`"
  let mut okArm : Option (Name × Syntax × Syntax) := none
  let mut errArm : Option (Name × Syntax × Syntax) := none
  for alt in alts do
    let pats := alt.raw[1].getSepArgs
    unless pats.size == 1 && pats[0]!.getSepArgs.size == 1 do
      throwErrorAt alt "expected a single pattern `ok a` or `err e`"
    let pat := pats[0]!.getSepArgs[0]!
    let (ctor, v) ← match pat with
      | `($c:ident $v:ident) => pure (c.getId, v)
      | `($c:ident _) => pure (c.getId, mkIdentFrom pat (← fresh))
      | _ => throwErrorAt pat "expected a pattern `ok a` or `err e`"
    if ctor == `ok && okArm.isNone then okArm := some (v.getId, v, alt.raw[3])
    else if ctor == `err && errArm.isNone then errArm := some (v.getId, v, alt.raw[3])
    else throwErrorAt pat "expected a pattern `ok a` or `err e` (each once)"
  let some (a, aRef, aRhs) := okArm | throwErrorAt stx "missing arm `ok a`"
  let some (e, eRef, eRhs) := errArm | throwErrorAt stx "missing arm `err e`"
  checkShadow ctx a aRef
  checkShadow ctx e eRef
  let a' ← bindName ctx a
  let e' ← bindName ctx e
  -- Elaborate the arms in source order, so that the first fixes the result type.
  let okFirst := alts[0]!.raw[3] == aRhs
  let (ea, eo, t) ← if okFirst then do
      let (eo, t) ← arm (mkLocal a a' α :: ctx) aRhs exp?
      let (ea, _) ← arm (mkLocal e e' ε :: ctx) eRhs (some t)
      pure (ea, eo, t)
    else do
      let (ea, t) ← arm (mkLocal e e' ε :: ctx) eRhs exp?
      let (eo, _) ← arm (mkLocal a a' α :: ctx) aRhs (some t)
      pure (ea, eo, t)
  return (wrap bs (.match_ stx ε α sa e' ea a' eo), t)

/-- `match s with | 200 => … | 400 | 401 => … | _ => …` on a word or a byte, whose patterns are
numerals or characters and whose last arm is `_`. It is the chain
`if s == 200 then … else if s == 400 || s == 401 then … else …`, written over the scrutinee's
variable, or over a temporary when the scrutinee is not a variable, so it is the term of that
`if` chain written by hand. -/
partial def elabLitMatch (ctx : Ctx) (stx s : Syntax) (bs : Binds) (sa : SAtom) (st : STy)
    (alts : Array (TSyntax ``Parser.Term.matchAlt)) (exp? : Option STy)
    (arm : Ctx → Syntax → Option STy → M (AExp × STy)) : M (AExp × STy) := do
  let (b, ctx', x) ← atomIdent ctx s sa st
  let bs := bs ++ b
  let some last := alts.back? | throwErrorAt stx "`match` needs at least one arm"
  let isHole (p : Syntax) := p.getKind == ``Lean.Parser.Term.hole
  let patsOf (alt : Syntax) : List Syntax :=
    alt[1].getSepArgs.toList.map fun g => (g.getSepArgs.getD 0 .missing)
  unless (patsOf last).any isHole do
    throwErrorAt stx "a `match` on a word or a byte needs a last arm `_ => …`"
  let mut conds : Array (Binds × SAtom × Syntax) := #[]
  for h : k in [0:alts.size] do
    let alt := alts[k].raw
    let pats := patsOf alt
    if k + 1 == alts.size then
      unless pats.length == 1 do throwErrorAt alt "the last arm of the `match` is `_` alone"
      break
    for p in pats do
      if isHole p then throwErrorAt p "`_` is the last arm of a `match`"
      unless isNumLit p do
        throwErrorAt p "a pattern of a `match` on a word or a byte is a numeral, a character or `_`"
    let ne ← doMutant "match-lit-ne"
    let x : Term := ⟨x⟩
    let eqs ← pats.mapM fun p => if ne then `($x != $(⟨p⟩)) else `($x == $(⟨p⟩))
    let c ← match eqs with
      | [] => throwErrorAt alt "expected a pattern"
      | e :: es => es.foldlM (fun acc e => `($acc || $e)) e
    let (cb, ca, _) ← elabAtom ctx' c (some .bool)
    conds := conds.push (cb, ca, alt[3])
  -- The arms in source order, so that the first fixes the type.
  let mut resTy := exp?
  let mut bodies : Array AExp := #[]
  for (_, _, rhs) in conds do
    let (e, t) ← arm ctx' rhs resTy
    resTy := some t
    bodies := bodies.push e
  let (dflt, t) ← arm ctx' last.raw[3] resTy
  let e := (conds.zip bodies).foldr (init := dflt) fun ((cb, ca, _), body) rest =>
    wrap cb (.ite stx ca body rest)
  return (wrap bs e, t)

/-- `match s with | E.c₀ x => … | .c₁ => …`, with one arm per constructor in any order,
elaborated to the chain of `Exp.case`s over `E.split₀ …`. -/
partial def elabEnumMatch (ctx : Ctx) (stx : Syntax) (bs : Binds) (sa : SAtom) (E : Name)
    (eTy : STy) (alts : Array (TSyntax ``Parser.Term.matchAlt)) (exp? : Option STy)
    (arm : Ctx → Syntax → Option STy → M (AExp × STy)) : M (AExp × STy) := do
  let some { kind := .enum vs splits, .. } := lookupAdt (← getEnv) E
    | throwErrorAt stx "`{E}` is not an enum"
  -- A parameterised enum's payloads and splits are taken at the scrutinee type's arguments.
  let is := match eTy with | .adt _ _ _ is => is | _ => #[]
  let vs ← vs.mapM fun v => do
    return { v with payload := ← (v.payload.mapExpr (·.instantiateRev is)).refresh }
  let splits := splits.map fun sp => mkAppN (mkConst sp) is
  let mut arms : Array (Option (Name × Syntax × Syntax)) := Array.replicate vs.size none
  -- For each constructor, the index of its arm.
  let mut armOf : Array Nat := Array.replicate vs.size 0
  -- The arm `_ => …`, which stands for every constructor without an arm of its own.
  let mut dflt : Option (Nat × Syntax) := none
  for h : altIdx in [0:alts.size] do
    let alt := alts[altIdx]
    let pats := alt.raw[1].getSepArgs
    unless pats.size == 1 && pats[0]!.getSepArgs.size == 1 do
      throwErrorAt alt "expected a single constructor pattern"
    let pat := pats[0]!.getSepArgs[0]!
    if pat.getKind == ``Lean.Parser.Term.hole then
      unless altIdx + 1 == alts.size do throwErrorAt pat "`_` is the last arm of a `match`"
      dflt := some (altIdx, pat)
      continue
    let (cStx, v?) ← match pat with
      | `($c:ident $v:ident) => pure (c.raw, some v.raw)
      | `($c:ident _) => pure (c.raw, none)
      | `($c:ident) => pure (c.raw, none)
      | _ =>
        if pat.getKind == ``Lean.Parser.Term.dotIdent then pure (pat[1], none)
        else if pat.getKind == ``Lean.Parser.Term.app && pat[0].getKind == ``Lean.Parser.Term.dotIdent
            && pat[1].getNumArgs == 1 then
          pure (pat[0][1], if pat[1][0].isIdent then some pat[1][0] else none)
        else throwErrorAt pat "expected a constructor pattern `E.c x`, `.c x` or `.c`"
    let cName := cStx.getId
    let some j := vs.findIdx? fun v => v.ctor == cName || cName.isSuffixOf v.ctor
      | throwErrorAt cStx "`{cName}` is not a constructor of `{E}`"
    if arms[j]!.isSome then throwErrorAt pat "duplicate arm for `{vs[j]!.ctor}`"
    if v?.isSome && !vs[j]!.hasField then throwErrorAt pat "`{vs[j]!.ctor}` has no field"
    let x ← match v? with | some v => pure v.getId | none => fresh
    arms := arms.set! j (some (x, v?.getD pat, alt.raw[3]))
    -- The binder is renamed below if it shadows a variable in scope.
    armOf := armOf.set! j altIdx
  if let some (d, pat) := dflt then
    if arms.all (·.isSome) then
      throwErrorAt pat "the arm `_` is never taken: every constructor has an arm"
    -- The seeded bug `enum-default-first` gives the first constructor the arm `_` as well.
    let first ← doMutant "enum-default-first"
    for j in [0:vs.size] do
      if arms[j]!.isNone || (first && j == 0) then
        arms := arms.set! j (some (← fresh, pat, alts[d]!.raw[3]))
        armOf := armOf.set! j d
  for j in [0:vs.size] do
    if arms[j]!.isNone then throwErrorAt stx "missing arm for `{vs[j]!.ctor}`"
  -- Elaborate the arms in source order, so that the first fixes the type. The arm `_` is
  -- elaborated once for each constructor it stands for.
  let mut resTy := exp?
  let mut elabd : Array (Option AExp) := Array.replicate vs.size none
  for (_, j) in (List.range alts.size).flatMap fun i =>
      ((List.range vs.size).filter (armOf[·]! == i)).map (i, ·) do
    let some (x, xRef, rhs) := arms[j]! | continue
    checkShadow ctx x xRef
    let x' ← bindName ctx x
    arms := arms.set! j (some (x', xRef, rhs))
    let (e, t) ← arm (mkLocal x x' vs[j]!.payload :: ctx) rhs resTy
    resTy := some t
    elabd := elabd.set! j (some e)
  let some t := resTy | throwErrorAt stx "internal error: no arm"
  let k := vs.size
  -- With two variants there is one `case` over `E.split₀ : Split E P₀ P₁`. With three or more
  -- there are `case`s over `E.splitᵢ : Split E Pᵢ E`, whose rest is the value itself, and a last
  -- one over `E.split_{k-1} : Split E P_{k-1} Unit`. Its rest is unreachable, since every other
  -- constructor was taken before, and runs the last arm on the payload's `default`, which is why
  -- `deriving Data` requires an `Inhabited` payload there.
  let rec chain (i : Nat) (scrut : SAtom) (fuel : Nat) : M AExp := do
    let (x, xRef, _) := arms[i]!.get!
    if k == 2 then
      let (y, _, _) := arms[1]!.get!
      return .case stx scrut splits[0]! eTy vs[0]!.payload vs[1]!.payload x xRef
        elabd[0]!.get! y elabd[1]!.get!
    if i + 1 == k || fuel == 0 then
      let pt := vs[i]!.payload
      let some inst ← synthInstance? (mkApp (mkConst ``Inhabited [1]) pt.carrier)
        | throwErrorAt stx "the payload of `{vs[i]!.ctor}` needs an `Inhabited` instance"
      let dflt := mkApp2 (mkConst ``Inhabited.default [1]) pt.carrier inst
      let u ← fresh
      return .case stx scrut splits[i]! eTy pt .unit x xRef elabd[i]!.get! u
        (.let_ x xRef pt (.atom (.lit pt dflt)) elabd[i]!.get!)
    let y ← fresh
    return .case stx scrut splits[i]! eTy vs[i]!.payload eTy x xRef elabd[i]!.get! y
      (← chain (i + 1) (.var y .missing) (fuel - 1))
  return (wrap bs (← chain 0 sa k), t)

/- ### Statements

The body of an `mp def` is parsed by Lean's own `do` parser, and its elements are translated here
into the ANF of Core without Lean's `do` elaborator. `elabSeq` takes the rest of the enclosing
block as a continuation `k?`, elaborated in the context where the sequence started, so that the
binders of a branch are out of scope there. An `if` or `match` statement puts the continuation at
the end of each branch and a jump does not, so the statements a jump skips are not on its path.
When `k?` is `none` the sequence is in value position, and its last element is its value. -/

/-- A statement `if` or `match` followed by the rest `k` is copied into each branch that
continues when at most one does and the statement jumps, and is otherwise joined. -/
partial def seqJoinOrCopy (p : SeqPos)
    (stmt : DoJ → Ctx → Option (M (AExp × STy)) → Bool → M (AExp × STy))
    (k : M (AExp × STy)) : M (AExp × STy) :=
  let j := p.j
  let ctx := p.ctx
  let it := p.it
  let next := p.next
  let nextEnd := p.nextEnd
  if jumps it && contArms it ≤ 1 then do checkBudget it (← stmt j ctx next nextEnd)
  else joinStmt j ctx it (jumps it) (fun j' c join =>
    if join then stmt j' c (some (pure (.atom (if jumps it then boolAtom false else unitAtom),
      if jumps it then .bool else .unit))) false
    else stmt j' c next nextEnd) k

/-- A `let` statement: a view or cursor declaration, a `let mut` that starts a loop accumulator, or an ordinary binding. -/
partial def elabSeqLet (p : SeqPos) : M (AExp × STy) := do
  let j := p.j
  let ctx := p.ctx
  let it := p.it
  let rest := p.rest
  let k? := p.k?
  let exp? := p.exp?
  let iterEnd := p.iterEnd
  let d := it[3][0]
  if d.getKind == ``Lean.Parser.Term.letPatDecl then
    if let `(($x:ident, $y:ident)) := d[0] then
      unless it[1].isNone do throwErrorAt it "`let mut (x, y)` is not supported; references are \
        written through without `mut`"
      unless d[2].getNumArgs == 0 do throwErrorAt d[2] "a borrow takes no type ascription"
      return ← elabLet2 ctx x y d[4] (fun ctx' => elabSeq j ctx' rest k? exp? iterEnd)
  unless d.getKind == ``Lean.Parser.Term.letIdDecl && d[1].getNumArgs == 0 do
    throwErrorAt d "`let` in `mp def` binds one name: `let x := e` or `let x : T := e`"
  let ty? := if d[2].getNumArgs == 0 then none else some d[2][0][1]
  let x : TSyntax `ident ← if d[0][0].isIdent then pure ⟨d[0][0]⟩ else pure (mkIdentFrom d (← fresh))
  let isMut := !it[1].isNone
  if ty?.isNone && d[0][0].isIdent then
    if let some r ← elabViewDecl? ctx x d[4] isMut
        (fun ctx' => elabSeq j ctx' rest k? exp? iterEnd) then
      return r
  if isMut && ty?.isNone && d[0][0].isIdent then
    if let some r ← elabCursorDecl? ctx x d[4] (fun ctx' => elabSeq j ctx' rest k? exp? iterEnd) then
      return r
  -- For `let mut x := v` right before a loop that assigns `x` and whose counter is not `x`, `v`
  -- is the initial value of the loop's accumulator when `x` is a word.
  if isMut then
    if let some f := rest.head? then
      if f.getKind == ``Lean.Parser.Term.doFor && f[1].getSepArgs.size == 1 &&
          f[1].getSepArgs[0]![1].getId != x.getId &&
          (assignedRoots f[5]).contains x.getId then
        return ← elabFor j ctx f (some (x, ty?, d[4])) rest.tail! k? exp? iterEnd
  elabLet ctx x ty? d[4] (fun ctx' => elabSeq j ctx' rest k? exp? iterEnd)
    (if isMut then .ownMut else .own)

/-- An assignment `x := v`: a cursor narrowing, the last assignment of a loop accumulator, or a write to a place. -/
partial def elabSeqReassign (p : SeqPos) : M (AExp × STy) := do
  let j := p.j
  let ctx := p.ctx
  let it := p.it
  let rest := p.rest
  let k? := p.k?
  let exp? := p.exp?
  let iterEnd := p.iterEnd
  let last := p.last
  let d := it[0]
  let lhs := if d.getKind == ``Lean.Parser.Term.letIdDeclNoBinders then d[0][0] else d[0]
  unless d[2].getNumArgs == 0 do throwErrorAt d[2] "an assignment takes no type ascription"
  let v := d[4]
  if lhs.isIdent then
    if (cursorOf? ctx lhs.getId).isSome then
      let x := lhs.getId
      match unparen v with
      | `($y:ident[$r]) =>
        unless y.getId == x && isExclRange r do
          throwErrorAt v "a cursor only narrows: assign it a part of itself, `{x} := {x}[a...<b]`"
        return ← elabNarrow ctx it x (some r.raw[0]) (some r.raw[2])
          (fun ctx' => elabSeq j ctx' rest k? exp? iterEnd)
      | _ => throwErrorAt v "a cursor only narrows: assign it a part of itself, \
          `{x} := {x}[a...<b]`, or use `{x}.advance k` or `{x}.truncate k`"
    if let .str c b := lhs.getId then
      if (b == "lo" || b == "hi") && (cursorOf? ctx c).isSome then
        throwErrorAt lhs "the bounds of the cursor `{c}` change only by narrowing it"
  -- The last assignment of the loop's accumulator is the iteration's value.
  if last && iterEnd && lhs.isIdent then
    if let some l := j.loop? then
      if let some x := lookupLocal ctx lhs.getId then
        if l.user && x.name == l.acc then return ← elabE ctx v (some x.ty)
  let (bp, p, t) ← elabPlace ctx lhs
  requireMutable ctx p "assign"
  if t.linear then
    -- For a linear variable whose old value is consumed, by `v` or before, `v` is bound to the
    -- variable's own ANF name, so the rest of the block and every continuation see the new
    -- value. The variable's binder checks that the old value is used once, and outside a loop
    -- this checks the new one too, while in a loop the iteration hands it back.
    let .var x _ := p
      | throwErrorAt lhs "cannot assign a linear value of type {t} to a part of a place (the \
          old value would be dropped)"
    let (va, _) ← elabE ctx v (some t)
    let (ka, kt) ← elabSeq j ctx rest k? exp? iterEnd
    return (wrap bp (splice va x t ka), kt)
  let s0 ← Term.saveState
  let (bv, a, _) ← elabAtom ctx v (some t)
  -- When a value writes a place within a term that is not spliced, as in `n + f (&mut a)`, the
  -- assignment and the rest of the block go at the term's tail, which has no branch.
  if bv.any (fun (_, _, e) => !e.writes.isEmpty && !needsSplice e) then
    s0.restore
    let (va, _) ← elabE ctx v (some t)
    if !va.size.2 then
      let (ka, kt) ← elabSeq j ctx rest k? exp? iterEnd
      return (wrap bp (← mapTail va t fun a => pure (.assign it p t a ka)), kt)
    s0.restore
    let (bv, a, _) ← elabAtom ctx v (some t)
    let (ka, kt) ← elabSeq j ctx rest k? exp? iterEnd
    return (wrap (bp ++ bv) (.assign it p t a ka), kt)
  let (ka, kt) ← elabSeq j ctx rest k? exp? iterEnd
  return (wrap (bp ++ bv) (.assign it p t a ka), kt)

/-- An expression statement: a cursor `advance` or `truncate`, the value of the block, or a unit statement followed by the rest. -/
partial def elabSeqExpr (p : SeqPos) : M (AExp × STy) := do
  let j := p.j
  let ctx := p.ctx
  let it := p.it
  let rest := p.rest
  let k? := p.k?
  let exp? := p.exp?
  let iterEnd := p.iterEnd
  let last := p.last
  let valuePos := p.valuePos
  let unitEnd := p.unitEnd
  let e := it[0]
  if let `($f:ident $n) := e then
    if let .str x m := f.getId then
      if (m == "advance" || m == "truncate") && (cursorOf? ctx x).isSome then
        let (a?, b?) := if m == "advance" then (some n.raw, none) else (none, some n.raw)
        return ← elabNarrow ctx it x a? b? (fun ctx' => elabSeq j ctx' rest k? exp? iterEnd)
  if valuePos then return ← elabE ctx e exp?
  if unitEnd then return ← elabE ctx e (some .unit)
  if isUnitLit (unparen e) then return ← elabSeq j ctx rest k? exp? iterEnd
  let x ← fresh
  let (va, vt) ← elabE ctx e none
  unless vt == .unit do
    throwErrorAt e "the value of this statement (of type {vt}) would be discarded: bind it \
      with `let _ := …`, or make it the last element of the block"
  let (ka, kt) ← elabSeq j ctx rest k? exp? iterEnd
  return (splice va x .unit ka, kt)

/-- An `if` statement, whose branches get the rest of the block or a join of it. -/
partial def elabSeqIf (p : SeqPos) : M (AExp × STy) := do
  let j := p.j
  let ctx := p.ctx
  let it := p.it
  let exp? := p.exp?
  let valuePos := p.valuePos
  let next := p.next
  let nextEnd := p.nextEnd
  let joinOrCopy := seqJoinOrCopy p
  let (arms, els?) ← doIfParts it
  let stmt (j : DoJ) (ctx : Ctx) (next : Option (M (AExp × STy))) (nextEnd : Bool) :
      M (AExp × STy) :=
    let branch (seq : Syntax) (e? : Option STy) : M (AExp × STy) :=
      if valuePos then elabSeq j ctx (doSeqItems seq) none e?
      else elabSeq j ctx (doSeqItems seq) next exp? nextEnd
    let rec chain : List (Syntax × Syntax) → Option STy → M (AExp × STy)
      | [], e? => match els? with
        | some seq => branch seq e?
        | none => match next with
          | some k => k
          | none => do expect it e? .unit; return (.atom unitAtom, .unit)
      | (c, seq) :: more, e? => do
        let (cb, ca, _) ← elabAtom ctx c (some .bool)
        let (ta, tt) ← branch seq e?
        let (ea, _) ← chain more (some tt)
        return (wrap cb (.ite it ca ta ea), tt)
    chain arms exp?
  match next with
  | some k => if valuePos then stmt j ctx next nextEnd else joinOrCopy stmt k
  | none => stmt j ctx next nextEnd

/-- A `match` statement, whose alternatives get the rest of the block or a join of it. -/
partial def elabSeqMatch (p : SeqPos) : M (AExp × STy) := do
  let j := p.j
  let ctx := p.ctx
  let it := p.it
  let exp? := p.exp?
  let valuePos := p.valuePos
  let next := p.next
  let nextEnd := p.nextEnd
  let joinOrCopy := seqJoinOrCopy p
  unless it[1].isNone && it[2].isNone && it[3].isNone && it[4].getSepArgs.size == 1 do
    throwErrorAt it "`match` in `mp def` has one scrutinee and no options: `match e with …`"
  let d := it[4].getSepArgs[0]!
  unless d[0].isNone do throwErrorAt d "`match h : e` is not supported in `mp def`"
  let alts : Array (TSyntax ``Parser.Term.matchAlt) := it[6][0].getArgs.map (⟨·⟩)
  let stmt (j : DoJ) (ctx : Ctx) (next : Option (M (AExp × STy))) (nextEnd : Bool) :
      M (AExp × STy) :=
    elabMatch ctx it d[1] alts exp? fun ctx' rhs e? =>
      if valuePos then elabSeq j ctx' (doSeqItems rhs) none e?
      else elabSeq j ctx' (doSeqItems rhs) next exp? nextEnd
  match next with
  | some k => if valuePos then stmt j ctx next nextEnd else joinOrCopy stmt k
  | none => stmt j ctx next nextEnd

/-- A `break` or `continue`, which sets the loop flag and ends the iteration. -/
partial def elabSeqJump (p : SeqPos) : M (AExp × STy) := do
  let j := p.j
  let ctx := p.ctx
  let it := p.it
  let k? := p.k?
  let noRest := seqNoRest p
  noRest
  let some l := j.loop? | throwErrorAt it "`{it[0].getAtomVal}` outside a `for` loop"
  if it.getKind == ``Lean.Parser.Term.doContinue then
    if ← doMutant "continue-falls-through" then if let some k := k? then return ← k
    return jumpEnd j
  if ← doMutant "break-ignored" then return jumpEnd j
  let some b := l.brk? | throwErrorAt it "internal error: no `break` flag"
  let (e, t) := jumpEnd j
  -- The seeded bug, in which an inner loop's `break` also leaves the loop around it.
  let e ← match j.outer?.bind (·.brk?) with
    | some ob => if ← doMutant "inner-break-outer" then
        pure (.assign it (.var (ctxVar ctx ob) it) .bool (boolAtom true) e) else pure e
    | none => pure e
  return (.assign it (.var (ctxVar ctx b) it) .bool (boolAtom true) e, t)

/-- A `return`, which leaves the loop or the function with the value. -/
partial def elabSeqReturn (p : SeqPos) : M (AExp × STy) := do
  let j := p.j
  let ctx := p.ctx
  let it := p.it
  let noRest := seqNoRest p
  noRest
  let some rt := j.ret? | throwErrorAt it "`return` is only supported in the body of an \
    `mp def`, not in a nested `do` term"
  let v : Syntax ← if it[1].isNone then pure (← `(())).raw else pure it[1][0]
  match j.retVars?, j.loop?, j.join? with
  | some (f, r), some _, _ =>
    let (bv, a, _) ← elabAtom ctx v (some rt)
    let (e, t) := jumpEnd j
    let setF := AExp.assign it (.var (ctxVar ctx f) it) .bool (boolAtom true) e
    if ← doMutant "return-lost" then return (setF, t)
    return (wrap bv (.assign it (.var (ctxVar ctx r) it) rt a setF), t)
  | _, _, some (some rv) =>
    let (bv, a, _) ← elabAtom ctx v (some rt)
    return (wrap bv (.assign it (.var (ctxVar ctx rv) it) rt a (.atom (boolAtom true))), .bool)
  | _, _, _ => elabE ctx v (some rt)

/-- Elaborate the statement sequence `items` of `doElem`s. When `iterEnd` is set, `k?` is the end
of an iteration of a loop, which is `()`, so a last unit statement is its value.

The node kinds of Lean's `do` grammar that `mp def` accepts are matched here and in `elabFor`,
`doSeqItems` and `doIfParts`, so a toolchain upgrade that changes them must be followed here.
They are `doLet` with `letIdDecl`, `doReassign` with `letIdDeclNoBinders` or `letPatDecl`,
`doExpr`, `doIf` with `doIfProp` and `elseIf`, `doMatch`, `doFor` with `doForDecl` and the ranges
`Std.«term_..._»`, `Std.«term_...<_»` and `Std.«term_...=_»`, `doBreak`, `doContinue`,
`doReturn` and `doNested`. Every other kind is refused with a message. -/
partial def elabSeq (j : DoJ) (ctx : Ctx) (items : List Syntax) (k? : Option (M (AExp × STy)))
    (exp? : Option STy) (iterEnd : Bool := false) : M (AExp × STy) := do
  match items with
  | [] => match k? with
    | some k => k
    | none => expect (← getRef) exp? .unit; return (.atom unitAtom, .unit)
  | it :: rest =>
  withRef it do
  let last := rest.isEmpty
  let valuePos := last && k?.isNone
  -- The rest of the block after `it`, elaborated in `ctx`.
  let next : Option (M (AExp × STy)) :=
    if last then k? else some (elabSeq j ctx rest k? exp? iterEnd)
  let nextEnd := last && iterEnd
  let unitEnd := last && iterEnd && (j.loop?.all (·.accTy == .unit))
  let p : SeqPos := { j, ctx, it, rest, k?, exp?, iterEnd, last, valuePos, next, nextEnd, unitEnd }
  match it.getKind with
  | ``Lean.Parser.Term.doLet =>
    elabSeqLet p
  | ``Lean.Parser.Term.doReassign =>
    elabSeqReassign p
  | ``Lean.Parser.Term.doExpr =>
    elabSeqExpr p
  | ``Lean.Parser.Term.doIf =>
    elabSeqIf p
  | ``Lean.Parser.Term.doMatch =>
    elabSeqMatch p
  | ``Lean.Parser.Term.doFor => elabFor j ctx it none rest k? exp? iterEnd
  | ``Lean.Parser.Term.doNested =>
    if valuePos then elabSeq j ctx (doSeqItems it[1]) none exp?
    else elabSeq j ctx (doSeqItems it[1]) next exp? nextEnd
  | ``Lean.Parser.Term.doBreak | ``Lean.Parser.Term.doContinue =>
    elabSeqJump p
  | ``Lean.Parser.Term.doReturn =>
    elabSeqReturn p
  | ``Lean.Parser.Term.doWhile | ``Lean.Parser.Term.doRepeat | ``Lean.Parser.Term.doRepeatUntil =>
    throwErrorAt it "unbounded loops (`while`, `repeat`) are not supported in `mp def`: write a \
      bounded loop `for i in lo...<hi do` and leave it with `if c then break`"
  | ``Lean.Parser.Term.doTry =>
    throwErrorAt it "`try`/`catch`/`finally` is not supported in `mp def`: errors are `Result` \
      values (`match r with | ok a => … | err e => …`)"
  | ``Lean.Parser.Term.doLetArrow | ``Lean.Parser.Term.doReassignArrow =>
    throwErrorAt it "`←` is not supported in `mp def`: a call is written directly, `let x := f a`"
  | ``Lean.Parser.Term.doUnless =>
    throwErrorAt it "`unless` is not supported in `mp def`: write `if !c then …`"
  | k => throwErrorAt it "`{k.componentsRev.head!}` is not supported in `mp def`"


/-- Read the counter and range of the `for` statement `stx`. -/
partial def forHead (stx : Syntax) : M ForHead := do
  let decls := stx[1].getSepArgs
  unless decls.size == 1 do
    throwErrorAt stx[1] "a `for` loop in `mp def` has one counter: `for i in lo...<hi do`"
  unless stx[2].isNone && stx[3].isNone do
    throwErrorAt stx "`invariant` / `decreasing` clauses are not supported in `mp def` (a loop \
      invariant belongs to the proof: `vcgen … invariants`)"
  let d := decls[0]!
  unless d[0].isNone do throwErrorAt d "`for h : …` is not supported in `mp def`"
  let iStx := d[1]
  let iSrc ← if iStx.isIdent then pure iStx.getId
    else if iStx.getKind == ``Lean.Parser.Term.hole then fresh
    else throwErrorAt iStx "the counter of a `for` loop is a name"
  let range := d[3]
  let incl ← match range.getKind with
    | `Std.«term_..._» => throwErrorAt range "the loop range `lo...hi` is written `lo...<hi`"
    -- The seeded bug `rco-incl` includes the upper bound of `lo...<hi`.
    | `Std.«term_...<_» => doMutant "rco-incl"
    | `Std.«term_...=_» => pure true
    | _ => throwErrorAt range "a `for` loop in `mp def` runs over a range of words `lo...<hi` \
        (upper bound excluded) or `lo...=hi` (included)"
  let incl := incl && !(← doMutant "incl-off-by-one")
  return { iStx, iSrc, range, incl }

/-- Elaborate the bounds of a loop over `loStx` and `hiStx` in the context `ctx`, and bind what is
evaluated before the loop. `overW` says whether the counter is a size, `wordLo` whether the lower
bound is a word. -/
partial def forBounds (ctx : Ctx) (loStx hiStx : Syntax) (overW0 wordLo incl : Bool) :
    M ForBounds := do
  let mut overW := overW0
  let mut pre : Binds := #[]
  let mut ctx := ctx
  -- The lower bound, which is a static `L` or an atom evaluated before the loop.
  let (lo?, loA) ← do
    match ← sizeBound ctx ⟨loStx⟩ with
    | some (l, false, _) =>
      match STy.natOf? l with
      | some l => overW := !wordLo; pure (some l, SAtom.lit .u64 (toExpr (UInt64.ofNat l)))
      | none => throwErrorAt loStx "the lower bound of a loop is a word or a numeral, not a \
          size variable"
    | _ =>
      let (la, lt) ← elabE ctx loStx (if overW then some .usize else if wordLo then some .u64 else none)
      let t ← fresh
      -- A lower bound of type `usize` makes the loop one over sizes.
      if lt == .usize then overW := true else expect loStx (some .u64) lt
      let ct : STy := if overW then .usize else .u64
      pre := pre.push (t, ct, la)
      ctx := { name := t, ty := ct } :: ctx
      pure (none, SAtom.var t .missing)
  -- A symbolic size `c` over size variables, as a word evaluated before the loop.
  let wordOf (c : Expr) : M (Name × AExp) := do
    return (← fresh, .atom (.lit .u64 (mkApp (mkConst ``UInt64.ofNat) c)))
  -- The upper bound, which is a static cap `hc` and, at run time, the expression `hiE`.
  let (hc, hdyn, hiE) ← do
    if let some r ← sizeBound ctx ⟨hiStx⟩ then pure r else
    match hiStx with
    | `(min $a $b) =>
      let (cap, other) ← match ← sizeBound ctx a, ← sizeBound ctx b with
        | some r, _ => pure (r, b)
        | none, some r => pure (r, a)
        | none, none => throwErrorAt hiStx "`min a b` as a loop bound needs a size expression \
            as one of its operands (the static cap)"
      let (c, _, capE) := cap
      let capE ← if (STy.natOf? c).isSome then pure capE else do
        let (t, e) ← wordOf c
        pre := pre.push (t, .u64, e)
        ctx := { name := t, ty := .u64 } :: ctx
        pure (mkIdentFrom capE t)
      -- The other operand is evaluated once, before the loop.
      let (oa, _) ← elabE ctx other (some .u64)
      let t ← fresh
      pre := pre.push (t, .u64, oa)
      ctx := { name := t, ty := .u64 } :: ctx
      let tI := mkIdentFrom other t
      pure (c, true, ← `(if $tI ≤ $capE then $tI else $capE))
    | _ => throwErrorAt hiStx "the upper bound of a loop must be a size expression (a numeric \
        literal, a `Nat` constant or variable, the length `s.len` of a slice, or `+ - * / %` of \
        those, `/` and `%` by a positive literal), or `min e N` with a size expression `N`: a \
        loop needs a static bound on its number of iterations"
  -- The cap, a `Nat`, which is a numeral or, in a generic definition, a term over size variables
  -- that `compile` checks at each instance.
  let cap : Expr ← match STy.natOf? hc with
    | some h =>
      let cap := h + if incl then 1 else 0
      unless cap < 2 ^ 64 do
        throwErrorAt hiStx "an inclusive upper bound must be below 2^64 - 1 (the counter would \
          wrap around); this one may be {h}"
      -- Core counts every loop with a size, which stays below `2^32`, the largest size on every
      -- target.
      if cap - lo?.getD 0 > 2 ^ 32 then
        throwErrorAt hiStx "this loop may run {cap - lo?.getD 0} times, more than 2^32, the \
          largest size on every target: nest two loops"
      pure (toExpr cap)
    | none => if incl then mkAppM ``HAdd.hAdd #[hc, toExpr (1 : Nat)] else pure hc
  let n : Expr ← match lo?, STy.natOf? cap with
    | some l, some c => pure (toExpr (c - l))
    | some 0, none | none, _ => pure cap
    | some l, none => mkAppM ``HSub.hSub #[cap, toExpr l]
  -- A symbolic bound tested at run time, when `lo` is a run-time value, as a word.
  let hiE ← if !hdyn && lo?.isNone && (STy.natOf? hc).isNone then do
      let (t, e) ← wordOf hc
      pre := pre.push (t, .u64, e)
      ctx := { name := t, ty := .u64 } :: ctx
      pure (⟨(mkIdentFrom hiStx t).raw⟩ : Term)
    else pure hiE
  return { pre, ctx, lo?, loA, hc, hdyn, hiE, overW, cap, n }

/-- The accumulator that the loop takes from the variables its body assigns, or none: the word
variable declared last in the enclosing loop's body that the body ends by assigning on every path. -/
partial def forUserAcc (j : DoJ) (ctx : Ctx) (stx : Syntax) (body : List Syntax) (iSrc : Name)
    (absorbed : Bool) : M (Option Local) := do
  let outerAt := (j.loop?.bind fun o => ctx.findIdx? (·.name == o.acc)).getD ctx.length
  let userAcc? : Option Local := if absorbed then none else
    let pos (l : Local) : Nat := (ctx.findIdx? (·.name == l.name)).getD ctx.length
    let cands := ((assignedRoots stx[5]).filterMap (lookupLocal ctx)).filter fun l =>
      l.kind == .ownMut && !isTemp l.srcName && l.ty.slotSized && !l.ty.linear &&
        l.srcName != iSrc && pos l < outerAt && endsAssigning l.srcName body
    cands.foldl (fun b l => match b with
      | some b => if pos l < pos b then some l else some b
      | none => some l) none
  return userAcc?

/-- The rest of the block after a `for` loop, with the loop's result `res`, and the value of that
block. -/
partial def forRest (j : DoJ) (ctx : Ctx) (stx : Syntax) (rest : List Syntax)
    (k? : Option (M (AExp × STy))) (exp? : Option STy) (iterEnd : Bool) (lp : ForLoop) :
    M (Name × AExp × STy) := do
  let { acc, accSrc, accTy, user, retVars?, hasReturn, .. } := lp
  let res ← if lp.absorbed then pure acc else fresh
  let ctxR := if lp.absorbed then mkLocal accSrc acc accTy .ownMut :: ctx else ctx
  let unitOuter := j.loop?.all (·.accTy == .unit)
  let (ka, kt) ← if !user && rest.isEmpty && (k?.isNone || (iterEnd && unitOuter)) then
      -- A loop that ends a unit block is the block's value.
      pure (.atom (if accTy == .unit then .var res .missing else unitAtom), STy.unit)
    else elabSeq j ctxR rest k? exp? iterEnd
  let ka := if lp.userAcc && !(← doMutant "acc-lost") then
      AExp.assign stx (.var acc .missing) accTy (.var res .missing) ka
    else ka
  if !user && rest.isEmpty && k?.isNone then expect stx exp? .unit
  -- After a loop that may have returned comes the result, or the end of the enclosing iteration.
  let ka ← if hasReturn && !(← doMutant "return-falls-through") then
      let some (f, r) := retVars? | throwErrorAt stx "internal error: return flag"
      -- A loop inside the outermost loop with `return` ends that loop's iteration.
      let out := match j.loop?, j.join? with
        | some _, _ => (jumpEnd j).1
        | none, some (some rv) =>
          .assign stx (.var (ctxVar ctx rv) .missing) (j.ret?.getD .unit) (.var r .missing)
            (.atom (boolAtom true))
        | none, _ => .atom (.var r .missing)
      pure (AExp.ite stx (.var f .missing) out ka)
    else pure ka
  return (res, ka, kt)


/-- The lower bound of a `for` range and whether the counter is a size (`overW`) or a word
(`wordLo`): it is a size unless the bound is ascribed a word type, as in `(0 : UInt64)`. -/
partial def forLowerBound (lo : Syntax) : M (Syntax × Bool × Bool) :=
  match lo with
  | `(($l:term : $ty)) => do
    match ← elabTy ty with
    | .usize => pure (l.raw, true, false)
    | .u64 => pure (l.raw, false, true)
    | _ => pure (lo, false, false)
  | l => pure (l, false, false)

/-- The run-time bound of a loop's condition, if there is one: Core's counter `kc0` against
`hi - lo` when the counter is a size over a run-time lower bound, and otherwise the user's counter
against `hi`. -/
partial def forCondBound (stx loStx : Syntax) (bnd : ForBounds) (iW : Term)
    (kSize : Bool) (kc0 : Name) (incl : Bool) : M (Option Syntax) := do
  let loA := bnd.loA
  let hiE := bnd.hiE
  let hdyn := bnd.hdyn
  let lo? := bnd.lo?
  if kSize then do
      let .var t _ := loA | throwErrorAt loStx "internal error: lower bound"
      let loW ← `(($(mkIdentFrom loStx t)).$(mkIdent `toUInt64):ident)
      let kW ← `(($(mkIdentFrom stx kc0)).$(mkIdent `toUInt64):ident)
      some <$> (if incl then `($loW ≤ $hiE && $kW ≤ $hiE -% $loW)
        else `($loW < $hiE && $kW < $hiE -% $loW))
    else if hdyn || lo?.isNone then
      some <$> (if incl then `($iW ≤ $hiE) else `($iW < $hiE))
    else pure none

/-- Splits an `if c then break` off the front of a loop body, which gives the loop the condition
`¬c`, and returns the condition with the rest of the body. -/
partial def forUserCond (items : List Syntax) : M (Option Syntax × List Syntax) := do
  let mut body := items
  let mut userCond : Option Syntax := none
  if let some f := body.head? then
    if f.getKind == ``Lean.Parser.Term.doIf then
      let (arms, els?) ← doIfParts f
      if let [(c, seq)] := arms then
        if els?.isNone && (doSeqItems seq).map (·.getKind) == [``Lean.Parser.Term.doBreak] then
          userCond := some (← withRef c (negCond c))
          body := body.tail!
  return (userCond, body)

/-- The flags of a loop body that has a `return`, and whether it has a `break`. A `return` in the
body that is not inside an enclosing loop's own flags declares the flag and the value that the
loops stop on. -/
partial def forReturnFlags (j : DoJ) (ctx0 : Ctx) (stx : Syntax) (body : List Syntax) :
    M ForFlags := do
  let hasBreak := body.any (hasJump ``Lean.Parser.Term.doBreak false)
  let hasReturn := body.any (hasJump ``Lean.Parser.Term.doReturn true)
  let mut flagLets : Binds := #[]
  let mut ctx := ctx0
  let mut retVars? := j.retVars?
  let ownRet := hasReturn && j.retVars?.isNone
  if ownRet then
    let some rt := j.ret? | throwErrorAt stx "`return` is only supported in the body of an \
      `mp def`, not in a nested `do` term"
    let f ← fresh; let r ← fresh
    flagRolesRef.modify fun m => (m.insert f "returned").insert r "returned value"
    flagLets := flagLets.push (f, .bool, .atom (.lit .bool (toExpr false)))
    flagLets := flagLets.push (r, rt, .atom (← defaultAtom stx rt))
    ctx := { name := r, ty := rt, kind := .ownMut } :: { name := f, ty := .bool, kind := .ownMut } :: ctx
    retVars? := some (f, r)
  return { hasBreak, hasReturn, flagLets, retVars?, ctx }

/-- The `let mut x := v` right before a loop: absorbed as the loop's accumulator when `x` is a
word that the body ends by assigning, and declared before the loop otherwise. -/
partial def forAbsorb (ctx0 : Ctx) (pre0 : Binds)
    (fuse? : Option (TSyntax `ident × Option Syntax × Syntax)) (body : List Syntax) : M ForAbsorb := do
  -- A `let mut x := v` right before the loop is absorbed when `x` is a word, and declared here
  -- otherwise.
  let mut pre := pre0
  let mut ctx := ctx0
  let mut absorbed : Option (Name × Name × STy × SAtom) := none
  if let some (x, ty?, v) := fuse? then
    checkShadow ctx x.getId x
    let (bs, ia, s) ← elabAtom ctx v (← ty?.mapM elabTy)
    let x' ← bindName ctx x.getId
    if s.slotSized && !s.linear && endsAssigning x.getId body then
      pre := pre ++ bs
      absorbed := some (x.getId, x', s, ia)
    else
      -- Declared here, bound to the last binding of `v` itself, as by a `let mut` statement.
      pre := match bs.back?, ia with
        | some (t, _, e), .var t' _ => if t == t' then pre ++ bs.pop.push (x', s, e)
            else (pre ++ bs).push (x', s, .atom ia)
        | _, _ => (pre ++ bs).push (x', s, .atom ia)
      ctx := mkLocal x.getId x' s .ownMut :: ctx
  return { pre, ctx, absorbed }

/-- `for i in lo...<hi do body` or `for i in lo...=hi do body`, elaborated to Core's loop
`Exp.loop`, which has a static iteration count, a condition checked before each iteration, an
accumulator, and the carried variables, which are those bound outside the loop that the body
writes.

The bound `hi` is a size expression or `min e N` with a size expression `N` as a static cap. A
static `hi` and `lo` give the count `hi - lo`, plus one for `...=`, and no loop when `lo > hi`. A
run-time `hi` gives the count `cap - lo` and the condition `i < hi`, or `i ≤ hi`. A run-time `lo`
is evaluated once before the loop and gives the condition `i < hi`. For a non-zero `lo` Core's
counter `k` runs from 0, and the body and the condition start with `let i := k + lo`, which does
not wrap because `i` stays below the cap.

An `if c then break` as the first statement is the condition `¬c` itself. A `break` elsewhere
sets a carried flag that the condition tests, and `continue` ends the iteration, so the
statements after it are not on its path. A `return v` in a loop sets a carried flag and a carried
result, declared before the outermost such loop, so that the loops stop on the flag, and after
the loop `if flag then result else rest` follows.

Core's accumulator is the word variable, not linear, declared last among those that the body ends
by assigning on every path, excluding one of the enclosing loop's state, which stays carried in
place. Without such a variable the accumulator is `()`. The loop's state is the accumulator with
the carried variables. When the loop follows `let mut x := v` and `x` is the accumulator, `v` is
its initial value and the loop's result is bound to `x`, and otherwise `x` is declared before the
loop. An assignment `x := e` of the accumulator that ends an iteration is the iteration's value.

A counter that shadows a variable the body assigns is refused, as Lean's `do` refuses it, and one
that shadows any other variable is renamed. -/
partial def elabFor (j : DoJ) (ctx : Ctx) (stx : Syntax)
    (fuse? : Option (TSyntax `ident × Option Syntax × Syntax)) (rest : List Syntax)
    (k? : Option (M (AExp × STy))) (exp? : Option STy) (iterEnd : Bool) :
    M (AExp × STy) := withRef stx do
  let ⟨iStx, iSrc, range, incl⟩ ← forHead stx
  -- The counter is a size unless the lower bound is a word, such as `(0 : UInt64)` or a word
  -- variable.
  let (loStx, overW, wordLo) ← forLowerBound range[0]
  let hiStx := range[2]
  checkShadow ctx iSrc iStx
  if let some l := lookupLocal ctx iSrc then
    if (assignedRoots stx[5]).contains iSrc then
      throwErrorAt iStx "the counter `{iSrc}` shadows the variable `{l.srcName}`, which the loop \
        body assigns: rename the counter"
  let bnd ← forBounds ctx loStx hiStx overW wordLo incl
  let overW := bnd.overW
  let lo? := bnd.lo?
  let loA := bnd.loA
  let hc := bnd.hc
  let hdyn := bnd.hdyn
  let hiE := bnd.hiE
  let cap := bnd.cap
  let n := bnd.n
  let mut pre := bnd.pre
  let mut ctx := bnd.ctx
  let iI := mkIdentFrom iStx iSrc
  -- The bound is a word, so a counter that is a size is compared as a word.
  let iW ← if overW then `(($iI).$(mkIdent `toUInt64):ident) else pure iI
  -- With a run-time lower bound `lo` on sizes, Core's counter `k` is compared with `hi - lo`, so
  -- that `i = k + lo` is bound only after the test, which keeps it below `hi`.
  let kSize := overW && lo?.isNone
  let kc0 ← fresh
  let condBound ← forCondBound stx loStx bnd iW kSize kc0 incl
  let (userCond, body) ← forUserCond (doSeqItems stx[5])
  let flags ← forReturnFlags j ctx stx body
  let hasBreak := flags.hasBreak
  let hasReturn := flags.hasReturn
  let mut flagLets := flags.flagLets
  let mut retVars? := flags.retVars?
  ctx := flags.ctx
  let ab ← forAbsorb ctx pre fuse? body
  pre := ab.pre
  ctx := ab.ctx
  let absorbed := ab.absorbed
  -- Core's accumulator is the word variable declared last in the enclosing loop's body that the
  -- body ends by assigning on every path, or else `()`. A variable of the enclosing loop's state
  -- stays carried in place, since as the inner accumulator it would be copied in and assigned
  -- back.
  let userAcc? ← forUserAcc j ctx stx body iSrc absorbed.isSome
  let user := absorbed.isSome || userAcc?.isSome
  let brk? ← if hasBreak then some <$> fresh else pure none
  if let some b := brk? then flagRolesRef.modify (·.insert b "left the loop")
  if let some b := brk? then
    flagLets := flagLets.push (b, .bool, .atom (boolAtom false))
    ctx := { name := b, ty := .bool, kind := .ownMut } :: ctx
  let (acc, accSrc, accTy, accInit) : Name × Name × STy × SAtom ← match absorbed, userAcc? with
    | some (x, x', s, ia), _ => pure (x', x, s, ia)
    | none, some l => pure (l.name, l.srcName, l.ty, .var l.name .missing)
    | none, none => do let a ← fresh; pure (a, a, .unit, unitAtom)
  -- Core's counter is a size `k`, and the user's `i` is a size unless the lower bound is a word.
  -- The counter is the user's `i` when `i` is a size and `lo` is 0. Otherwise `i` is bound to
  -- `k + lo`, with `k` first converted to a word when `i` is one, which costs no instruction.
  let zeroLo := lo? == some 0
  let ct : STy := if overW then .usize else .u64
  let direct := zeroLo && overW
  let i' ← bindName ctx iSrc
  let kc := if direct then i' else kc0
  let kw ← fresh
  let ctxL := (if direct then { mkLocal iSrc i' ct with bound := some cap }
    else { name := kc, ty := .usize : Local }) ::
      { mkLocal accSrc acc accTy (if accTy == .unit then .own else .ownMut) with } :: ctx
  let ctxI := if direct then ctxL else { mkLocal iSrc i' ct with bound := some cap } :: ctxL
  let loA := match loA with
    | .lit _ e => SAtom.lit ct e
    | a => a
  let loA := if ← doMutant "lo-ignored" then SAtom.lit ct (toExpr (0 : UInt64)) else loA
  let toW (x : Name) (e : AExp) : AExp :=
    .let_ x .missing .u64 (.prim ⟨``Prim.wordToU64, [.usize], .u64⟩ [.var kc .missing]) e
  -- A condition or body that does not name `i` is not given the binding.
  let names (xs : List Syntax) : Bool := xs.any fun x =>
    (x.find? fun t => t.isIdent &&
      t.getId.eraseMacroScopes.components.head? == some iSrc.eraseMacroScopes).isSome
  let withI (uses : Bool) (e : AExp) : AExp :=
    if direct || !uses then e
    else if overW then
      .let_ i' .missing ct (.prim ⟨``Prim.addW, [ct, ct], ct⟩ [.var kc .missing, loA]) e
    else if zeroLo then toW i' e
    else toW kw (.let_ i' .missing ct (.prim ⟨``Prim.add, [ct, ct], ct⟩
      [.var kw .missing, loA]) e)
  -- The condition tests the flags first, then the run-time bound, then the user's condition.
  let flagConds ← ((retVars?.filter (fun _ => hasReturn) |>.map (·.1)).toList ++ brk?.toList)
    |>.mapM fun z => do pure (← `(!$(mkIdentFrom stx z))).raw
  let userConds ← userCond.toList.mapM fun c => do pure (← `(($(⟨c⟩)))).raw
  let parts : List Syntax := flagConds ++ condBound.toList ++ userConds
  let conj (ps : List Syntax) (ctx : Ctx) : M AExp := do
    match ps.getLast?, ps.dropLast with
    | none, _ => pure (AExp.atom (.lit .bool (toExpr true)))
    | some p, ps => do
      let c ← ps.foldrM (fun q acc => `($(⟨q⟩) && $acc)) (⟨p⟩ : Term)
      pure (← elabE ctx c (some .bool)).1
  -- When `k` is tested against `hi - lo`, the user's condition, which may name `i`, is tested
  -- after that bound.
  let ca ← if kSize && !direct && names userConds then do
      let b ← fresh
      let ua ← conj userConds ctxI
      pure (AExp.let_ b .missing .bool (← conj (flagConds ++ condBound.toList) ctxL)
        (.ite stx (.var b .missing) (withI true ua) (.atom (boolAtom false))))
    else pure (withI (names parts) (← conj parts ctxI))
  -- The body.
  let lj : LoopJ := { acc, accTy, user, brk? }
  let j' : DoJ := { j with loop? := some lj, retVars?, join? := none, outer? := j.loop? }
  let (ba, _) ← elabSeq j' ctxI body (some (pure (endOf lj, accTy))) none true
  let ba := withI (names body) ba
  let loopA ← loopOf ctx stx n accTy accInit kc acc ca ba
  -- In the rest of the block an absorbed variable is the loop's result, and another accumulating
  -- variable is assigned it.
  let (res, ka, kt) ← forRest j ctx stx rest k? exp? iterEnd
    { acc, accSrc, accTy, user, absorbed := absorbed.isSome, userAcc := userAcc?.isSome, retVars?, hasReturn }
  return (wrap (pre ++ flagLets) (splice loopA res accTy ka), kt)

/-- The loop with body `ba`, built with `Exp.loop`. It carries the variables bound outside it that
the body writes, or moves when they are linear, since the body moves the old value of a linear
variable it assigns. The body hands back its accumulator with their values through one tuple
constructor naming them, so that the memory lowering keeps them in place, and the loop's result
is bound for the rest of the block. The loop's state is `(acc, (x₁, (x₂, … ())))`, which is the
accumulator, a word variable or `()`, followed by the carried variables of the program in the
order they are declared, and then the flag and value of `return`. -/
partial def loopOf (ctx : Ctx) (stx : Syntax) (n : Expr) (s : STy) (ia : SAtom) (i acc : Name)
    (ca ba : AExp) : M AExp := do
  let moved := ctx.filter (fun l => l.ty.linear && l.kind == .ownMut && ba.atomVars.contains l.name)
  let ws := (ba.writes ++ ca.writes ++ moved.map (·.name)).filter fun z => z != i && z != acc
  let names := ws.foldl (fun l z => if l.contains z then l else l ++ [z]) []
  -- Declaration order, since the context is innermost first, with the flags last.
  let pos (z : Name) : Nat := ctx.length - (ctx.findIdx? (·.name == z)).getD 0
  let flag (z : Name) : Bool := isTemp ((lookupVar ctx z).map (·.srcName) |>.getD z)
  let names := names.toArray.qsort (fun a b =>
    if flag a != flag b then !flag a else pos a < pos b) |>.toList
  let carried ← names.mapM fun z => do
    let some l := lookupVar ctx z | throwErrorAt stx "internal error: unbound `{z}`"
    pure (z, l.ty)
  let body ← mapTail ba s fun a => tupleE s a carried (folded := true)
  let y ← fresh
  return .loop stx n s ia i acc carried ca body y (.atom (.var y .missing))

end

end Millipede.Meta
