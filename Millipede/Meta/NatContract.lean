module

public import Lean
public import Millipede.Meta.Overflow
public meta import Millipede.Meta.Overflow

@[expose] public meta section

/-!
# Words as naturals in contracts

In a contract, which is a `requires` or `ensures` clause, the `invariant` of `mp program`, a loop
invariant given to `mp_safe` or `mp_auto`, or a term written `contract% t`, a machine word reads as
the natural number it stands for. `x + y ≤ n` about words `x y : UInt64` is the statement
`↑x + ↑y ≤ n` about naturals, where `↑x` is `x.toNat`, so it holds or fails as the mathematical
sum does. The plain operators of a function body carry the obligation that their result fits, so
wherever the obligations of the code hold, the natural reading of a contract agrees with the code.

A contract is elaborated in three steps.

1. `a +% b`, `a -% b` and `a *% b` become `wrap (a + b)` and so on. `wrap` marks a word term that
   is meant modulo `2^64`, or `2^8` for bytes, and it is the explicit form of modular arithmetic in
   a contract.
2. The term is elaborated as a Lean term. A coercion from each word type to `Nat` is in scope
   everywhere, so a comparison of a word with a natural, as in `x ≤ s.length`, is already a
   comparison of naturals, and a word passed where a natural is expected is coerced.
3. `natify` rewrites the elaborated term. Every comparison `≤ < ≥ >` of words becomes one of
   naturals, and so does an equation or disequation of words with arithmetic on a side. Below
   such a comparison, and below `↑t`, `+ - * / % ^` of words become the same operations on
   naturals, a word literal becomes a natural literal, `wrap t` becomes `↑t` with `t` left as
   words, and any other word term `t` becomes `↑t`. An equation of words without arithmetic, such
   as `p'.y = p.y`, means the same in both readings and is left as it is, so `subst` and `simp`
   still use it. So is an equation whose arithmetic is all inside `wrap`, as `y = x +% 1`, which
   is the equation `y = x + 1` of words. Any `wrap` left is then removed. An `if` whose condition changed gets the decision procedure of its new
   condition.

After `natify`, each subtraction of naturals `a - b` in the contract is checked for a bound:
`omega` must prove `b ≤ a` from the comparisons of naturals in the contract, in the facts passed
in, which are the `requires` for an `ensures`, and in the predicates they apply, unfolded. A
subtraction without one gets a warning, since it is `0` when `b` exceeds `a`. The option
`mp.warnContractSub false` turns the warning off for a contract that means the truncation.

The coercions are tagged `@[coe]`, so a goal shows `↑x` and no `toNat`. The automation already
reads word comparisons through `UInt64.le_iff_toNat_le` and its kin, so the contracts it proves
are the same statements as before, written without `toNat`.
-/

namespace Millipede

/-- `wrap t` is the word term `t` meant modulo the width of its type. In a contract it keeps `t`
from being read as a natural; elsewhere it is `t`. -/
def wrap {α : Type} (x : α) : α := x

@[simp] theorem wrap_eq {α : Type} (x : α) : wrap x = x := rfl

/-- Membership in a range `lo...<hi`, which excludes `hi`, is a pair of comparisons. -/
@[simp, grind =] theorem mem_rco_iff {α : Type} [LE α] [LT α] {a lo hi : α} :
    a ∈ lo...<hi ↔ lo ≤ a ∧ a < hi := Iff.rfl

/-- Membership in a range `lo...=hi`, which includes `hi`, is a pair of comparisons. -/
@[simp, grind =] theorem mem_rcc_iff {α : Type} [LE α] {a lo hi : α} :
    a ∈ lo...=hi ↔ lo ≤ a ∧ a ≤ hi := Iff.rfl

instance : Coe UInt8 Nat := ⟨UInt8.toNat⟩
instance : Coe UInt16 Nat := ⟨UInt16.toNat⟩
instance : Coe UInt32 Nat := ⟨UInt32.toNat⟩
instance : Coe UInt64 Nat := ⟨UInt64.toNat⟩

attribute [coe] UInt8.toNat UInt16.toNat UInt32.toNat UInt64.toNat

end Millipede

namespace Millipede.Meta

open Lean Elab Term Meta

/-- The word types with their `toNat`. A size, of type `usize` or `Word`, is a word. -/
def wordToNat : List (Name × Name) :=
  [(``UInt8, ``UInt8.toNat), (``UInt16, ``UInt16.toNat), (``UInt32, ``UInt32.toNat),
   (``UInt64, ``UInt64.toNat), (``Millipede.usize, ``UInt64.toNat),
   (``Millipede.Word, ``UInt64.toNat)]

/-- The `toNat` of the word type `ty`, when it is one. -/
def wordToNat? (ty : Expr) : Option Name :=
  match ty.consumeMData.constName? with
  | some n => wordToNat.lookup n
  | none => none

/-- The arithmetic operators that `natify` carries over to naturals, with their arity. -/
def wordArith : List Name :=
  [``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HDiv.hDiv, ``HMod.hMod]

/-- Whether the word term `e` has arithmetic outside `wrap`. -/
partial def hasWordArith (e : Expr) : Bool :=
  if e.isAppOf ``Millipede.wrap then false
  else if (wordArith.any (e.isAppOfArity · 6) && (wordToNat? (e.getArg! 0)).isSome) ||
      (e.isAppOfArity ``HPow.hPow 6 && (wordToNat? (e.getArg! 0)).isSome) then true
  else match e with
    | .app f a => hasWordArith f || hasWordArith a
    | .mdata _ b => hasWordArith b
    | _ => false

register_option mp.contract.seedBug : Bool := {
  defValue := false
  descr := "test only: the contract elaborator reads `x + y` about words as `↑(x + y)` instead of \
    `↑x + ↑y`, so that the tests of contracts are seen to catch it"
}

mutual

/-- The word term `t`, whose type has the `toNat` `toN`, as a natural (step 3 of the module
docstring). -/
partial def natOfWord (toN : Name) (t : Expr) : MetaM Expr := do
  let t := t.consumeMData
  if t.isAppOfArity ``Millipede.wrap 2 then return mkApp (mkConst toN) t.appArg!
  if t.isAppOfArity ``OfNat.ofNat 3 then
    if let some n := (t.getArg! 1).rawNatLit? then return mkNatLit n
  if wordArith.any (t.isAppOfArity · 6) && (wordToNat? (t.getArg! 0)).isSome &&
      !(mp.contract.seedBug.get (← getOptions) && t.isAppOf ``HAdd.hAdd) then
    let a ← natOfWord toN (t.getArg! 4)
    let b ← natOfWord toN (t.getArg! 5)
    return ← mkAppM t.getAppFn.constName! #[a, b]
  if t.isAppOfArity ``HPow.hPow 6 && (wordToNat? (t.getArg! 0)).isSome &&
      (t.getArg! 1).isConstOf ``Nat then
    return ← mkAppM ``HPow.hPow #[← natOfWord toN (t.getArg! 4), ← natify (t.getArg! 5)]
  return mkApp (mkConst toN) (← natify t)

/-- The contract `e` with words read as naturals (step 3 of the module docstring). -/
partial def natify (e : Expr) : MetaM Expr :=
  Meta.transform e (pre := pre) (post := post)
where
  pre (e : Expr) : MetaM TransformStep := do
    -- `↑t` of a word term.
    if e.isApp && e.getAppNumArgs == 1 then
      if let some c := e.getAppFn.constName? then
        if wordToNat.any (·.2 == c) then return .done (← natOfWord c e.appArg!)
    -- A comparison of words.
    for (rel, all) in [(``LE.le, true), (``LT.lt, true), (``GE.ge, true), (``GT.gt, true),
        (``Eq, false), (``Ne, false)] do
      let ar := if rel == ``Eq || rel == ``Ne then 3 else 4
      if e.isAppOfArity rel ar then
        let ty := e.getArg! 0
        if let some toN := wordToNat? ty then
          let (a, b) := (e.getArg! (ar - 2), e.getArg! (ar - 1))
          if all || hasWordArith a || hasWordArith b then
            return .done (← mkAppM rel #[← natOfWord toN a, ← natOfWord toN b])
    return .continue
  post (e : Expr) : MetaM TransformStep := do
    if e.isAppOfArity ``Millipede.wrap 2 then return .done e.appArg!
    -- An `if` or `decide` whose condition changed gets the instance of its new condition.
    let fix (c inst : Expr) : MetaM (Option Expr) := do
      if (← instantiateMVars (← inferType inst)) == mkApp (mkConst ``Decidable) c then
        return none
      synthInstance? (mkApp (mkConst ``Decidable) c)
    if e.isAppOfArity ``ite 5 || e.isAppOfArity ``dite 5 then
      if let some i ← fix (e.getArg! 1) (e.getArg! 2) then
        let a := e.getAppArgs
        return .done (mkAppN e.getAppFn (a.set! 2 i))
    if e.isAppOfArity ``Decidable.decide 2 then
      if let some i ← fix (e.getArg! 0) (e.getArg! 1) then
        return .done (mkApp2 e.getAppFn (e.getArg! 0) i)
    return .done e

end

/-- Whether `e` is a comparison `≤ < ≥ >` or an equation of naturals. -/
def isNatFact (e : Expr) : Bool :=
  ([``LE.le, ``LT.lt, ``GE.ge, ``GT.gt].any (e.isAppOfArity · 4) || e.isAppOfArity ``Eq 3) &&
    (e.getArg! 0).isConstOf ``Nat

/-- The comparisons of naturals and the subtractions of naturals in `e`, with each binder
replaced by a fresh variable of the local context `lctx`. A predicate applied in `e`, a constant
whose definition is a proposition, is unfolded and read as a contract, `depth` times. -/
partial def factsAndSubs (e : Expr) (lctx : IO.Ref LocalContext) (facts subs : IO.Ref (Array Expr))
    (depth : Nat := 2) : MetaM Unit := do
  let rec go (e : Expr) (depth : Nat) : MetaM Unit := do
    match e with
    | .forallE n t b bi | .lam n t b bi =>
      go t depth
      let fv ← mkFreshFVarId
      lctx.modify (·.mkLocalDecl fv n t bi)
      go (b.instantiate1 (.fvar fv)) depth
    | .letE n t v b _ =>
      go v depth
      let fv ← mkFreshFVarId
      lctx.modify (·.mkLetDecl fv n t v)
      go (b.instantiate1 (.fvar fv)) depth
    | .mdata _ b => go b depth
    | .app .. =>
      if isNatFact e then facts.modify (·.push e)
      if e.isAppOfArity ``HSub.hSub 6 && (e.getArg! 0).isConstOf ``Nat then subs.modify (·.push e)
      if depth > 0 && !e.hasLooseBVars then
        if let some c := e.getAppFn.constName? then
          if let some (.defnInfo _) := (← getEnv).find? c then
            let u? ← withLCtx (← lctx.get) {} do
              try
                if ← isProp e then
                  match ← unfoldDefinition? e with
                  | some u => some <$> natify u.headBeta
                  | none => pure none
                else pure none
              catch _ => pure none
            if let some u := u? then go u (depth - 1)
      for x in e.getAppArgs do go x depth
    | _ => pure ()
  go e depth

/-- The subtractions of naturals `a - b` in `e` that nothing in `e` or `facts` bounds: `omega`
does not prove `b ≤ a` from the comparisons of naturals in them and in the predicates they apply.
The comparisons are taken from every part of the contract, whatever their position, so the check
can miss a subtraction that is only bounded on another path, and it never reports a bounded one. -/
def unboundedSubs (e : Expr) (facts : Array Expr) : TermElabM (Array (Expr × Expr)) := do
  let lctx ← IO.mkRef (← getLCtx)
  let fs ← IO.mkRef #[]
  let subs ← IO.mkRef #[]
  -- The subtractions of the facts are checked where the facts are written.
  let junk ← IO.mkRef #[]
  for f in facts do factsAndSubs f lctx fs junk
  factsAndSubs e lctx fs subs
  let hyps ← fs.get
  let mut out := #[]
  for x in ← subs.get do
    let (a, b) := (x.getArg! 4, x.getArg! 5)
    if out.any (· == (a, b)) then continue
    let goal := hyps.foldr (fun h acc => mkForall `h .default h acc) (mkApp4 (mkConst ``LE.le [0])
      (mkConst ``Nat) (mkConst ``instLENat) b a)
    let ok ← withLCtx (← lctx.get) {} do
      let s ← saveState
      let ok ← try
          let m ← mkFreshExprMVar goal
          let tac ← `(tactic| (intros; omega))
          let rest ← Term.withoutErrToSorry <| Tactic.run m.mvarId! (Tactic.evalTactic tac)
          pure rest.isEmpty
        catch _ => pure false
      s.restore
      pure ok
    unless ok do out := out.push (a, b)
  return out

/-- The membership `a ∈ r` in a range `r`, which is `lo...<hi`, which excludes `hi`, or
`lo...=hi`, as the comparisons `lo ≤ a ∧ a < hi` or `lo ≤ a ∧ a ≤ hi`. -/
def rangeMem? (a r : Term) : MacroM (Option Term) := do
  let k := r.raw.getKind
  let lo : Term := ⟨r.raw[0]⟩
  let hi : Term := ⟨r.raw[2]⟩
  if k == `Std.«term_...<_» then return some (← `(($lo ≤ $a ∧ $a < $hi)))
  if k == `Std.«term_...=_» then return some (← `(($lo ≤ $a ∧ $a ≤ $hi)))
  return none

/-- `a +% b`, `a -% b` and `a *% b` in the syntax `stx` as `wrap (a + b)` and so on, and the
membership `a ∈ lo...<hi` in a range, also in the binders `∀ x ∈ lo...<hi, p` and
`∃ x ∈ lo...<hi, p`, as the comparisons `lo ≤ a ∧ a < hi`, which are then read as naturals. -/
partial def wrapOps (stx : Syntax) : TermElabM Syntax :=
  stx.replaceM fun s => do
    let k := s.getKind
    if k == ``mpAddW then return some (← `(Millipede.wrap ($(⟨s[0]⟩) + $(⟨s[2]⟩))))
    if k == ``mpSubW then return some (← `(Millipede.wrap ($(⟨s[0]⟩) - $(⟨s[2]⟩))))
    if k == ``mpMulW then return some (← `(Millipede.wrap ($(⟨s[0]⟩) * $(⟨s[2]⟩))))
    match s with
    | `($a ∈ $r) =>
      let some c ← liftMacroM (rangeMem? a r) | return none
      return some (← wrapOps c)
    | `(∀ $x:ident $pred:binderPred, $p) =>
      let `(binderPred| ∈ $r) := pred | return none
      let some c ← liftMacroM (rangeMem? x r) | return none
      return some (← wrapOps (← `(∀ $x:ident, $c → $p)))
    | `(∃ $x:ident $pred:binderPred, $p) =>
      let `(binderPred| ∈ $r) := pred | return none
      let some c ← liftMacroM (rangeMem? x r) | return none
      return some (← wrapOps (← `(∃ $x:ident, $c ∧ $p)))
    | _ => return none

register_option mp.warnContractSub : Bool := {
  defValue := true
  descr := "warn of a subtraction of naturals in a contract that nothing in the contract bounds; \
    turn it off for a contract that means the truncating subtraction"
}

/-- Elaborate the contract `stx` against `expected`, with words read as naturals, and warn at
`stx` of each subtraction that nothing bounds. `facts` are propositions that the contract may
assume, which for an `ensures` is the `requires`. -/
def elabContract (stx : Syntax) (expected : Option Expr := some (mkSort .zero))
    (facts : Array Expr := #[]) (warn : Bool := true) : TermElabM Expr := do
  let stx' ← wrapOps stx
  -- Elaborated as a public term, so that a `match` or a proof in it compiles to public auxiliary
  -- declarations, named under the module, which the exported `requires` and contract statements
  -- may mention.
  let e ← withExporting <| withDeclNameForAuxNaming ((← getMainModule) ++ `_mpContract) do
    let e ← elabTermEnsuringType stx' expected
    synthesizeSyntheticMVarsNoPostponing
    pure e
  let e ← instantiateMVars e
  let e ← natify e
  if warn && mp.warnContractSub.get (← getOptions) then
    for (a, b) in ← unboundedSubs e facts do
      logWarningAt stx m!"the subtraction `{a} - {b}` in this contract is of naturals, which is 0 \
        when `{b}` exceeds `{a}`, and nothing in the contract bounds it; state `{b} ≤ {a}`, or \
        write `wrap` around a subtraction of words that is meant to wrap"
  return e

/-- `contract% t` is `t` with machine words read as naturals, as in a `requires` or `ensures`
clause. A predicate that contracts mention reads like a contract when its body is written so. -/
syntax (name := contractTerm) "contract% " term : term

@[term_elab contractTerm] def elabContractTerm : TermElab := fun stx expected? => do
  -- The types of the variables in scope may still be unknown, as in the generated statements of
  -- an interface, so the contract waits for them.
  if ← (← getLCtx).anyM fun d => return (← instantiateMVars d.type).hasExprMVar then tryPostpone
  elabContract stx[1] expected?

end Millipede.Meta
