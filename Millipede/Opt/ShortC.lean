module

public import Millipede.Opt.Rules

@[expose] public section

/-!
# Short-circuit boolean operators

The elaborator gives `a || b` and `a && b` the strict primitives `or` and `and` when evaluating `b`
has no obligations and no effects, so both operands are computed before the operator. The rule
`shortc` turns such an operator into a conditional that computes its right operand only when the
left one does not decide the result. A `let y := b` followed by `a || y`, where `y` occurs nowhere
else, becomes `if a then true else b`, and with `a && y` it becomes `if a then b else false`. The
operator may be the tail of the `let` or the term bound by a second `let` that follows it. The term
`b` must be a primitive, a `let` of such terms, or a conditional whose arms are atoms or such
terms, so it calls nothing and writes nothing.

Such a `let y := b` followed by a conditional, or by a `let` of a conditional, whose condition does
not read `y` moves into the arm that reads `y`. Operands bound by `let`s before the operators then
reach the arms of the conditionals that the operators became. The pass makes two sweeps, because
a `let` moved into an arm meets an operator there that the first sweep has passed. A chain such as
`('0' <= c && c <= '9') || c == '!'` becomes `if '0' <= c then c <= '9' else false`, tested once
more by the `if` that `||` became, and the comparison with `'!'` runs only when that test fails.

The rule never adds steps under a cost model in which a division costs at least a primitive, a
conditional at most a `let` and a primitive, a conditional and a literal at most a `let` and two
primitives, and a word at most a `let` and a primitive. The pass runs only under such a cost model,
which the models of the x64, arm64 and riscv64 backends are.

## Theorem map

`scBody_denote` and `scBody_safe` are the laws of the rule, which rest on `scPrim?_denote` and
`scPrim?_safe` for one operator and on `Sub.skip_rel` and `Sub.skip_inj` for moving a `let` into
an arm. `scRule_stepsLe` in Steps.lean bounds its steps.
-/

namespace Millipede.Opt

open Millipede

variable {fnSigs : List FSig} {calleeSems : FEnv fnSigs} {calleeCosts : CostEnv fnSigs} {varTypes : List Ty}

/-- Removes the second binder, which must not occur. -/
abbrev Sub.skip (s u : Ty) : Sub (s :: u :: varTypes) (s :: varTypes) := (Sub.under (s := u) none).lift s

theorem Sub.skip_inj (s u : Ty) : (Sub.skip (varTypes := varTypes) s u).Inj :=
  Sub.Inj.lift (Sub.under_inj (by simp)) s

theorem Sub.skip_rel {s u : Ty} (x : s.carrier) (v : u.carrier) (env : Env varTypes) :
    (Sub.skip s u).Rel (.cons x (.cons v env)) (.cons x env) :=
  Sub.Rel.lift (Sub.under_rel (by simp)) x

/-- Whether a term is an atom. -/
def _root_.Millipede.Exp.isAtom {t : Ty} : Exp fnSigs varTypes t → Bool
  | .atom _ => true
  | _ => false

/-- A term that `shortc` may compute only on some paths: a primitive, a `let` of two such terms,
or a conditional each of whose arms is an atom or such a term. It calls nothing, writes nothing
and has no atom in a tail position outside a conditional, so every run of it takes at least a
primitive's steps or a conditional's and an atom's. -/
def _root_.Millipede.Exp.scOp : {varTypes : List Ty} → {t : Ty} → Exp fnSigs varTypes t → Bool
  | _, _, .prim _ _ => true
  | _, _, .let_ e₁ e₂ => e₁.scOp && e₂.scOp
  | _, _, .ite _ e₁ e₂ => (e₁.isAtom || e₁.scOp) && (e₂.isAtom || e₂.scOp)
  | _, _, _ => false

theorem _root_.Millipede.Exp.scOp_world (oracle : Oracle) {t : Ty} (e : Exp fnSigs varTypes t) (h : e.scOp = true) :
    ∀ (env : Env varTypes) (w : World), (e.denote oracle calleeSems env w).2 = w := by
  induction e <;> intro env w <;> simp only [Exp.scOp, Bool.and_eq_true, Bool.or_eq_true,
    reduceCtorEq] at h
  case ite c e₁ e₂ ih₁ ih₂ =>
    simp only [Exp.denote]
    split
    · rcases h.1 with h₁ | h₁
      · cases e₁ <;> simp_all [Exp.isAtom, Exp.denote]
      · exact ih₁ h₁ env w
    · rcases h.2 with h₂ | h₂
      · cases e₂ <;> simp_all [Exp.isAtom, Exp.denote]
      · exact ih₂ h₂ env w
  all_goals grind [Exp.denote]

/-- The left operand `a` of `a op y`, where `y` is the innermost variable, bound to `b`, and `a`
another atom, with `b` at the type of `y`. -/
def scArgs? : {s : Ty} → Exp fnSigs varTypes s → Args (s :: varTypes) [.bool, .bool] → Option (Atom varTypes .bool × Exp fnSigs varTypes .bool)
  | _, b, .cons a (.cons (.var .here) .nil) => (a.subst (Sub.under none)).map (·, b)
  | _, _, .cons _ (.cons (.var (.there _)) .nil) => none
  | _, _, .cons _ (.cons (.lit _) .nil) => none

/-- `a || y` or `a && y` as a conditional, where `y` is the innermost variable, bound to `b`, and
`a` another atom: `if a then true else b` or `if a then b else false`. -/
def scPrim? {s : Ty} (b : Exp fnSigs varTypes s) : {ps : List Ty} → {r : Ty} → Prim ps r → Args (s :: varTypes) ps →
    Option (Exp fnSigs varTypes r)
  | _, _, .or, args => (scArgs? b args).map fun ab => .ite ab.1 (.atom (.lit true)) ab.2
  | _, _, .and, args => (scArgs? b args).map fun ab => .ite ab.1 ab.2 (.atom (.lit false))
  | _, _, _, _ => none

/-- The rewrite of the scope `e₂` of `let y := b`: the operator on `y` as a conditional, as the
whole scope or as the term of a second `let`, or `let y := b` moved into the arm of a conditional
that reads `y`. -/
def scBody {s t : Ty} (b : Exp fnSigs varTypes s) : Exp fnSigs (s :: varTypes) t → Option (Exp fnSigs varTypes t)
  | .prim p args => scPrim? b p args
  | .let_ (.prim p args) k =>
    (scPrim? b p args).bind fun h => (k.subst (Sub.skip _ _)).map fun k' => .let_ h k'
  | .let_ (.ite c x f) k =>
    match c.subst (Sub.under none), k.subst (Sub.skip _ _) with
    | some c', some k' =>
      match x.subst (Sub.under none), f.subst (Sub.under none) with
      | some x', _ => some (.let_ (.ite c' x' (.let_ b f)) k')
      | none, some f' => some (.let_ (.ite c' (.let_ b x) f') k')
      | none, none => none
    | _, _ => none
  | .ite c x f =>
    match c.subst (Sub.under none) with
    | some c' =>
      match x.subst (Sub.under none), f.subst (Sub.under none) with
      | some x', _ => some (.ite c' x' (.let_ b f))
      | none, some f' => some (.ite c' (.let_ b x) f')
      | none, none => none
    | none => none
  | _ => none

/-- The `shortc` rule at one node. -/
def scRule : {varTypes : List Ty} → {t : Ty} → Exp fnSigs varTypes t → Exp fnSigs varTypes t
  | _, _, .let_ e₁ e₂ => if e₁.scOp then (scBody e₁ e₂).getD (.let_ e₁ e₂) else .let_ e₁ e₂
  | _, _, e => e

/-! ## Denotation and obligations -/

/-- The cases of `scArgs?`: the arguments are `a, y` with `y` the innermost variable, of type
`bool`, and `a` another atom. -/
theorem scArgs?_elim {s : Ty} {b : Exp fnSigs varTypes s} {args : Args (s :: varTypes) [.bool, .bool]}
    {ab : Atom varTypes .bool × Exp fnSigs varTypes .bool} (h : scArgs? b args = some ab)
    (P : ∀ {s : Ty}, Exp fnSigs varTypes s → Args (s :: varTypes) [.bool, .bool] → Atom varTypes .bool × Exp fnSigs varTypes .bool → Prop)
    (hP : ∀ (b : Exp fnSigs varTypes .bool) (a : Atom (.bool :: varTypes) .bool) (a' : Atom varTypes .bool),
      a.subst (Sub.under none) = some a' → P b (.cons a (.cons (.var .here) .nil)) (a', b)) :
    P b args ab := by
  rcases args with _ | ⟨a, _ | ⟨y, _ | _⟩⟩
  cases y with
  | lit => cases h
  | var m =>
    cases m with
    | there => cases h
    | here =>
      simp only [scArgs?, Option.map_eq_some_iff] at h
      obtain ⟨a', ha, rfl⟩ := h
      exact hP b a a' ha

theorem under_rel_none {s : Ty} (v : s.carrier) (env : Env varTypes) :
    (Sub.under (none : Option (Atom varTypes s))).Rel (.cons v env) env :=
  Sub.under_rel (by simp)

theorem under_inj_none {s : Ty} : (Sub.under (none : Option (Atom varTypes s))).Inj :=
  Sub.under_inj (by simp)

section
variable (oracle : Oracle) {s : Ty} {b : Exp fnSigs varTypes s}

theorem scPrim?_denote {ps : List Ty} {r : Ty} {p : Prim ps r} {args : Args (s :: varTypes) ps}
    {h : Exp fnSigs varTypes r} (hh : scPrim? b p args = some h) (hb : ∀ env w, (b.denote oracle calleeSems env w).2 = w)
    (env : Env varTypes) (w : World) :
    h.denote oracle calleeSems env w = (p.denote (args.denote (.cons (b.denote oracle calleeSems env w).1 env)), w) := by
  unfold scPrim? at hh
  split at hh
  · simp only [Option.map_eq_some_iff] at hh
    obtain ⟨ab, hab, rfl⟩ := hh
    revert hb
    refine scArgs?_elim hab (fun b args ab => (∀ env w, (b.denote oracle calleeSems env w).2 = w) →
      (Exp.ite ab.1 (.atom (.lit true)) ab.2).denote oracle calleeSems env w =
        (Prim.or.denote (args.denote (.cons (b.denote oracle calleeSems env w).1 env)), w)) ?_
    intro b a a' ha hb
    have hd := Atom.subst_denote ha (under_rel_none (b.denote oracle calleeSems env w).1 env)
    simp only [Exp.denote, Args.denote, Prim.denote, hd]
    generalize Atom.denote a _ = x
    cases x <;> simp [Atom.denote] <;> exact Prod.ext rfl (hb env w)
  · simp only [Option.map_eq_some_iff] at hh
    obtain ⟨ab, hab, rfl⟩ := hh
    revert hb
    refine scArgs?_elim hab (fun b args ab => (∀ env w, (b.denote oracle calleeSems env w).2 = w) →
      (Exp.ite ab.1 ab.2 (.atom (.lit false))).denote oracle calleeSems env w =
        (Prim.and.denote (args.denote (.cons (b.denote oracle calleeSems env w).1 env)), w)) ?_
    intro b a a' ha hb
    have hd := Atom.subst_denote ha (under_rel_none (b.denote oracle calleeSems env w).1 env)
    simp only [Exp.denote, Args.denote, Prim.denote, hd]
    generalize Atom.denote a _ = x
    cases x <;> simp [Atom.denote] <;> exact Prod.ext rfl (hb env w)
  · cases hh

theorem scPrim?_safe {ps : List Ty} {r : Ty} {p : Prim ps r} {args : Args (s :: varTypes) ps}
    {h : Exp fnSigs varTypes r} (hh : scPrim? b p args = some h) (env : Env varTypes) (w : World)
    (hs : b.safe oracle calleeSems env w) : h.safe oracle calleeSems env w := by
  unfold scPrim? at hh
  split at hh
  · simp only [Option.map_eq_some_iff] at hh
    obtain ⟨ab, hab, rfl⟩ := hh
    revert hs
    refine scArgs?_elim hab (fun b _ ab => b.safe oracle calleeSems env w →
      (Exp.ite ab.1 (.atom (.lit true)) ab.2).safe oracle calleeSems env w) ?_
    intro b a a' ha hs
    simp [Exp.safe, hs]
  · simp only [Option.map_eq_some_iff] at hh
    obtain ⟨ab, hab, rfl⟩ := hh
    revert hs
    refine scArgs?_elim hab (fun b _ ab => b.safe oracle calleeSems env w →
      (Exp.ite ab.1 ab.2 (.atom (.lit false))).safe oracle calleeSems env w) ?_
    intro b a a' ha hs
    simp [Exp.safe, hs]
  · cases hh

theorem scBody_denote {t : Ty} {e₂ : Exp fnSigs (s :: varTypes) t} {e' : Exp fnSigs varTypes t} (he : scBody b e₂ = some e')
    (hb : ∀ env w, (b.denote oracle calleeSems env w).2 = w) (env : Env varTypes) (w : World) :
    e'.denote oracle calleeSems env w = (Exp.let_ b e₂).denote oracle calleeSems env w := by
  have hw := hb env w
  have hr : (Sub.under (none : Option (Atom varTypes s))).Rel (.cons (b.denote oracle calleeSems env w).1 env) env :=
    under_rel_none _ _
  unfold scBody at he
  split at he
  · simp only [Exp.denote, scPrim?_denote oracle he hb]
    conv => rhs; rw [hw]
  · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at he
    obtain ⟨h, hh, k', hk, rfl⟩ := he
    simp only [Exp.denote, scPrim?_denote oracle hh hb]
    rw [Exp.subst_denote oracle _ _ _ (Sub.skip_inj _ _) hk _ _ (Sub.skip_rel _ _ _)]
    conv => rhs; rw [hw]
  · split at he
    · rename_i c' k' hc hk
      have hcd := Atom.subst_denote hc hr
      split at he <;> cases he
      all_goals
        rename_i hx
        simp only [Exp.denote, hcd]
        simp only [hw]
        split <;> rw [Exp.subst_denote oracle _ _ _ (Sub.skip_inj _ _) hk _ _ (Sub.skip_rel _ _ _)] <;>
          (try rw [Exp.subst_denote oracle _ _ _ under_inj_none hx _ _ hr])
    · cases he
  · split at he
    · rename_i c' hc
      have hcd := Atom.subst_denote hc hr
      split at he <;> cases he
      all_goals
        rename_i hx
        simp only [Exp.denote, hcd, hw]
        split <;> (try rw [Exp.subst_denote oracle _ _ _ under_inj_none hx _ _ hr]) <;> rfl
    · cases he
  · cases he

theorem scBody_safe {t : Ty} {e₂ : Exp fnSigs (s :: varTypes) t} {e' : Exp fnSigs varTypes t} (he : scBody b e₂ = some e')
    (hb : ∀ env w, (b.denote oracle calleeSems env w).2 = w) (env : Env varTypes) (w : World)
    (hs : (Exp.let_ b e₂).safe oracle calleeSems env w) : e'.safe oracle calleeSems env w := by
  have hw := hb env w
  have hr : (Sub.under (none : Option (Atom varTypes s))).Rel (.cons (b.denote oracle calleeSems env w).1 env) env :=
    under_rel_none _ _
  obtain ⟨hs₁, hs₂⟩ := hs
  rw [hw] at hs₂
  unfold scBody at he
  split at he
  · exact scPrim?_safe oracle he env w hs₁
  · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at he
    obtain ⟨h, hh, k', hk, rfl⟩ := he
    obtain ⟨-, hk₂⟩ := hs₂
    refine ⟨scPrim?_safe oracle hh env w hs₁, ?_⟩
    simp only [scPrim?_denote oracle hh hb] at hk₂ ⊢
    exact Exp.subst_safe oracle _ _ _ (Sub.skip_inj _ _) hk _ _ (Sub.skip_rel _ _ _) _ hk₂
  · split at he
    · rename_i c' k' hc hk
      have hcd := Atom.subst_denote hc hr
      obtain ⟨⟨hx, hf⟩, hk₂⟩ := hs₂
      split at he <;> cases he
      all_goals
        rename_i hsub
        simp only [Exp.safe, Exp.denote, hcd] at hx hf hk₂ ⊢
        refine ⟨⟨fun hc => ?_, fun hc => ?_⟩, ?_⟩
      · exact Exp.subst_safe oracle _ _ _ under_inj_none hsub _ _ hr _ (hx hc)
      · exact ⟨hs₁, by rw [hw]; exact hf hc⟩
      · simp only [hw]
        split <;> rename_i hcv <;> simp only [hcv] at hk₂ <;>
          (try rw [Exp.subst_denote oracle _ _ _ under_inj_none hsub _ _ hr]) <;>
          exact Exp.subst_safe oracle _ _ _ (Sub.skip_inj _ _) hk _ _ (Sub.skip_rel _ _ _) _ hk₂
      · exact ⟨hs₁, by rw [hw]; exact hx hc⟩
      · exact Exp.subst_safe oracle _ _ _ under_inj_none hsub _ _ hr _ (hf hc)
      · simp only [hw]
        split <;> rename_i hcv <;> simp only [hcv] at hk₂ <;>
          (try rw [Exp.subst_denote oracle _ _ _ under_inj_none hsub _ _ hr]) <;>
          exact Exp.subst_safe oracle _ _ _ (Sub.skip_inj _ _) hk _ _ (Sub.skip_rel _ _ _) _ hk₂
    · cases he
  · split at he
    · rename_i c' hc
      have hcd := Atom.subst_denote hc hr
      obtain ⟨hx, hf⟩ := hs₂
      split at he <;> cases he
      all_goals
        rename_i hsub
        simp only [Exp.safe, hcd] at hx hf ⊢
        refine ⟨fun hc => ?_, fun hc => ?_⟩
      · exact Exp.subst_safe oracle _ _ _ under_inj_none hsub _ _ hr _ (hx hc)
      · exact ⟨hs₁, by rw [hw]; exact hf hc⟩
      · exact ⟨hs₁, by rw [hw]; exact hx hc⟩
      · exact Exp.subst_safe oracle _ _ _ under_inj_none hsub _ _ hr _ (hf hc)
    · cases he
  · cases he

end

/-- The cost models under which `shortc` never adds steps: a division costs at least a primitive, a
conditional at most a `let` and a primitive, a conditional and a literal at most a `let` and two
primitives, and the word that a literal copies at most a `let` and a primitive. -/
def scCostOk (costModel : CostModel) : Bool :=
  decide (costModel.prim ≤ costModel.div) && decide (costModel.ite ≤ costModel.let_ + costModel.prim) &&
    decide (costModel.ite + costModel.atom + costModel.word ≤ costModel.let_ + 2 * costModel.prim) && decide (costModel.word ≤ costModel.let_ + costModel.prim)

/-- The `shortc` rule at one node as a pass. -/
def scNode : Pass := {
  name := "shortc"
  run := scRule
  denote := fun oracle _ _ _ _ e env w => by
    unfold scRule; split
    · rename_i e₁ e₂
      split
      · rename_i ho
        cases h : scBody e₁ e₂ with
        | none => rfl
        | some e' => exact scBody_denote oracle h (e₁.scOp_world oracle ho) env w
      · rfl
    · rfl
  safe := fun oracle _ _ _ _ e env w hs => by
    revert hs; unfold scRule; split
    · rename_i e₁ e₂
      split
      · rename_i ho
        cases h : scBody e₁ e₂ with
        | none => exact id
        | some e' => exact scBody_safe oracle h (e₁.scOp_world oracle ho) env w
      · exact id
    · exact id }

/-- Short circuits of `||` and `&&`. -/
def scPass : Pass := { (Pass.bu scNode).iter 1 with costOk := scCostOk, switch := "strength" }

/-- Short circuits of `||` and `&&` outside the bodies of the callees named in `imports`. -/
def scPassO (imports : List String) : Pass :=
  { (Pass.buO imports scNode).iter 1 with costOk := scCostOk, switch := "strength" }

end Millipede.Opt
