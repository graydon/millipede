module

public import Millipede.Analysis.Domain
public import Millipede.Core.LibMap

@[expose] public section

/-!
# Substitution of atoms for variables

A substitution `σ : Sub varTypes scopeTypes` maps each variable of `varTypes` to an atom of
`scopeTypes` where the variable is read, and to a variable of `scopeTypes` where a variable is
required, as at the root of a place or for a loop-carried variable. Either map may give `none`,
which means that the variable must not occur in that position. `e.subst σ` replaces every variable
of `e` and returns `none` on such an occurrence. Callee bodies are closed, so they are left as they
are, and a call by name keeps its callee.

Every rewrite of the Core passes that changes contexts uses this one operation. Dropping an unused
binder and propagating a constant into a binder's scope use `Sub.under`, and inlining a call
replaces the callee's parameters by the argument atoms with `Sub.args`.

`Exp.subst_denote` and `Exp.subst_safe` prove that the substituted term has the same denotation
and at most the same obligations. They need two conditions. `Sub.Rel` says that each variable's
image denotes, in the new environment, the variable's value in the old one, and `Sub.Inj` says
that a variable written through its image `x` is the only one whose image reads `x`, so the
relation survives every write. Costs, slots and stack are not proved unchanged, because the
passes check them when they are applied.

## Theorem map

`Exp.subst_denote` and `Exp.subst_safe` are the headline theorems. They are proved by
induction on the term, with the lemmas for atoms, places, arguments, extern arguments and carried
variables (`Atom.subst_denote`, `Place.subst_get`, `Place.subst_set` and their kin), and with
`Rel.lift` and `Inj.lift` under a binder and `Rel.set` after a write.
-/

namespace Millipede.Opt

open Millipede

/-- A substitution, which maps each variable of `varTypes` to an atom of `scopeTypes` where it is
read, and to a variable of `scopeTypes` where a variable is required, at the root of a place or for
a loop-carried variable. A map that gives `none` means that the variable must not occur there, and
where both maps give a result they agree. This is a mix: `atomOf` and `varOf` are data the passes
compute with, and `atomOf_var` is a proof. -/
structure Sub (varTypes scopeTypes : List Ty) where
  /-- the atom that replaces a variable where it is read -/
  atomOf : {t : Ty} → Mem t varTypes → Option (Atom scopeTypes t)
  /-- the variable that replaces a variable where a variable is required -/
  varOf : {t : Ty} → Mem t varTypes → Option (Mem t scopeTypes)
  /-- where `varOf` gives a variable, `atomOf` gives that variable as an atom -/
  atomOf_var : ∀ {t : Ty} (m : Mem t varTypes) (x : Mem t scopeTypes), varOf m = some x → atomOf m = some (.var x)

namespace Sub

variable {varTypes scopeTypes : List Ty}

/-- The substitution under a binder, which maps the new variable to itself and shifts the
others. -/
def lift (substMap : Sub varTypes scopeTypes) (s : Ty) : Sub (s :: varTypes) (s :: scopeTypes) where
  atomOf := fun {_} m => match m with
    | .here => some (.var .here)
    | .there m => (substMap.atomOf m).map Atom.shift
  varOf := fun {_} m => match m with
    | .here => some .here
    | .there m => (substMap.varOf m).map .there
  atomOf_var := fun m x h => by
    cases m with
    | here => cases h; rfl
    | there m =>
      simp only [Option.map_eq_some_iff] at h ⊢
      obtain ⟨y, hy, rfl⟩ := h
      exact ⟨_, substMap.atomOf_var m y hy, rfl⟩

/-- The variable a variable becomes where a variable is required. -/
abbrev mem (substMap : Sub varTypes scopeTypes) {t : Ty} (m : Mem t varTypes) : Option (Mem t scopeTypes) := substMap.varOf m

/-- `substMap` relates `env` to `env'` when each variable's image denotes its value. -/
def Rel (substMap : Sub varTypes scopeTypes) (env : Env varTypes) (env' : Env scopeTypes) : Prop :=
  ∀ {t : Ty} (m : Mem t varTypes) (a : Atom scopeTypes t), substMap.atomOf m = some a → a.denote env' = env.get m

/-- A variable written through its image `x` is the only one whose image reads `x`, so a write
through an image changes the images of exactly one source variable. -/
def Inj (substMap : Sub varTypes scopeTypes) : Prop :=
  ∀ {t u : Ty} (m₁ : Mem t varTypes) (m₂ : Mem u varTypes) (x : Mem t scopeTypes) (y : Mem u scopeTypes),
    substMap.varOf m₁ = some x → substMap.atomOf m₂ = some (.var y) → x.idx = y.idx → m₁.idx = m₂.idx

theorem Rel.get {substMap : Sub varTypes scopeTypes} {env : Env varTypes} {env' : Env scopeTypes} (h : substMap.Rel env env') {t : Ty}
    {m : Mem t varTypes} {x : Mem t scopeTypes} (hm : substMap.mem m = some x) : env'.get x = env.get m :=
  h m (.var x) (substMap.atomOf_var m x hm)

/-- A write through an image is the write through its source variable. -/
theorem Rel.set {substMap : Sub varTypes scopeTypes} (hσ : substMap.Inj) {env : Env varTypes} {env' : Env scopeTypes} (h : substMap.Rel env env')
    {t : Ty} {m : Mem t varTypes} {x : Mem t scopeTypes} (hm : substMap.mem m = some x) (v : t.carrier) :
    substMap.Rel (env.set m v) (env'.set x v) := by
  have hx := substMap.atomOf_var m x hm
  intro u m₂ a ha
  by_cases he : m₂.idx = m.idx
  · obtain ⟨rfl, hh⟩ := Mem.eq_of_idx m₂ m he
    cases hh; rw [hx] at ha; cases ha
    simp only [Atom.denote, Env.get_set_same]
  · rw [Env.get_set_ne _ _ _ _ he]
    cases a with
    | lit c => exact h m₂ _ ha
    | var y =>
      have hy : y.idx ≠ x.idx := fun e => he (hσ _ _ _ _ hm ha e.symm).symm
      simp only [Atom.denote]; rw [Env.get_set_ne _ _ _ _ hy]; exact h m₂ _ ha

theorem Rel.lift {substMap : Sub varTypes scopeTypes} {env : Env varTypes} {env' : Env scopeTypes} (h : substMap.Rel env env') {s : Ty}
    (v : s.carrier) : (substMap.lift s).Rel (.cons v env) (.cons v env') := by
  intro t m a ha
  cases m with
  | here => cases ha; rfl
  | there m =>
    simp only [Sub.lift, Option.map_eq_some_iff] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    cases b <;> simp only [Atom.shift, Atom.denote, Env.get] <;> exact h m _ hb

theorem Inj.lift {substMap : Sub varTypes scopeTypes} (h : substMap.Inj) (s : Ty) : (substMap.lift s).Inj := by
  intro t u m₁ m₂ x y h₁ h₂ he
  cases m₁ with
  | here =>
    cases h₁; cases m₂ with
    | here => rfl
    | there m₂ =>
      simp only [Sub.lift, Option.map_eq_some_iff] at h₂
      obtain ⟨b, -, hb⟩ := h₂
      cases b <;> simp only [Atom.shift, Atom.var.injEq, reduceCtorEq] at hb
      subst hb; simp [Mem.idx] at he
  | there m₁ =>
    simp only [Sub.lift, Option.map_eq_some_iff] at h₁
    obtain ⟨x', hx', rfl⟩ := h₁
    cases m₂ with
    | here => cases h₂; simp [Mem.idx] at he
    | there m₂ =>
      simp only [Sub.lift, Option.map_eq_some_iff] at h₂
      obtain ⟨b₂, hb₂, e₂⟩ := h₂
      cases b₂ <;> simp only [Atom.shift, Atom.var.injEq, reduceCtorEq] at e₂
      subst e₂
      simp only [Mem.idx, Nat.add_right_cancel_iff] at he ⊢
      exact h _ _ _ _ hx' hb₂ he

end Sub

/-! ## Applying a substitution -/

section
variable {varTypes scopeTypes : List Ty}

def _root_.Millipede.Atom.subst {t : Ty} (substMap : Sub varTypes scopeTypes) : Atom varTypes t → Option (Atom scopeTypes t)
  | .var m => substMap.atomOf m
  | .lit v => some (.lit v)

def _root_.Millipede.Args.subst (substMap : Sub varTypes scopeTypes) : {ps : List Ty} → Args varTypes ps → Option (Args scopeTypes ps)
  | _, .nil => some .nil
  | _, .cons a as => do some (.cons (← a.subst substMap) (← as.subst substMap))

def _root_.Millipede.Place.subst (substMap : Sub varTypes scopeTypes) : {t : Ty} → Place varTypes t → Option (Place scopeTypes t)
  | _, .var m => do some (.var (← substMap.mem m))
  | _, .field p l => do some (.field (← p.subst substMap) l)
  | _, .index (dflt := _) p i => do some (.index (← p.subst substMap) (← i.subst substMap))
  | _, .slot (dflt := _) p i => do some (.slot (← p.subst substMap) (← i.subst substMap))
  | _, .range p lo len => do some (.range (← p.subst substMap) (← lo.subst substMap) (← len.subst substMap))
  | _, .pair2 (dflt := _) p i j => do some (.pair2 (← p.subst substMap) (← i.subst substMap) (← j.subst substMap))
  | _, .rangeS m lo len => do some (.rangeS (← substMap.mem m) (← lo.subst substMap) (← len.subst substMap))
  | _, .pair2S (dflt := _) m i j => do some (.pair2S (← substMap.mem m) (← i.subst substMap) (← j.subst substMap))

/-- Substitution in a guard, which returns `none` if the substituted place is not checkable. It
always is, because `subst` keeps the selectors. -/
def _root_.Millipede.Guard.subst (substMap : Sub varTypes scopeTypes) : Guard varTypes → Option (Guard scopeTypes)
  | .valid p _ => do
    let p' ← p.subst substMap
    if hc : p'.checkable = true then some (.valid p' hc) else none

def _root_.Millipede.RArgs.subst (substMap : Sub varTypes scopeTypes) : {ps os : List Ty} → RArgs varTypes ps os →
    Option (RArgs scopeTypes ps os)
  | _, _, .nil => some .nil
  | _, _, .own a as => do some (.own (← a.subst substMap) (← as.subst substMap))
  | _, _, .shr p as => do some (.shr (← p.subst substMap) (← as.subst substMap))
  | _, _, .mut p as => do some (.mut (← p.subst substMap) (← as.subst substMap))

def _root_.Millipede.Buf.subst (substMap : Sub varTypes scopeTypes) : Buf varTypes → Option (Buf scopeTypes)
  | .const bs => some (.const bs)
  | .slice a lo len => do some (.slice (← a.subst substMap) (← lo.subst substMap) (← len.subst substMap))

def _root_.Millipede.EArgs.subst (substMap : Sub varTypes scopeTypes) : {ps : List ExtParam} → EArgs varTypes ps →
    Option (EArgs scopeTypes ps)
  | _, .nil => some .nil
  | _, .word a as => do some (.word (← a.subst substMap) (← as.subst substMap))
  | _, .bufIn b as => do some (.bufIn (← b.subst substMap) (← as.subst substMap))
  | _, .bufOut as => do some (.bufOut (← as.subst substMap))
  | _, .sliceOut a lo cap as =>
    do some (.sliceOut (← a.subst substMap) (← lo.subst substMap) (← cap.subst substMap) (← as.subst substMap))
  | _, .wordOut p as => do some (.wordOut (← p.subst substMap) (← as.subst substMap))

def _root_.Millipede.Carry.subst (substMap : Sub varTypes scopeTypes) : {ts : List Ty} → Carry varTypes ts → Option (Carry scopeTypes ts)
  | _, .nil => some .nil
  | _, .cons m cs => do some (.cons (← substMap.mem m) (← cs.subst substMap))

end

/-- Substitution in a term. It returns `none` when a variable that must not occur does, or when a
literal appears where a variable is required. -/
def _root_.Millipede.Exp.subst {fnSigs : List FSig} : {varTypes scopeTypes : List Ty} → {t : Ty} → Sub varTypes scopeTypes → Exp fnSigs varTypes t →
    Option (Exp fnSigs scopeTypes t)
  | _, _, _, substMap, .atom a => do some (.atom (← a.subst substMap))
  | _, _, _, substMap, .let_ (s := s) e₁ e₂ => do some (.let_ (← e₁.subst substMap) (← e₂.subst (substMap.lift s)))
  | _, _, _, substMap, .ite c e₁ e₂ => do some (.ite (← c.subst substMap) (← e₁.subst substMap) (← e₂.subst substMap))
  | _, _, _, substMap, .prim p args => do some (.prim p (← args.subst substMap))
  | _, _, _, substMap, .callB name body args => do some (.callB name body (← args.subst substMap))
  | _, _, _, substMap, .call m args => do some (.call m (← args.subst substMap))
  | _, _, _, substMap, .callRef (r := r) m args k => do some (.callRef m (← args.subst substMap) (← k.subst (substMap.lift r)))
  | _, _, _, substMap, .ok a => do some (.ok (← a.subst substMap))
  | _, _, _, substMap, .err a => do some (.err (← a.subst substMap))
  | _, _, _, substMap, .match_ (ε := ε) (α := α) s eE eO =>
    do some (.match_ (← s.subst substMap) (← eE.subst (substMap.lift ε)) (← eO.subst (substMap.lift α)))
  | _, _, _, substMap, .ext sig args => do some (.ext sig (← args.subst substMap))
  | _, _, _, substMap, .extMut sig args k => do some (.extMut sig (← args.subst substMap) (← k.subst (substMap.lift .u64)))
  | _, _, _, substMap, .mk c args => do some (.mk c (← args.subst substMap))
  | _, _, _, substMap, .read p => do some (.read (← p.subst substMap))
  | _, _, _, substMap, .assign p a k => do some (.assign (← p.subst substMap) (← a.subst substMap) (← k.subst substMap))
  | _, _, _, substMap, .case (p := pt) (q := qt) s sp eP eQ =>
    do some (.case (← s.subst substMap) sp (← eP.subst (substMap.lift pt)) (← eQ.subst (substMap.lift qt)))
  | _, _, _, substMap, .put p i a k => do some (.put (← p.subst substMap) (← i.subst substMap) (← a.subst substMap) (← k.subst substMap))
  | _, _, _, substMap, .take (t := t) (dflt := _) p i k =>
    do some (.take (← p.subst substMap) (← i.subst substMap) (← k.subst (substMap.lift t)))
  | _, _, _, substMap, .borrowShr (t := t) (u := u) p body k =>
    do some (.borrowShr (← p.subst substMap) (← body.subst (substMap.lift t)) (← k.subst (substMap.lift u)))
  | _, _, _, substMap, .borrowMut (t := t) (u := u) p body k =>
    do some (.borrowMut (← p.subst substMap) (← body.subst (substMap.lift t)) (← k.subst (substMap.lift u)))
  | _, _, _, substMap, .borrowMut2 (t := t) (u := u) p body k =>
    do some (.borrowMut2 (← p.subst substMap) (← body.subst ((substMap.lift t).lift t)) (← k.subst (substMap.lift u)))
  | _, _, _, substMap, .callRefB (r := r) name req body args k =>
    do some (.callRefB name req body (← args.subst substMap) (← k.subst (substMap.lift r)))
  | _, _, _, substMap, .guard g => do some (.guard (← g.subst substMap))
  | _, _, _, substMap, .loop (s := s) n cs init c body k =>
    do some (.loop n (← cs.subst substMap) (← init.subst substMap) (← c.subst ((substMap.lift s).lift .usize))
      (← body.subst ((substMap.lift s).lift .usize)) (← k.subst (substMap.lift s)))

/-! ## Soundness of the pieces -/

section
variable {varTypes scopeTypes : List Ty} {substMap : Sub varTypes scopeTypes} {env : Env varTypes} {env' : Env scopeTypes}

theorem _root_.Millipede.Atom.subst_denote {t : Ty} {a : Atom varTypes t} {a' : Atom scopeTypes t}
    (h : a.subst substMap = some a') (hr : substMap.Rel env env') : a'.denote env' = a.denote env := by
  cases a with
  | var m => exact hr m a' h
  | lit v => cases h; rfl

theorem _root_.Millipede.Args.subst_denote {ps : List Ty} {as : Args varTypes ps} {as' : Args scopeTypes ps}
    (h : as.subst substMap = some as') (hr : substMap.Rel env env') : as'.denote env' = as.denote env := by
  induction as with
  | nil => cases h; rfl
  | cons a as ih =>
    simp only [Args.subst, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a', ha, as'', has, rfl⟩ := h
    simp only [Args.denote, Atom.subst_denote ha hr, ih has]

theorem _root_.Millipede.Place.subst_get {t : Ty} {p : Place varTypes t} {p' : Place scopeTypes t}
    (h : p.subst substMap = some p') (hr : substMap.Rel env env') : p'.get env' = p.get env := by
  induction p <;>
    simp only [Place.subst, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h <;>
    grind [Place.get, Atom.subst_denote, Sub.Rel.get]

theorem _root_.Millipede.Place.subst_set (hσ : substMap.Inj) {t : Ty} {p : Place varTypes t} {p' : Place scopeTypes t}
    (h : p.subst substMap = some p') (hr : substMap.Rel env env') (v : t.carrier) :
    substMap.Rel (p.set env v) (p'.set env' v) := by
  induction p <;>
    simp only [Place.subst, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h <;>
    grind [Place.set, Place.subst_get, Atom.subst_denote, Sub.Rel.get, Sub.Rel.set]

theorem _root_.Millipede.Place.subst_ok {t : Ty} {p : Place varTypes t} {p' : Place scopeTypes t}
    (h : p.subst substMap = some p') (hr : substMap.Rel env env') : p'.ok env' ↔ p.ok env := by
  induction p <;>
    simp only [Place.subst, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h <;>
    grind [Place.ok, Place.subst_get, Atom.subst_denote, Sub.Rel.get]

theorem _root_.Millipede.Guard.subst_denote {g : Guard varTypes} {g' : Guard scopeTypes}
    (h : g.subst substMap = some g') (hr : substMap.Rel env env') : g'.denote env' = g.denote env := by
  cases g with
  | valid p hp =>
    simp only [Guard.subst, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨p', hp', h⟩ := h
    split at h
    · cases h; simp only [Guard.denote]
      exact Bool.eq_iff_iff.mpr (by rw [Place.check_iff, Place.check_iff]; exact Place.subst_ok hp' hr)
    · cases h

theorem _root_.Millipede.RArgs.subst_denote {ps os : List Ty} {as : RArgs varTypes ps os}
    {as' : RArgs scopeTypes ps os} (h : as.subst substMap = some as') (hr : substMap.Rel env env') :
    as'.denote env' = as.denote env := by
  induction as <;>
    simp only [RArgs.subst, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h <;>
    grind [RArgs.denote, Atom.subst_denote, Place.subst_get]

theorem _root_.Millipede.RArgs.subst_ok {ps os : List Ty} {as : RArgs varTypes ps os}
    {as' : RArgs scopeTypes ps os} (h : as.subst substMap = some as') (hr : substMap.Rel env env') :
    as'.ok env' ↔ as.ok env := by
  induction as <;>
    simp only [RArgs.subst, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h <;>
    grind [RArgs.ok, Place.subst_ok]

theorem _root_.Millipede.RArgs.subst_writeBack (hσ : substMap.Inj) {ps os : List Ty} {as : RArgs varTypes ps os}
    {as' : RArgs scopeTypes ps os} (h : as.subst substMap = some as') (hr : substMap.Rel env env')
    (vs : (Ty.tup os).carrier) : substMap.Rel (as.writeBack env vs) (as'.writeBack env' vs) := by
  induction as generalizing env env' <;>
    simp only [RArgs.subst, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h <;>
    grind [RArgs.writeBack, Place.subst_set]

theorem _root_.Millipede.Buf.subst_denote {b : Buf varTypes} {b' : Buf scopeTypes} (h : b.subst substMap = some b')
    (hr : substMap.Rel env env') : b'.denote env' = b.denote env := by
  cases b <;>
    simp only [Buf.subst, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h <;>
    grind [Buf.denote, Place.subst_get, Atom.subst_denote]

theorem _root_.Millipede.EArgs.subst_call {sig : ExtSig} {as : EArgs varTypes sig.params}
    {as' : EArgs scopeTypes sig.params} (h : as.subst substMap = some as') (hr : substMap.Rel env env') :
    sig.call as' env' = sig.call as env := by
  suffices ∀ {ps : List ExtParam} {as : EArgs varTypes ps} {as' : EArgs scopeTypes ps}, as.subst substMap = some as' →
      as'.words env' = as.words env ∧ as'.bytesIn env' = as.bytesIn env ∧
        as'.outCaps env' = as.outCaps env by
    obtain ⟨h1, h2, h3⟩ := this h; simp only [ExtSig.call, h1, h2, h3]
  intro ps as as' h
  induction as <;>
    simp only [EArgs.subst, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h <;>
    grind [EArgs.words, EArgs.bytesIn, EArgs.outCaps, Atom.subst_denote, Buf.subst_denote]

theorem _root_.Millipede.EArgs.subst_ok {ps : List ExtParam} {as : EArgs varTypes ps} {as' : EArgs scopeTypes ps}
    (h : as.subst substMap = some as') (hr : substMap.Rel env env') : as'.ok env' ↔ as.ok env := by
  induction as with
  | bufIn b as ih =>
    simp only [EArgs.subst, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨b', hb, as'', has, rfl⟩ := h
    cases b <;> simp only [Buf.subst, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at hb <;> grind [EArgs.ok, Place.subst_ok, Atom.subst_denote]
  | _ =>
    simp only [EArgs.subst, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h <;>
    grind [EArgs.ok, Place.subst_ok, Atom.subst_denote]

theorem _root_.Millipede.EArgs.subst_fill (hσ : substMap.Inj) {ps : List ExtParam} {as : EArgs varTypes ps}
    {as' : EArgs scopeTypes ps} (h : as.subst substMap = some as') (hr : substMap.Rel env env') {env₀ : Env varTypes}
    {env₀' : Env scopeTypes} (hr₀ : substMap.Rel env₀ env₀') (bss : List (List UInt8)) (hi : UInt64) :
    substMap.Rel (as.fill env env₀ bss hi) (as'.fill env' env₀' bss hi) := by
  induction as generalizing env₀ env₀' bss <;>
    simp only [EArgs.subst, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h <;>
    grind [EArgs.fill, Place.subst_set, Place.subst_get, Atom.subst_denote]

theorem _root_.Millipede.Carry.subst_get {ts : List Ty} {cs : Carry varTypes ts} {cs' : Carry scopeTypes ts}
    (h : cs.subst substMap = some cs') (hr : substMap.Rel env env') : cs'.get env' = cs.get env := by
  induction cs <;>
    simp only [Carry.subst, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h <;>
    grind [Carry.get, Sub.Rel.get]

theorem _root_.Millipede.Carry.subst_set (hσ : substMap.Inj) {ts : List Ty} {cs : Carry varTypes ts}
    {cs' : Carry scopeTypes ts} (h : cs.subst substMap = some cs') (hr : substMap.Rel env env')
    (vs : (Ty.tup ts).carrier) : substMap.Rel (cs.set env vs) (cs'.set env' vs) := by
  induction cs generalizing env env' <;>
    simp only [Carry.subst, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h <;>
    grind [Carry.set, Sub.Rel.set]

end

end Millipede.Opt

namespace Millipede.Opt

/-- Substitution preserves the denotation. -/
theorem _root_.Millipede.Exp.subst_denote {fnSigs : List FSig} {calleeSems : FEnv fnSigs} (oracle : Oracle) {varTypes : List Ty}
    {t : Ty} (e : Exp fnSigs varTypes t) :
    ∀ {scopeTypes : List Ty} (substMap : Sub varTypes scopeTypes) (e' : Exp fnSigs scopeTypes t), substMap.Inj → e.subst substMap = some e' →
      ∀ (env : Env varTypes) (env' : Env scopeTypes), substMap.Rel env env' → ∀ w,
        e'.denote oracle calleeSems env' w = e.denote oracle calleeSems env w := by
  induction e <;> intro scopeTypes substMap e' hσ h env env' hr w <;>
    simp only [Exp.subst, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  case atom => obtain ⟨a, ha, rfl⟩ := h; simp only [Exp.denote, Atom.subst_denote ha hr]
  case let_ ih₁ ih₂ =>
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    simp only [Exp.denote, ih₁ _ _ hσ ha _ _ hr]
    exact ih₂ _ _ (hσ.lift _) hb _ _ (hr.lift _) _
  case ite ih₁ ih₂ =>
    obtain ⟨c, hc, a, ha, b, hb, rfl⟩ := h
    simp only [Exp.denote, Atom.subst_denote hc hr, ih₁ _ _ hσ ha _ _ hr, ih₂ _ _ hσ hb _ _ hr]
  case prim => obtain ⟨a, ha, rfl⟩ := h; simp only [Exp.denote, Args.subst_denote ha hr]
  case call => obtain ⟨a, ha, rfl⟩ := h; simp only [Exp.denote, Args.subst_denote ha hr]
  case callRef ih =>
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    simp only [Exp.denote, RArgs.subst_denote ha hr]
    exact ih _ _ (hσ.lift _) hb _ _ (Sub.Rel.lift (RArgs.subst_writeBack hσ ha hr _) _) _
  case callB => obtain ⟨a, ha, rfl⟩ := h; simp only [Exp.denote, Args.subst_denote ha hr]
  case ok => obtain ⟨a, ha, rfl⟩ := h; simp only [Exp.denote, Atom.subst_denote ha hr]
  case err => obtain ⟨a, ha, rfl⟩ := h; simp only [Exp.denote, Atom.subst_denote ha hr]
  case match_ ih₁ ih₂ =>
    obtain ⟨c, hc, a, ha, b, hb, rfl⟩ := h
    simp only [Exp.denote, Atom.subst_denote hc hr]
    congr 1 <;> funext x
    · exact ih₁ _ _ (hσ.lift _) ha _ _ (hr.lift _) _
    · exact ih₂ _ _ (hσ.lift _) hb _ _ (hr.lift _) _
  case ext => obtain ⟨a, ha, rfl⟩ := h; simp only [Exp.denote, EArgs.subst_call ha hr]
  case extMut ih =>
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    simp only [Exp.denote, EArgs.subst_call ha hr]
    exact ih _ _ (hσ.lift _) hb _ _ (Sub.Rel.lift (EArgs.subst_fill hσ ha hr hr _ _) _) _
  case mk => obtain ⟨a, ha, rfl⟩ := h; simp only [Exp.denote, Args.subst_denote ha hr]
  case read => obtain ⟨a, ha, rfl⟩ := h; simp only [Exp.denote, Place.subst_get ha hr]
  case assign ih =>
    obtain ⟨p, hp, a, ha, k, hk, rfl⟩ := h
    simp only [Exp.denote, ← Atom.subst_denote ha hr]
    exact ih _ _ hσ hk _ _ (Place.subst_set hσ hp hr _) _
  case case ih₁ ih₂ =>
    obtain ⟨c, hc, a, ha, b, hb, rfl⟩ := h
    simp only [Exp.denote, Atom.subst_denote hc hr]
    congr 1 <;> funext x
    · exact ih₁ _ _ (hσ.lift _) ha _ _ (hr.lift _) _
    · exact ih₂ _ _ (hσ.lift _) hb _ _ (hr.lift _) _
  case put ih =>
    obtain ⟨p, hp, i, hi, a, ha, k, hk, rfl⟩ := h
    simp only [Exp.denote, ← Atom.subst_denote ha hr, ← Atom.subst_denote hi hr, ← Place.subst_get hp hr]
    exact ih _ _ hσ hk _ _ (Place.subst_set hσ hp hr _) _
  case take ih =>
    obtain ⟨p, hp, i, hi, k, hk, rfl⟩ := h
    simp only [Exp.denote, ← Atom.subst_denote hi hr, ← Place.subst_get hp hr]
    exact ih _ _ (hσ.lift _) hk _ _ (Sub.Rel.lift (Place.subst_set hσ hp hr _) _) _
  case borrowShr ih₁ ih₂ =>
    obtain ⟨p, hp, a, ha, b, hb, rfl⟩ := h
    simp only [Exp.denote, Place.subst_get hp hr, ih₁ _ _ (hσ.lift _) ha _ _ (hr.lift _)]
    exact ih₂ _ _ (hσ.lift _) hb _ _ (hr.lift _) _
  case borrowMut ih₁ ih₂ =>
    obtain ⟨p, hp, a, ha, b, hb, rfl⟩ := h
    simp only [Exp.denote, Place.subst_get hp hr, ih₁ _ _ (hσ.lift _) ha _ _ (hr.lift _)]
    exact ih₂ _ _ (hσ.lift _) hb _ _ (Sub.Rel.lift (Place.subst_set hσ hp hr _) _) _
  case borrowMut2 ih₁ ih₂ =>
    obtain ⟨p, hp, a, ha, b, hb, rfl⟩ := h
    simp only [Exp.denote, Place.subst_get hp hr, ih₁ _ _ (Sub.Inj.lift (hσ.lift _) _) ha _ _ (Sub.Rel.lift (hr.lift _) _)]
    exact ih₂ _ _ (hσ.lift _) hb _ _ (Sub.Rel.lift (Place.subst_set hσ hp hr _) _) _
  case callRefB ih₁ ih₂ =>
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    simp only [Exp.denote, RArgs.subst_denote ha hr]
    exact ih₂ _ _ (hσ.lift _) hb _ _ (Sub.Rel.lift (RArgs.subst_writeBack hσ ha hr _) _) _
  case guard => obtain ⟨a, ha, rfl⟩ := h; simp only [Exp.denote, Guard.subst_denote ha hr]
  case loop n cs₀ a₀ c₀ b₀ k₀ ihc ihb ihk =>
    obtain ⟨cs, hcs, a, ha, c, hc, b, hb, k, hk, rfl⟩ := h
    have hcf : (fun i (st : _ × _) w => c.denote oracle calleeSems (.cons i (.cons st.1 (cs.set env' st.2))) w) =
        (fun i st w => c₀.denote oracle calleeSems (.cons i (.cons st.1 (cs₀.set env st.2))) w) := by
      funext i st w
      exact ihc _ _ (Sub.Inj.lift (Sub.Inj.lift hσ _) _) hc _ _ (Sub.Rel.lift (Sub.Rel.lift (Carry.subst_set hσ hcs hr st.2) _) _) _
    have hbf : (fun i (st : _ × _) w => b.denote oracle calleeSems (.cons i (.cons st.1 (cs.set env' st.2))) w) =
        (fun i st w => b₀.denote oracle calleeSems (.cons i (.cons st.1 (cs₀.set env st.2))) w) := by
      funext i st w
      exact ihb _ _ (Sub.Inj.lift (Sub.Inj.lift hσ _) _) hb _ _ (Sub.Rel.lift (Sub.Rel.lift (Carry.subst_set hσ hcs hr st.2) _) _) _
    simp only [Exp.denote, hcf, hbf, Atom.subst_denote ha hr, Carry.subst_get hcs hr]
    exact ihk _ _ (hσ.lift _) hk _ _ (Sub.Rel.lift (Carry.subst_set hσ hcs hr _) _) _

end Millipede.Opt

namespace Millipede.Opt

/-- Substitution keeps the obligations. -/
theorem _root_.Millipede.Exp.subst_safe {fnSigs : List FSig} {calleeSems : FEnv fnSigs} (oracle : Oracle) {varTypes : List Ty}
    {t : Ty} (e : Exp fnSigs varTypes t) :
    ∀ {scopeTypes : List Ty} (substMap : Sub varTypes scopeTypes) (e' : Exp fnSigs scopeTypes t), substMap.Inj → e.subst substMap = some e' →
      ∀ (env : Env varTypes) (env' : Env scopeTypes), substMap.Rel env env' → ∀ w,
        e.safe oracle calleeSems env w → e'.safe oracle calleeSems env' w := by
  induction e <;> intro scopeTypes substMap e' hσ h env env' hr w hs <;>
    simp only [Exp.subst, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  case atom => obtain ⟨a, ha, rfl⟩ := h; trivial
  case let_ e₁ _ ih₁ ih₂ =>
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    simp only [Exp.safe, Exp.subst_denote oracle e₁ _ _ hσ ha _ _ hr] at hs ⊢
    exact ⟨ih₁ _ _ hσ ha _ _ hr _ hs.1, ih₂ _ _ (hσ.lift _) hb _ _ (hr.lift _) _ hs.2⟩
  case ite ih₁ ih₂ =>
    obtain ⟨c, hc, a, ha, b, hb, rfl⟩ := h
    simp only [Exp.safe, Atom.subst_denote hc hr] at hs ⊢
    exact ⟨fun h => ih₁ _ _ hσ ha _ _ hr _ (hs.1 h), fun h => ih₂ _ _ hσ hb _ _ hr _ (hs.2 h)⟩
  case prim => obtain ⟨a, ha, rfl⟩ := h; simpa only [Exp.safe, Args.subst_denote ha hr] using hs
  case call => obtain ⟨a, ha, rfl⟩ := h; simpa only [Exp.safe, Args.subst_denote ha hr] using hs
  case callRef ih =>
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    simp only [Exp.safe, RArgs.subst_denote ha hr] at hs ⊢
    exact ⟨(RArgs.subst_ok ha hr).2 hs.1, hs.2.1,
      ih _ _ (hσ.lift _) hb _ _ (Sub.Rel.lift (RArgs.subst_writeBack hσ ha hr _) _) _ hs.2.2⟩
  case callB => obtain ⟨a, ha, rfl⟩ := h; simpa only [Exp.safe, Args.subst_denote ha hr] using hs
  case ok => obtain ⟨a, ha, rfl⟩ := h; trivial
  case err => obtain ⟨a, ha, rfl⟩ := h; trivial
  case match_ ih₁ ih₂ =>
    obtain ⟨c, hc, a, ha, b, hb, rfl⟩ := h
    simp only [Exp.safe, Atom.subst_denote hc hr] at hs ⊢
    exact ⟨fun x hx => ih₁ _ _ (hσ.lift _) ha _ _ (hr.lift _) _ (hs.1 x hx),
      fun x hx => ih₂ _ _ (hσ.lift _) hb _ _ (hr.lift _) _ (hs.2 x hx)⟩
  case ext => obtain ⟨a, ha, rfl⟩ := h; exact (EArgs.subst_ok ha hr).2 hs
  case extMut ih =>
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    simp only [Exp.safe, EArgs.subst_call ha hr] at hs ⊢
    exact ⟨(EArgs.subst_ok ha hr).2 hs.1,
      ih _ _ (hσ.lift _) hb _ _ (Sub.Rel.lift (EArgs.subst_fill hσ ha hr hr _ _) _) _ hs.2⟩
  case mk => obtain ⟨a, ha, rfl⟩ := h; trivial
  case read => obtain ⟨a, ha, rfl⟩ := h; exact (Place.subst_ok ha hr).2 hs
  case assign ih =>
    obtain ⟨p, hp, a, ha, k, hk, rfl⟩ := h
    simp only [Exp.safe, ← Atom.subst_denote ha hr] at hs ⊢
    exact ⟨(Place.subst_ok hp hr).2 hs.1, ih _ _ hσ hk _ _ (Place.subst_set hσ hp hr _) _ hs.2⟩
  case case ih₁ ih₂ =>
    obtain ⟨c, hc, a, ha, b, hb, rfl⟩ := h
    simp only [Exp.safe, Atom.subst_denote hc hr] at hs ⊢
    exact ⟨fun x hx => ih₁ _ _ (hσ.lift _) ha _ _ (hr.lift _) _ (hs.1 x hx),
      fun x hx => ih₂ _ _ (hσ.lift _) hb _ _ (hr.lift _) _ (hs.2 x hx)⟩
  case put ih =>
    obtain ⟨p, hp, i, hi, a, ha, k, hk, rfl⟩ := h
    simp only [Exp.safe, ← Atom.subst_denote ha hr, ← Atom.subst_denote hi hr,
      ← Place.subst_get hp hr] at hs ⊢
    exact ⟨⟨(Place.subst_ok hp hr).2 hs.1.1, hs.1.2⟩,
      ih _ _ hσ hk _ _ (Place.subst_set hσ hp hr _) _ hs.2⟩
  case take ih =>
    obtain ⟨p, hp, i, hi, k, hk, rfl⟩ := h
    simp only [Exp.safe, ← Atom.subst_denote hi hr, ← Place.subst_get hp hr] at hs ⊢
    exact ⟨⟨(Place.subst_ok hp hr).2 hs.1.1, hs.1.2⟩,
      ih _ _ (hσ.lift _) hk _ _ (Sub.Rel.lift (Place.subst_set hσ hp hr _) _) _ hs.2⟩
  case borrowShr body₀ _ ih₁ ih₂ =>
    obtain ⟨p, hp, a, ha, b, hb, rfl⟩ := h
    simp only [Exp.safe, Place.subst_get hp hr,
      Exp.subst_denote oracle body₀ _ _ (hσ.lift _) ha _ _ (hr.lift _)] at hs ⊢
    exact ⟨(Place.subst_ok hp hr).2 hs.1, ih₁ _ _ (hσ.lift _) ha _ _ (hr.lift _) _ hs.2.1,
      ih₂ _ _ (hσ.lift _) hb _ _ (hr.lift _) _ hs.2.2⟩
  case borrowMut body₀ _ ih₁ ih₂ =>
    obtain ⟨p, hp, a, ha, b, hb, rfl⟩ := h
    simp only [Exp.safe, Place.subst_get hp hr,
      Exp.subst_denote oracle body₀ _ _ (hσ.lift _) ha _ _ (hr.lift _)] at hs ⊢
    exact ⟨(Place.subst_ok hp hr).2 hs.1, ih₁ _ _ (hσ.lift _) ha _ _ (hr.lift _) _ hs.2.1,
      ih₂ _ _ (hσ.lift _) hb _ _ (Sub.Rel.lift (Place.subst_set hσ hp hr _) _) _ hs.2.2⟩
  case borrowMut2 body₀ _ ih₁ ih₂ =>
    obtain ⟨p, hp, a, ha, b, hb, rfl⟩ := h
    simp only [Exp.safe, Place.subst_get hp hr,
      Exp.subst_denote oracle body₀ _ _ (Sub.Inj.lift (hσ.lift _) _) ha _ _ (Sub.Rel.lift (hr.lift _) _)] at hs ⊢
    exact ⟨(Place.subst_ok hp hr).2 hs.1, ih₁ _ _ (Sub.Inj.lift (hσ.lift _) _) ha _ _ (Sub.Rel.lift (hr.lift _) _) _ hs.2.1,
      ih₂ _ _ (hσ.lift _) hb _ _ (Sub.Rel.lift (Place.subst_set hσ hp hr _) _) _ hs.2.2⟩
  case callRefB ih₁ ih₂ =>
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    simp only [Exp.safe, RArgs.subst_denote ha hr] at hs ⊢
    exact ⟨(RArgs.subst_ok ha hr).2 hs.1, hs.2.1, hs.2.2.1,
      ih₂ _ _ (hσ.lift _) hb _ _ (Sub.Rel.lift (RArgs.subst_writeBack hσ ha hr _) _) _ hs.2.2.2⟩
  case guard => obtain ⟨a, ha, rfl⟩ := h; trivial
  case loop n cs₀ a₀ c₀ b₀ k₀ ihc ihb ihk =>
    obtain ⟨cs, hcs, a, ha, c, hc, b, hb, k, hk, rfl⟩ := h
    have hcf : (fun i (st : _ × _) w => c.denote oracle calleeSems (.cons i (.cons st.1 (cs.set env' st.2))) w) =
        (fun i st w => c₀.denote oracle calleeSems (.cons i (.cons st.1 (cs₀.set env st.2))) w) := by
      funext i st w; exact Exp.subst_denote oracle c₀ _ _ (Sub.Inj.lift (Sub.Inj.lift hσ _) _) hc _ _ (Sub.Rel.lift (Sub.Rel.lift (Carry.subst_set hσ hcs hr st.2) _) _) _
    have hbf : (fun i (st : _ × _) w => b.denote oracle calleeSems (.cons i (.cons st.1 (cs.set env' st.2))) w) =
        (fun i st w => b₀.denote oracle calleeSems (.cons i (.cons st.1 (cs₀.set env st.2))) w) := by
      funext i st w; exact Exp.subst_denote oracle b₀ _ _ (Sub.Inj.lift (Sub.Inj.lift hσ _) _) hb _ _ (Sub.Rel.lift (Sub.Rel.lift (Carry.subst_set hσ hcs hr st.2) _) _) _
    simp only [Exp.safe, hcf, hbf, Atom.subst_denote ha hr, Carry.subst_get hcs hr] at hs ⊢
    refine ⟨loopSafe_imp _ _ _ _ _ _ (fun i st w h => ?_) (fun i st w h => ?_) _ _ _ _ hs.1,
      ihk _ _ (hσ.lift _) hk _ _ (Sub.Rel.lift (Carry.subst_set hσ hcs hr _) _) _ hs.2⟩
    · exact ihc _ _ (Sub.Inj.lift (Sub.Inj.lift hσ _) _) hc _ _
        (Sub.Rel.lift (Sub.Rel.lift (Carry.subst_set hσ hcs hr st.2) _) _) _ h
    · exact ihb _ _ (Sub.Inj.lift (Sub.Inj.lift hσ _) _) hb _ _
        (Sub.Rel.lift (Sub.Rel.lift (Carry.subst_set hσ hcs hr st.2) _) _) _ h

end Millipede.Opt
