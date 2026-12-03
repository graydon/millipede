module

public import Millipede.Meta.Sem
public import Millipede.Core.Program
public import Millipede.Core.DenoteWf
public import Std.Tactic.Do
public import Std.WP

@[expose] public section

/-!
# Contracts and invariants on the library side

This module proves once the facts that `mp def … ensures` and `mp program … invariant` cite, and
it does not import `Lean`.
- `World.callM_spec` and `World.askM_spec` give an extern call in a normal form to `vcgen`. They
  say that the postcondition holds of the call's answer and the next world.
- `Spec.run_of_triple` and `Spec.runM_of_triple` turn a triple of a pure or effectful normal form
  into a fact about its value, which is the generated `f.post`, and `Spec.triple_of_run` turns it
  back.
- `Program.safe_of_inv` is the reactor induction. An invariant established by `init` and kept by
  `step`, under which both are safe, gives `p.Safe` and the invariant after every step.
-/

namespace Millipede

open Std.WP

set_option experimental.vcgen true

theorem World.callM_eq (ω : Oracle) (c : Call) (nr : Bool) :
    World.callM ω c nr = (modifyGet fun w => w.call ω c nr : StateM World UInt64) := rfl

/-- An extern call, whose postcondition holds of its answer and the next world. -/
@[spec] theorem World.callM_spec (oracle : Oracle) (c : Call) (nr : Bool) (Q : UInt64 → World → Prop) :
    ⦃fun w => Q (w.call oracle c nr).1 (w.call oracle c nr).2⦄ World.callM oracle c nr ⦃Q⦄ := by
  rw [World.callM_eq]; vcgen

theorem World.askM_eq (ω : Oracle) (c : Call) (nr : Bool) :
    World.askM ω c nr = (modifyGet fun w => w.ask ω c nr : StateM World Reply) := rfl

/-- An extern call writing a buffer, whose postcondition holds of the reply and the next world. -/
@[spec] theorem World.askM_spec (oracle : Oracle) (c : Call) (nr : Bool) (Q : Reply → World → Prop) :
    ⦃fun w => Q (w.ask oracle c nr).1 (w.ask oracle c nr).2⦄ World.askM oracle c nr ⦃Q⦄ := by
  rw [World.askM_eq]; vcgen

/-- A loop of the normal form over `upto n` is `Spec.forIn_list` at `List.range n`, so its
invariants and their goals are those of a loop over `List.range n`. -/
@[spec] theorem Spec.forIn_upto.{u, v, uₚ, uₑ} {β : Type u} {m : Type u → Type v}
    {Pred : Type uₚ} {EPred : Type uₑ} [Monad m] [Assertion Pred] [Assertion EPred]
    [WPMonad m Pred EPred] {n : Nat} {init : β} {f : Nat → β → m (ForInStep β)}
    (inv : Invariant Nat β Pred) {epost : EPred}
    (step : ∀ pref cur suff (_h : List.range n = pref ++ cur :: suff) b,
      Triple (f cur b) (inv pref (cur :: suff) b)
        (fun r => match r with
          | .yield b' => inv (pref ++ [cur]) suff b'
          | .done b' => inv (List.range n) [] b')
        epost) :
    Triple (forIn (upto n) init f) (inv [] (List.range n) init)
      (fun b => inv (List.range n) [] b) epost :=
  Spec.forIn_list inv step

/-- A fact about the value of a pure program, as a triple. -/
theorem Spec.triple_of_run {α : Type} {P : Prop} {x : Id α} {Q : α → Prop} (h : P → Q x.run) :
    ⦃P⦄ x ⦃Q⦄ :=
  Triple.iff.mpr h

/-- A triple of a pure program, as a fact about its value. -/
theorem Spec.run_of_triple {α : Type} {P : Prop} {x : Id α} {Q : α → Prop} (h : ⦃P⦄ x ⦃Q⦄)
    (hp : P) : Q x.run :=
  Id.of_run_eq_wp rfl Q (Triple.iff.mp h hp)

/-- A triple of an effectful program whose assertions ignore the world, as a fact about its
value from any world. -/
theorem Spec.runM_of_triple {α : Type} {P : Prop} {x : StateM World α} {Q : α → Prop}
    (h : ⦃fun _ => P⦄ x ⦃fun r _ => Q r⦄) (hp : P) (w : World) : Q (x.run w).1 :=
  StateM.of_run_eq_wp rfl (fun p => Q p.1) ((Triple.iff.mp h) w hp)

/-! ## Contracts about events

An event contract of an effectful function is a relation `E r h evs e` between its result `r`
(with the final values of its `&mut` parameters), the history `h` before the call, the events
`evs` the call appends, and whether it ends halted, `e`. Its triple holds for every
postcondition `Q`: from a live world `w`, `Q` holds of the result and the world
`⟨w.events ++ evs, e⟩` for some `evs` and `e` related by `E`. -/

/-- The precondition of an event contract `E` under the `requires` `P`, for the postcondition
`Q`. `mp def` states `f.spec` with this unfolded, so that `vcgen` sees the conjunction. -/
abbrev Spec.EventPre {α : Type} (P : Prop) (E : α → List Event → List Event → Bool → Prop)
    (Q : α → World → Prop) (w : World) : Prop :=
  P ∧ w.halted = false ∧ ∀ r evs e, E r w.events evs e → Q r ⟨w.events ++ evs, e⟩

/-- The precondition of the generated `f.spec` of an event contract. From a live world it is
`Spec.EventPre`. From a halted world a run changes nothing (`Exp.denote_halted`), so `Q` must
hold of every result and the same world. A caller's `vcgen` uses the second part for the code
after a callee that may exit. -/
abbrev Spec.EventPreH {α : Type} (P : Prop) (E : α → List Event → List Event → Bool → Prop)
    (Q : α → World → Prop) (w : World) : Prop :=
  (w.halted = false → P ∧ ∀ r evs e, E r w.events evs e → Q r ⟨w.events ++ evs, e⟩) ∧
    (w.halted = true → ∀ r, Q r w)

/-- An event contract from live worlds extends to every world, for a program that changes
nothing from a halted world. -/
theorem Spec.eventSpecH {α : Type} {P : Prop} {x : StateM World α}
    (E : α → List Event → List Event → Bool → Prop)
    (hl : ∀ Q : α → World → Prop, ⦃Spec.EventPre P E Q⦄ x ⦃Q⦄)
    (hh : ∀ w : World, w.halted = true → (x.run w).2 = w)
    (Q : α → World → Prop) : ⦃Spec.EventPreH P E Q⦄ x ⦃Q⦄ := by
  refine Triple.iff.mpr fun w ⟨hlive, hhalt⟩ => ?_
  cases hw : w.halted
  · obtain ⟨hp, hq⟩ := hlive hw
    exact Triple.iff.mp (hl Q) w ⟨hp, hw, hq⟩
  · show Q (x.run w).1 (x.run w).2
    rw [hh w hw]; exact hhalt hw _

/-- The precondition of the generated `f.spec` of an event contract whose `ensures` has conjuncts
`S` that name no events. From a live world it is `Spec.EventPre`. From a halted world the world
stays, and the result satisfies `S` when the `requires` held, so a caller can carry a fact about
its state, such as a root invariant, past a callee that may have exited. -/
abbrev Spec.EventPreS {α : Type} (P : Prop) (E : α → List Event → List Event → Bool → Prop)
    (S : α → Prop) (Q : α → World → Prop) (w : World) : Prop :=
  (w.halted = false → P ∧ ∀ r evs e, E r w.events evs e → Q r ⟨w.events ++ evs, e⟩) ∧
    (w.halted = true → ∀ r, (P → S r) → Q r w)

/-- An event contract from live worlds, with the conjuncts `S` proved from halted worlds, extends
to every world, for a program that changes nothing from a halted world. -/
theorem Spec.eventSpecS {α : Type} {P : Prop} {x : StateM World α}
    (E : α → List Event → List Event → Bool → Prop) (S : α → Prop)
    (hl : ∀ Q : α → World → Prop, ⦃Spec.EventPre P E Q⦄ x ⦃Q⦄)
    (hh : ∀ w : World, w.halted = true → (x.run w).2 = w)
    (hs : ⦃fun w => P ∧ w.halted = true⦄ x ⦃fun r _ => S r⦄)
    (Q : α → World → Prop) : ⦃Spec.EventPreS P E S Q⦄ x ⦃Q⦄ := by
  refine Triple.iff.mpr fun w ⟨hlive, hhalt⟩ => ?_
  cases hw : w.halted
  · obtain ⟨hp, hq⟩ := hlive hw
    exact Triple.iff.mp (hl Q) w ⟨hp, hw, hq⟩
  · show Q (x.run w).1 (x.run w).2
    have hS : P → S (x.run w).1 := fun hp =>
      StateM.of_run_eq_wp rfl (fun p => S p.1) ((Triple.iff.mp hs) w ⟨hp, hw⟩)
    rw [hh w hw]; exact hhalt hw _ hS

/-- An event contract from every world, with a part that holds from halted worlds, holds from
live worlds. -/
theorem Spec.eventSpecS_live {α : Type} {P : Prop} {x : StateM World α}
    (E : α → List Event → List Event → Bool → Prop) (S : α → Prop)
    (hs : ∀ Q : α → World → Prop, ⦃Spec.EventPreS P E S Q⦄ x ⦃Q⦄)
    (Q : α → World → Prop) : ⦃Spec.EventPre P E Q⦄ x ⦃Q⦄ :=
  Triple.iff.mpr fun w ⟨hp, hl, hq⟩ =>
    Triple.iff.mp (hs Q) w ⟨fun _ => ⟨hp, hq⟩, fun h => by simp [hl] at h⟩

/-- An event contract from every world holds from live worlds. -/
theorem Spec.eventSpec_live {α : Type} {P : Prop} {x : StateM World α}
    (E : α → List Event → List Event → Bool → Prop)
    (hs : ∀ Q : α → World → Prop, ⦃Spec.EventPreH P E Q⦄ x ⦃Q⦄)
    (Q : α → World → Prop) : ⦃Spec.EventPre P E Q⦄ x ⦃Q⦄ :=
  Triple.iff.mpr fun w ⟨hp, hl, hq⟩ =>
    Triple.iff.mp (hs Q) w ⟨fun _ => ⟨hp, hq⟩, fun h => by simp [hl] at h⟩

/-- An event contract as a fact about the run from a live world with the history `h`: the final
world extends `h` by some events `evs`, and `E` relates them to the result. -/
theorem Spec.runE_of_triple {α : Type} {P : Prop} {x : StateM World α}
    (E : α → List Event → List Event → Bool → Prop)
    (hs : ∀ Q : α → World → Prop, ⦃Spec.EventPre P E Q⦄ x ⦃Q⦄) (hp : P) (h : List Event) :
    ∃ evs, (x.run ⟨h, false⟩).2.events = h ++ evs ∧
      E (x.run ⟨h, false⟩).1 h evs (x.run ⟨h, false⟩).2.halted :=
  StateM.of_run_eq_wp rfl (fun (p : α × World) => ∃ evs, p.2.events = h ++ evs ∧ E p.1 h evs p.2.halted)
    ((Triple.iff.mp (hs fun r w => ∃ evs, w.events = h ++ evs ∧ E r h evs w.halted))
      ⟨h, false⟩ ⟨hp, rfl, fun _ evs _ he => ⟨evs, rfl, he⟩⟩)

/-- An event contract from a triple about the run from the live world with history `h`, for every
`h`. A proof in this form has the history before the call in scope, so a loop invariant can state
the events so far, as `w = ⟨h ++ evs, false⟩`. The tactic `mp_history` applies it. -/
theorem Spec.eventSpec_of_hist {α : Type} {P : Prop} {x : StateM World α}
    (E : α → List Event → List Event → Bool → Prop)
    (hs : ∀ h, P → ⦃fun w => w = ⟨h, false⟩⦄ x
      ⦃fun r w => ∃ evs, w.events = h ++ evs ∧ E r h evs w.halted⦄)
    (Q : α → World → Prop) : ⦃Spec.EventPre P E Q⦄ x ⦃Q⦄ := by
  refine Triple.iff.mpr fun ⟨h, e⟩ ⟨hp, hl, hq⟩ => ?_
  simp only at hl; subst hl
  obtain ⟨evs, he, hE⟩ := StateM.of_run_eq_wp rfl
    (fun p : α × World => ∃ evs, p.2.events = h ++ evs ∧ E p.1 h evs p.2.halted)
    ((Triple.iff.mp (hs h hp)) ⟨h, false⟩ rfl)
  have hQ := hq _ _ _ hE
  show Q (x.run ⟨h, false⟩).1 (x.run ⟨h, false⟩).2
  revert he hQ; generalize (x.run ⟨h, false⟩).2 = w'; rcases w' with ⟨h', e'⟩
  intro he; simp only at he; subst he; exact id

/-- The length `i + 1 - i` of a slice `a[i..i+1]` of one cell. -/
theorem UInt64.ofNat_add_one_sub (k : Nat) : UInt64.ofNat k + 1 - UInt64.ofNat k = 1 := by
  rw [UInt64.add_comm, UInt64.add_sub_cancel]

/-- A slice of one cell. -/
theorem vrange_one {α : Type} {n : Nat} (a : Vector α n) (k : Nat) (hk : k < n) :
    vrange a k 1 = [a[k]] := by
  simp [vrange, List.take_one, hk]

/-- The bytes an extern delivers into its output buffer appear in a normal form as `List.headD`
unfolded to its `match`; `simp` turns that back into the simp normal form of `List.headD`, in which
lemmas about the delivered bytes are stated. -/
@[simp] theorem headD_match {α : Type} (l : List α) (d : α) :
    List.getLastD.match_1 (fun _ _ => α) l d (fun f => f) (fun a _ _ => a) = l.head?.getD d := by
  cases l <;> rfl

/-- An extern call from a live world, as `World.call` computes it. `simp` uses these on the
worlds that a proof of an event contract builds, whose `halted` field is a literal. -/
@[simp] theorem World.call_mk_live (oracle : Oracle) (c : Call) (h : List Event) :
    (World.mk h false).call oracle c false =
      (c.value (oracle.answer h c), ⟨h ++ [c.event (oracle.answer h c)], false⟩) := rfl

@[simp] theorem World.call_mk_exit (oracle : Oracle) (c : Call) (h : List Event) :
    (World.mk h false).call oracle c true = (0, ⟨h ++ [c.event ⟨0, [], 0⟩], true⟩) := rfl

@[simp] theorem World.ask_mk_live (oracle : Oracle) (c : Call) (h : List Event) :
    (World.mk h false).ask oracle c false = (oracle.answer h c, ⟨h ++ [c.event (oracle.answer h c)], false⟩) := rfl

/-- The reactor induction, proved once for every program. An invariant `I` of the root that holds
after `init` and that `step` keeps, with both safe under it, gives `p.Safe` and `I` after every
step, for every oracle. -/
theorem Program.safe_of_inv (p : Program) (I : p.State.carrier → Prop)
    (hi : ∀ oracle, p.init.safe oracle .nil .nil World.init ∧ I (p.init.denote oracle .nil .nil World.init).1)
    (hs : ∀ oracle r w, I r →
      p.step.safe oracle .nil (.cons r .nil) w ∧ I (p.step.denote oracle .nil (.cons r .nil) w).1) :
    p.Safe ∧ ∀ oracle n, I (p.run oracle n).root := by
  have inv : ∀ oracle n, I (p.run oracle n).root := fun oracle n => by
    induction n with
    | zero => exact (hi oracle).2
    | succ n ih => exact (hs oracle _ _ ih).2
  exact ⟨fun oracle => ⟨(hi oracle).1, fun n => (hs oracle _ _ (inv oracle n)).1⟩, inv⟩

/-- The reactor induction for obligations in which callees assume well-formed arguments. When
`init` and `step` satisfy `Exp.WfOk`, every root is well formed, so `step` need only be safe on a
well-formed root that satisfies `I`. -/
theorem Program.safe_of_invWf (p : Program) (hi0 : p.init.WfOk) (hs0 : p.step.WfOk)
    (I : p.State.carrier → Prop)
    (hi : ∀ oracle, p.init.safeWf oracle .nil .nil World.init ∧ I (p.init.denote oracle .nil .nil World.init).1)
    (hs : ∀ oracle r w, Data.wf r → I r →
      p.step.safeWf oracle .nil (.cons r .nil) w ∧ I (p.step.denote oracle .nil (.cons r .nil) w).1) :
    p.Safe ∧ ∀ oracle n, I (p.run oracle n).root := by
  have h := p.safe_of_inv (fun r => Data.wf r ∧ I r)
    (fun oracle =>
      have h0 := Exp.safe_of_safeWf oracle FEnv.wfOut_nil _ hi0 .nil _ trivial (hi oracle).1
      ⟨h0, Exp.denote_wf oracle FEnv.wfOut_nil _ hi0 .nil _ trivial h0, (hi oracle).2⟩)
    (fun oracle r w hr =>
      have h1 := Exp.safe_of_safeWf oracle FEnv.wfOut_nil _ hs0 (.cons r .nil) _ ⟨hr.1, trivial⟩
        (hs oracle r w hr.1 hr.2).1
      ⟨h1, Exp.denote_wf oracle FEnv.wfOut_nil _ hs0 (.cons r .nil) _ ⟨hr.1, trivial⟩ h1, (hs oracle r w hr.1 hr.2).2⟩)
  exact ⟨h.1, fun oracle n => (h.2 oracle n).2⟩

/-! ## Well-formedness laws of the generic lenses and constructors

`mp program` proves `Exp.WfOk` of `init` and `step` by `simp` with these lemmas. -/

@[simp] theorem Lens.fst_wfLaw (a b : Ty) : (Lens.fst a b).WfLaw := by
  simp [Lens.WfLaw, Lens.fst]; grind

@[simp] theorem Lens.snd_wfLaw (a b : Ty) : (Lens.snd a b).WfLaw := by
  simp [Lens.WfLaw, Lens.snd]; grind

/-- A tuple of well-formed components is well formed. -/
theorem Flat.tupBuild_wf : (ts : List Ty) → (env : Env ts) → env.wf → Data.wf (Flat.tupBuild ts env)
  | [], .nil, _ => trivial
  | _ :: ts, .cons _ env, h => (Data.wf_pair _ _).2 ⟨h.1, Flat.tupBuild_wf ts env h.2⟩

/-- The tuple constructor, as `simp` leaves `Ctor.tupMk` unfolded, which `mp program` applies
with `exact`, since `simp` does not match its type. -/
theorem Ctor.tupBuild_wfLaw (ts : List Ty) (n : String) (k : CtorKind) l o :
    (Ctor.mk n k (Flat.tupBuild ts) l o : Ctor ts (.tup ts)).WfLaw :=
  fun env h => Flat.tupBuild_wf ts env h

@[simp] theorem Ctor.fill_wfLaw (t : Ty) (n : Nat) : (Ctor.fill t n).WfLaw := by
  intro env h
  match env, h with
  | .cons _ .nil, h => simpa [Ctor.fill, Data.wf_vector] using fun _ _ => h.1

theorem Env.elems_wf {t : Ty} : (n : Nat) → (env : Env (List.replicate n t)) → env.wf →
    ∀ x ∈ Env.elems n env, Data.wf x
  | 0, _, _ => by simp [Env.elems]
  | n + 1, .cons _ env, h => by
    have h' := (Env.wf_cons _ _).1 h
    simpa [Env.elems] using ⟨h'.1, Env.elems_wf n env h'.2⟩

@[simp] theorem Ctor.vec_wfLaw (t : Ty) (n : Nat) : (Ctor.vec t n).WfLaw := by
  intro env h
  refine (Data.wf_vector _).2 fun i hi => Env.elems_wf n env h _ ?_
  simp [Ctor.vec]

@[simp] theorem Ctor.slotsEmpty_wfLaw (t : Ty) (n : Nat) : (Ctor.slotsEmpty t n).WfLaw := by
  intro _ _
  exact (Data.wf_slots (Slots.empty n : Slots t.carrier n)).2 (by simp [Slots.empty])

@[simp] theorem Ctor.pairMk_wfLaw (a b : Ty) : (Ctor.pairMk a b).WfLaw := fun env h =>
  match env, h with
  | .cons _ (.cons _ .nil), h => (Data.wf_pair _ _).2 ⟨h.1, h.2.1⟩

@[simp] theorem Ctor.pair2Mk_wfLaw (u t : Ty) : (Ctor.pair2Mk u t).WfLaw := fun env h =>
  match env, h with
  | .cons _ (.cons _ (.cons _ .nil)), h =>
    (Data.wf_pair _ _).2 ⟨h.1, (Data.wf_pair _ _).2 ⟨h.2.1, h.2.2.1⟩⟩

/-- The clause of `Exp.WfOk` for a call whose `requires` starts with well-formed arguments, after
`simp` has taken the `requires` apart into one hypothesis. -/
@[simp] theorem Env.forall_wf_imp {varTypes : List Ty} (p : Env varTypes → Prop) :
    (∀ env : Env varTypes, env.wf → p env → env.wf) = True := eq_true fun _ h _ => h

/-- The clause of `Exp.WfOk` for a call, after `simp` has taken the `requires` apart into two
hypotheses. -/
@[simp] theorem Env.forall_wf_imp₂ {varTypes : List Ty} (p q : Env varTypes → Prop) :
    (∀ env : Env varTypes, env.wf → p env → q env → env.wf) = True := eq_true fun _ h _ _ => h

end Millipede
