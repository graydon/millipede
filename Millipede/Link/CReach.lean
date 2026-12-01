module

public import Millipede.Link.CEnv

@[expose] public section

/-!
# The states that a run with C calls reaches

A run of `CStep` answers each C call by the C code, so the world of a state it reaches holds the C
code's own events where Lin's run holds the call's one event. Such a state is still a state of a
Lin run in every other part, under an oracle that answers each call of that run as the run's step
was answered. Lin's step does not look at the world beyond its halted flag and the oracle's answer
at the current events, so a reached state takes a Lin step whenever the Lin program never gets
stuck, which the driver of the machine's run needs from every state it reaches.

## Theorem map

- `cReach_progress` says that a running state that a run of `CStep` reaches takes a Lin step under
  every oracle, when Lin's run of the program never gets stuck under any oracle, and
  `cReach_progress_of` gives that hypothesis for a compiled program. It rests on `cReach_linLike`,
  that a reached state is a Lin-reachable state up to its world and clock, and on
  `step_some_oracle`, that whether Lin steps does not depend on the oracle.
- `cReach_linLike` rests on `linLike_step`, which re-answers the last call of the Lin run by
  changing the oracle only at histories at least as long as the run's events, and on
  `run_oracle_agree`, that a Lin run is the same under an oracle that agrees at every shorter
  history.
-/

namespace Millipede.Comp.X64

/-- Whether Lin takes a step from a state does not depend on the oracle, because an extern call
always returns some reply. -/
theorem step_some_oracle {costModel : CostModel} {D : UInt64} {P : Lin.Prog} {oracle : Oracle}
    (oracle' : Oracle) {s s' : Lin.State} (h : Lin.step costModel D P oracle s = some s') :
    ∃ s'', Lin.step costModel D P oracle' s = some s'' := by
  by_cases hx : ExtAt P s
  · obtain ⟨hw, fn, hfn, sym, nr, x, args, n, hi⟩ := hx
    simp only [Lin.step, hw, hfn, hi, Bool.false_eq_true, ite_false] at h ⊢
    split at h
    · rename_i hm; simp only [hm, ite_true, Lin.exec]; exact ⟨_, rfl⟩
    · cases h
  · have := step_swap (oracle' := oracle') (w := s.world) (cl := s.clock) rfl (fun h => absurd h hx) h
    exact ⟨_, by simpa using this⟩

/-- The events of a Lin state are a prefix of those of every state its run reaches. -/
theorem run_events_prefix {costModel : CostModel} {D : UInt64} {P : Lin.Prog} {oracle : Oracle} :
    ∀ (n : Nat) {s u : Lin.State}, (Lin.sem costModel D P).run oracle s n = some u →
      s.world.events <+: u.world.events
  | 0, s, u, h => by cases h; exact List.prefix_refl _
  | n + 1, s, u, h => by
    obtain ⟨s₁, hs, hr⟩ := Sem.run_succ_some h
    exact (Lin.step_mono costModel D P oracle s s₁ hs).1.trans (run_events_prefix n hr)

/-- A Lin run is the same under an oracle that answers as the run's oracle at every history
shorter than the events of the state it reaches, because each call of the run is answered at the
events before it, which the call itself extends. -/
theorem run_oracle_agree {costModel : CostModel} {D : UInt64} {P : Lin.Prog} {oracle oracle' : Oracle} :
    ∀ (n : Nat) {s u : Lin.State}, (Lin.sem costModel D P).run oracle s n = some u →
      (∀ h c, h.length < u.world.events.length → oracle'.answer h c = oracle.answer h c) →
      (Lin.sem costModel D P).run oracle' s n = some u
  | 0, _, _, h, _ => h
  | n + 1, s, u, h, ho => by
    obtain ⟨s₁, hs, hr⟩ := Sem.run_succ_some h
    have hpre := run_events_prefix n hr
    -- the first step is the same, as a call's events are shorter than the reached state's
    have hs' : Lin.step costModel D P oracle' s = some s₁ := by
      have := step_swap (oracle' := oracle') (w := s.world) (cl := s.clock) rfl (fun hx c => by
        obtain ⟨e, he⟩ := step_ext_events hx hs
        have := hpre.length_le
        rw [he] at this; simp at this
        exact ho _ c (by omega)) hs
      have hm := Lin.step_mono costModel D P oracle s s₁ hs
      obtain ⟨t, ht⟩ := hm.1
      simp only [← ht, List.drop_left] at this
      rw [show s.clock + (s₁.clock - s.clock) = s₁.clock by omega, ht] at this
      simpa using this
    show ((Lin.sem costModel D P).step oracle' s).bind _ = _
    simp only [Lin.sem] at hs' ⊢
    rw [hs']
    exact run_oracle_agree n hr ho

/-- Lin state `s` is a state of a Lin run of `P` from its start, up to its world's events and its
clock: under some oracle the run reaches a state that agrees with `s` in every other part. -/
def LinLike (costModel : CostModel) (D : UInt64) (P : Lin.Prog) (s : Lin.State) : Prop :=
  ∃ (oracle : Oracle) (n : Nat) (u : Lin.State), (Lin.sem costModel D P).run oracle P.init n = some u ∧
    u.world.halted = s.world.halted ∧ { u with world := s.world, clock := s.clock } = s

/-- A Lin step from a state like a Lin-reachable one, under any oracle, reaches a state like a
Lin-reachable one with any world of the step's halted flag and any clock. The Lin run is extended
by re-answering the step's call: the new oracle agrees with the run's below the run's events and
answers there as the step's oracle did. -/
theorem linLike_step {costModel : CostModel} {D : UInt64} {P : Lin.Prog} {oracle : Oracle}
    {s s₁ : Lin.State} (hl : LinLike costModel D P s) (hs : Lin.step costModel D P oracle s = some s₁)
    (w : World) (cl : Nat) (hw : w.halted = s₁.world.halted) :
    LinLike costModel D P { s₁ with world := w, clock := cl } := by
  obtain ⟨o₀, n, u, hu, hh, hsu⟩ := hl
  let o₁ : Oracle := ⟨fun h c => if h.length < u.world.events.length then o₀.answer h c
    else oracle.answer s.world.events c⟩
  -- the run to `u` is the same under `o₁`, and `u` steps as `s` does
  have hu' := run_oracle_agree (oracle' := o₁) n hu fun h c hl => by simp [o₁, hl]
  have hstep := step_swap (oracle' := o₁) (w := u.world) (cl := u.clock) hh
    (fun _ c => by simp [o₁]) hs
  have heq : ({ s with world := u.world, clock := u.clock } : Lin.State) = u := by rw [← hsu]
  rw [heq] at hstep
  obtain ⟨u₁, hstep', hu₁⟩ : ∃ u₁, Lin.step costModel D P o₁ u = some u₁ ∧ u₁ = _ := ⟨_, hstep, rfl⟩
  refine ⟨o₁, n + 1, u₁, ?_, ?_, ?_⟩
  · rw [Sem.run_add_of hu']; exact Sem.run_one (S := Lin.sem costModel D P) hstep'
  · rw [hu₁]; simpa using hw.symm
  · rw [hu₁]

/-- The states that runs of `CStep` reach from the start of `P`, under any oracle at each step. -/
inductive CReach (costModel : CostModel) (D : UInt64) (P : Lin.Prog) (fns : List CFn) :
    Lin.State → Prop where
  | init : CReach costModel D P fns P.init
  | step {oracle : Oracle} {s s' : Lin.State} : CReach costModel D P fns s →
      CStep costModel D P fns oracle s s' → CReach costModel D P fns s'

/-- A state that a run of `CStep` reaches is a Lin-reachable state up to its world and clock. -/
theorem cReach_linLike {costModel : CostModel} {D : UInt64} {P : Lin.Prog} {fns : List CFn}
    {s : Lin.State} (h : CReach costModel D P fns s) : LinLike costModel D P s := by
  induction h with
  | init => exact ⟨⟨fun _ _ => {result := 0}⟩, 0, _, rfl, rfl, rfl⟩
  | step _ hst ih =>
    cases hst with
    | lin _ hs => simpa using linLike_step ih hs _ _ rfl
    | cCall r es _ hat hk hs =>
      exact linLike_step ih hs _ _ (by obtain ⟨_, hw⟩ := step_cCall_world hat hk hs; rw [hw])

/-- A running state that a run of `CStep` reaches takes a Lin step under every oracle, when Lin's
run of `P` never gets stuck under any oracle. The state is a Lin-reachable state up to its world
(`cReach_linLike`), whose step carries over to the state's world and then to any oracle. -/
theorem cReach_progress {costModel : CostModel} {D : UInt64} {P : Lin.Prog} {fns : List CFn}
    (hns : ∀ oracle, (Lin.sem costModel D P).NeverStuck oracle P.init) {s : Lin.State}
    (h : CReach costModel D P fns s) (oracle : Oracle) :
    ∃ s', Lin.step costModel D P oracle s = some s' := by
  obtain ⟨o₀, n, u, hu, hh, hsu⟩ := cReach_linLike h
  obtain ⟨u', hu'⟩ := Option.isSome_iff_exists.mp (hns o₀ (n + 1))
  rw [Sem.run_add_of hu] at hu'
  obtain ⟨u₁, hs, hr⟩ := Sem.run_succ_some hu'
  cases hr
  have hs' : Lin.step costModel D P o₀ u = some _ := hs
  have := step_swap (s := u) (oracle' := ⟨fun _ c => o₀.answer u.world.events c⟩) (w := s.world)
    (cl := s.clock) hh.symm (fun _ _ => rfl) hs'
  rw [hsu] at this
  exact step_some_oracle oracle this

/-- `cReach_progress` for a compiled program: Lin's run of the locked program never gets stuck
under any oracle when its data region fits the address space. -/
theorem cReach_progress_of {p : Program} {fp : Flat.Prog} {k c : Nat} {P' : Lin.Prog}
    {fns : List CFn} (hm : Compile.checks p = true) (hl : Flat.lower p = .ok fp) (hs : p.Safe)
    (L : RegAlloc.Lock (Lin.linearize fp p.memBytes) P' k c) {costModel : CostModel} {D : UInt64}
    (hD : D.toNat + p.memBytes < UInt64.size) {s : Lin.State}
    (h : CReach costModel D P' fns s) (oracle : Oracle) :
    ∃ s', Lin.step costModel D P' oracle s = some s' := by
  have hH : Flat.MemHyp p := Flat.MemHyp.of_checks hl
    (by simp only [Compile.checks, Bool.and_eq_true] at hm; exact hm.2) (checks_lawful hm) hs
  exact cReach_progress (fun o => L.neverStuck costModel D o
    (Lin.lower_linearize_neverStuck p fp hl hH D hD o costModel)) h oracle

end Millipede.Comp.X64
