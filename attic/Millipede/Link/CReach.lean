module

public import Millipede.Link.CEnv

@[expose] public section

/-!
# The states that a run with C calls reaches

A run of `CStep` answers each C call by the C code, so the world of a state it reaches holds the C
code's own events where Lin's run holds the call's one event. Such a state is still a state of a
Lin run in every other part, under an oracle that answers each call of that run as the run's step
was answered. Lin's step does not look at the world beyond its halted flag and the oracle's answer
at the current events, so a reached state whose run keeps its live blocks apart takes a Lin step,
which the driver of the machine's run needs from every state it reaches.

## Theorem map

- `cReach_progress` says that a running state that a run of `CStep` of a compiled program reaches,
  with its live blocks apart all along, takes a Lin step under every oracle. It rests on
  `cReach_linLike`, that a reached state is a state of a Lin run whose blocks stay apart, up to
  its world and clock, on `linRun_step`, that such a Lin run takes its next step, and on
  `step_some_oracle`, that whether Lin steps does not depend on the oracle.
- `linRun_step` rests on `FwdSimOn.target_step`: the source drives the simulation of Flat by Lin
  for as long as the Lin states it reaches keep their blocks apart, and so drives it one step past
  them.
- `cReach_linLike` rests on `linLike_step`, which re-answers the last call of the Lin run by
  changing the oracle only at histories at least as long as the run's events, and on
  `run_oracle_agree`, that a Lin run is the same under an oracle that agrees at every shorter
  history.
-/

namespace Millipede.Comp.X64

/-- Whether Lin takes a step from a state does not depend on the oracle, because an extern call
always returns some reply. -/
theorem step_some_oracle {costModel : CostModel} {P : Lin.Prog} {oracle : Oracle}
    (oracle' : Oracle) {s s' : Lin.State} (h : Lin.step costModel P oracle s = some s') :
    ∃ s'', Lin.step costModel P oracle' s = some s'' := by
  by_cases hx : ExtAt P s
  · obtain ⟨hw, fn, hfn, sym, nr, x, args, n, hi⟩ := hx
    simp only [Lin.step, hw, hfn, hi, Bool.false_eq_true, ite_false] at h ⊢
    split at h
    · rename_i hm; simp only [hm, ite_true, Lin.exec]; exact ⟨_, rfl⟩
    · cases h
  · have := step_swap (oracle' := oracle') (w := s.world) (cl := s.clock) rfl (fun h => absurd h hx) h
    exact ⟨_, by simpa using this⟩

/-- The events of a Lin state are a prefix of those of every state its run reaches. -/
theorem run_events_prefix {costModel : CostModel} {P : Lin.Prog} {oracle : Oracle} :
    ∀ (n : Nat) {s u : Lin.State}, (Lin.sem costModel P).run oracle s n = some u →
      s.world.events <+: u.world.events
  | 0, s, u, h => by cases h; exact List.prefix_refl _
  | n + 1, s, u, h => by
    obtain ⟨s₁, hs, hr⟩ := Sem.run_succ_some h
    exact (Lin.step_mono costModel P oracle s s₁ hs).1.trans (run_events_prefix n hr)

/-- A Lin run is the same under an oracle that answers as the run's oracle at every history
shorter than the events of the state it reaches, because each call of the run is answered at the
events before it, which the call itself extends. -/
theorem run_oracle_agree {costModel : CostModel} {P : Lin.Prog} {oracle oracle' : Oracle} :
    ∀ (n : Nat) {s u : Lin.State}, (Lin.sem costModel P).run oracle s n = some u →
      (∀ h c, h.length < u.world.events.length → oracle'.answer h c = oracle.answer h c) →
      (Lin.sem costModel P).run oracle' s n = some u
  | 0, _, _, h, _ => h
  | n + 1, s, u, h, ho => by
    obtain ⟨s₁, hs, hr⟩ := Sem.run_succ_some h
    have hpre := run_events_prefix n hr
    -- the first step is the same, as a call's events are shorter than the reached state's
    have hs' : Lin.step costModel P oracle' s = some s₁ := by
      have := step_swap (oracle' := oracle') (w := s.world) (cl := s.clock) rfl (fun hx c => by
        obtain ⟨e, he⟩ := step_ext_events hx hs
        have := hpre.length_le
        rw [he] at this; simp at this
        exact ho _ c (by omega)) hs
      have hm := Lin.step_mono costModel P oracle s s₁ hs
      obtain ⟨t, ht⟩ := hm.1
      simp only [← ht, List.drop_left] at this
      rw [show s.clock + (s₁.clock - s.clock) = s₁.clock by omega, ht] at this
      simpa using this
    show ((Lin.sem costModel P).step oracle' s).bind _ = _
    simp only [Lin.sem] at hs' ⊢
    rw [hs']
    exact run_oracle_agree n hr ho

/-! ## Progress of a Lin run whose blocks stay apart -/

/-- A target run that keeps `PT` for its first `N + 1` states takes step `N + 1`, when the source
never gets stuck from a start related to the target's, a related target state of `PT` gives the
source state `Inv`, and `Good` holds of each source state reached with `Inv` all along. Induction
on the target position below `N + 1` and then on the index: a source step from a related state
either moves the target, which then has passed `N + 1` or reached a later position of `PT`, or
drops the index. -/
theorem FwdSimOn.target_step {S T : Sem} {oracle : Oracle} {Good Inv : S.State → Prop}
    {PT : T.State → Prop} (sim : FwdSimOn S T oracle Good) {i₀ : sim.Idx} {s₀ : S.State}
    {t₀ : T.State} (hInv : ∀ {i s t}, sim.R i s t → PT t → Inv s)
    (hGood : ∀ s, S.ReachOn Inv oracle s₀ s → Good s) (hns : S.NeverStuck oracle s₀)
    (h₀ : sim.R i₀ s₀ t₀) (N : Nat) (hPT : ∀ m t, m ≤ N → T.run oracle t₀ m = some t → PT t) :
    (T.run oracle t₀ (N + 1)).isSome := by
  -- a related pair at target position `m`, along a source run that kept `Inv`
  let Q : Nat → sim.Idx → Prop := fun m i => ∃ n s t, S.run oracle s₀ n = some s ∧
    (∀ m' u, m' ≤ n → S.run oracle s₀ m' = some u → Inv u) ∧ sim.R i s t ∧ T.run oracle t₀ m = some t
  suffices key : ∀ d m i, N + 1 - m = d → Q m i → (T.run oracle t₀ (N + 1)).isSome from
    key _ 0 i₀ rfl ⟨0, s₀, t₀, rfl, fun m u hm hu => by
      obtain rfl : m = 0 := by omega
      cases hu; exact hInv h₀ (hPT 0 t₀ (Nat.zero_le _) rfl), h₀, rfl⟩
  intro d
  induction d using Nat.strongRecOn with
  | ind d ihd =>
  intro m i hd hQ
  induction i using sim.wf.induction generalizing m with
  | h i ihi =>
  obtain ⟨n, s, t, hs, hreach, hR, ht⟩ := hQ
  by_cases hm : N + 1 ≤ m
  · exact Sem.run_isSome_of_le hm (by rw [ht]; rfl)
  -- the source steps from `s`, which is good
  obtain ⟨s', hs'⟩ := Option.isSome_iff_exists.mp (hns (n + 1))
  rw [Sem.run_add_of hs] at hs'
  obtain ⟨s₁, hst, hr⟩ := Sem.run_succ_some hs'
  cases hr
  obtain ⟨i', t', k, htk, hR', hlt, -⟩ := sim.step hR (hGood s ⟨n, hs, hreach⟩) hst
  have ht' : T.run oracle t₀ (m + k) = some t' := by rw [Sem.run_add_of ht]; exact htk
  by_cases hk : N + 1 ≤ m + k
  · exact Sem.run_isSome_of_le hk (by rw [ht']; rfl)
  -- the new pair is related at position `m + k ≤ N`, so `Inv` holds of the new source state
  have hQ' : Q (m + k) i' := by
    refine ⟨n + 1, s', t', by rw [Sem.run_add_of hs]; exact Sem.run_one hst,
      fun m' u hm' hu => ?_, hR', ht'⟩
    rcases Nat.lt_or_eq_of_le hm' with hm' | rfl
    · exact hreach m' u (by omega) hu
    · rw [Sem.run_add_of hs, Sem.run_one hst] at hu; cases hu
      exact hInv hR' (hPT _ _ (by omega) ht')
  by_cases hk0 : 0 < k
  · exact ihd _ (by omega) (m + k) i' rfl hQ'
  · obtain rfl : k = 0 := by omega
    rcases hlt with h | hlt
    · omega
    · exact ihi i' hlt m hd (by simpa using hQ')

/-- A Lin run of a compiled program from `start`, whose first `n + 1` states keep their live blocks
apart, takes its step `n + 1`. The source never gets stuck, and the relation of Flat to Lin
through linearization and the refinement `L` keeps the blocks, so `FwdSimOn.target_step` applies
with `lowerAccIn` giving the accesses inside live blocks that linearization's step needs. -/
theorem linRun_step {p : Program} {fp : Flat.Prog} {k c : Nat} {P' : Lin.Prog}
    (hlow : Flat.lower p = .ok fp) (hH : Flat.MemHyp p)
    (L : RegAlloc.Lock (Lin.linearize fp p.mainData) P' k c) (costModel : CostModel)
    (oracle : Oracle) {start : Millipede.Start} (hroot : start.root.size = p.mainData) (n : Nat)
    (hsep : ∀ m u, m ≤ n → (Lin.sem costModel P').run oracle (P'.init start) m = some u →
      u.blocks.Sep) :
    ((Lin.sem costModel P').run oracle (P'.init start) (n + 1)).isSome := by
  let sim := (Lin.linSimOn (Lin.linearize fp p.mainData) oracle costModel).comp (L.sim costModel oracle)
  have h₀ : sim.R ((L.init start).choose, Lin.measure (fp.init start)) (fp.init start) (P'.init start) :=
    ⟨_, ⟨rfl, Lin.rel_init fp p.mainData _⟩, (L.init start).choose_spec⟩
  exact FwdSimOn.target_step sim (Inv := fun s : Flat.State => s.blocks.Sep) (PT := fun u : Lin.State => u.blocks.Sep)
    (fun ⟨_, ⟨_, hrel⟩, hL⟩ h => by rw [← hrel.blocks, ← L.blocks hL]; exact h)
    (fun s h => Flat.lowerAccIn p fp hlow hH costModel oracle _ hroot s h)
    (fun n => by rw [Flat.run_eq]; rfl) h₀ n (fun m u hm hu => hsep m u hm hu)

/-! ## The states that runs with C calls reach -/

/-- Lin state `s` is a state of a Lin run of `P` from `start`, up to its world's events and its
clock, along which the live blocks stay apart: under some oracle the run reaches a state that
agrees with `s` in every other part, and every state of the run up to it keeps its blocks apart. -/
def LinLike (costModel : CostModel) (P : Lin.Prog) (start : Millipede.Start) (s : Lin.State) : Prop :=
  ∃ (oracle : Oracle) (n : Nat) (u : Lin.State), (Lin.sem costModel P).run oracle (P.init start) n = some u ∧
    (∀ m v, m ≤ n → (Lin.sem costModel P).run oracle (P.init start) m = some v → v.blocks.Sep) ∧
    u.world.halted = s.world.halted ∧ { u with world := s.world, clock := s.clock } = s

/-- A Lin step from a state like a Lin-reachable one, under any oracle, to a state whose blocks
are apart, reaches a state like a Lin-reachable one with any world of the step's halted flag and
any clock. The Lin run is extended by re-answering the step's call: the new oracle agrees with the
run's below the run's events and answers there as the step's oracle did. -/
theorem linLike_step {costModel : CostModel} {P : Lin.Prog} {start : Millipede.Start} {oracle : Oracle}
    {s s₁ : Lin.State} (hl : LinLike costModel P start s) (hs : Lin.step costModel P oracle s = some s₁)
    (hsep : s₁.blocks.Sep) (w : World) (cl : Nat) (hw : w.halted = s₁.world.halted) :
    LinLike costModel P start { s₁ with world := w, clock := cl } := by
  obtain ⟨o₀, n, u, hu, hsu₀, hh, hsu⟩ := hl
  let o₁ : Oracle := ⟨fun h c => if h.length < u.world.events.length then o₀.answer h c
    else oracle.answer s.world.events c⟩
  -- the run to `u` is the same under `o₁`, and `u` steps as `s` does
  have hagree : ∀ h c, h.length < u.world.events.length → o₁.answer h c = o₀.answer h c :=
    fun h c hl => by simp [o₁, hl]
  have hu' := run_oracle_agree (oracle' := o₁) n hu hagree
  have hstep := step_swap (oracle' := o₁) (w := u.world) (cl := u.clock) hh
    (fun _ c => by simp [o₁]) hs
  have heq : ({ s with world := u.world, clock := u.clock } : Lin.State) = u := by rw [← hsu]
  rw [heq] at hstep
  obtain ⟨u₁, hstep', hu₁⟩ : ∃ u₁, Lin.step costModel P o₁ u = some u₁ ∧ u₁ = _ := ⟨_, hstep, rfl⟩
  refine ⟨o₁, n + 1, u₁, ?_, fun m v hm hv => ?_, ?_, ?_⟩
  · rw [Sem.run_add_of hu']; exact Sem.run_one (S := Lin.sem costModel P) hstep'
  · rcases Nat.lt_or_eq_of_le hm with hm | rfl
    · -- an earlier state of the run under `o₁` is the one under `o₀`
      obtain ⟨v', hv'⟩ := Option.isSome_iff_exists.mp (Sem.run_isSome_of_le (Nat.le_of_lt_succ hm)
        (by rw [hu]; rfl) : ((Lin.sem costModel P).run o₀ (P.init start) m).isSome)
      have h2 := Sem.run_add_of hv' (n - m)
      rw [show m + (n - m) = n by omega, hu] at h2
      have := run_oracle_agree (oracle' := o₁) m hv' fun h c hl =>
        hagree h c (Nat.lt_of_lt_of_le hl (run_events_prefix (n - m) h2.symm).length_le)
      rw [this] at hv; cases hv
      exact hsu₀ m _ (by omega) hv'
    · rw [Sem.run_add_of hu', Sem.run_one (S := Lin.sem costModel P) hstep'] at hv
      cases hv; rw [hu₁]; exact hsep
  · rw [hu₁]; simpa using hw.symm
  · rw [hu₁]

/-- The states that runs of `CStep` reach from `start` of `P`, under any oracle at each step, along
which the live blocks stay apart. -/
inductive CReach (costModel : CostModel) (P : Lin.Prog) (fns : List CFn) (start : Millipede.Start) :
    Lin.State → Prop where
  | init : (P.init start).blocks.Sep → CReach costModel P fns start (P.init start)
  | step {oracle : Oracle} {s s' : Lin.State} : CReach costModel P fns start s →
      CStep costModel P fns oracle s s' → s'.blocks.Sep → CReach costModel P fns start s'

/-- A state that a run of `CStep` reaches is a Lin-reachable state up to its world and clock. -/
theorem cReach_linLike {costModel : CostModel} {P : Lin.Prog} {fns : List CFn} {start : Millipede.Start}
    {s : Lin.State} (h : CReach costModel P fns start s) : LinLike costModel P start s := by
  induction h with
  | init hs => exact ⟨⟨fun _ _ => {result := 0}⟩, 0, _, rfl,
      fun m v hm hv => by obtain rfl : m = 0 := by omega
                          cases hv; exact hs, rfl, rfl⟩
  | step _ hst hsep ih =>
    cases hst with
    | lin _ hs => simpa using linLike_step ih hs hsep _ _ rfl
    | cCall r es _ hat hk hs =>
      exact linLike_step ih hs hsep _ _ (by obtain ⟨_, hw⟩ := step_cCall_world hat hs; rw [hw])

/-- A running state that a run of `CStep` of a compiled program reaches, along which the live
blocks stay apart, takes a Lin step under every oracle. The state is a Lin-reachable state up to
its world (`cReach_linLike`), whose Lin run steps by `linRun_step`, and the step carries over to
the state's world and then to any oracle. -/
theorem cReach_progress {p : Program} {fp : Flat.Prog} {k c : Nat} {P' : Lin.Prog}
    {fns : List CFn} (hm : Compile.checks p = true) (hl : Flat.lower p = .ok fp) (hs : p.Safe)
    (L : RegAlloc.Lock (Lin.linearize fp p.mainData) P' k c) {costModel : CostModel}
    {start : Millipede.Start} (hroot : start.root.size = p.mainData) {s : Lin.State}
    (h : CReach costModel P' fns start s) (oracle : Oracle) :
    ∃ s', Lin.step costModel P' oracle s = some s' := by
  have hH : Flat.MemHyp p := Flat.MemHyp.of_checks hl
    (by simp only [Compile.checks, Bool.and_eq_true] at hm; exact hm.2) (checks_lawful hm) hs
  obtain ⟨o₀, n, u, hu, hsu₀, hh, hsu⟩ := cReach_linLike h
  obtain ⟨u', hu'⟩ := Option.isSome_iff_exists.mp (linRun_step hl hH L costModel o₀ hroot n hsu₀)
  rw [Sem.run_add_of hu] at hu'
  obtain ⟨u₁, hs, hr⟩ := Sem.run_succ_some hu'
  cases hr
  have hs' : Lin.step costModel P' o₀ u = some _ := hs
  have := step_swap (s := u) (oracle' := ⟨fun _ c => o₀.answer u.world.events c⟩) (w := s.world)
    (cl := s.clock) hh.symm (fun _ _ => rfl) hs'
  rw [hsu] at this
  exact step_some_oracle oracle this

end Millipede.Comp.X64
