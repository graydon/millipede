module

public import Millipede.Link.SrcLock
public import Millipede.Link.EntryTrace

@[expose] public section

/-!
# The passes keep the reactor-step boundaries of an open run

An open run of the entry module's view runs the source program when it reaches a reactor-step
boundary after each reactor step, with the source step's events and an advance of the open clock
within that step's bound. These marks are stated of the view before the passes, and this module
carries them through the identity operations, the branch pass, the entry copies and register
allocation to the allocated view. Each pass is an open refinement (`OSim`) under which a state
related to one at a boundary is at a boundary, so a run of the target that follows the source's
from one mark to the next reaches a boundary within the source's clock advance.

Theorem map:
- `OSim.marks`: an open refinement that keeps boundaries (`OSim.KeepsBoundary`) carries the marks
  of a run whose calls of imports meet their preconditions to the run of its target. The marks of
  the target are chosen one at a time by `seq_of_next`, each by `OSim.follow` from the previous one.
- `OSim.keep`: the same refinement with a progress index carries `ORuns`, the marks and trace with
  `OSim.forever`'s never-stuck run whose calls of imports meet their preconditions.
- `ORuns.of_prefix` and `ORuns.halted`: a quiet prefix that does not tick, and a halted world.
- `OSim.keepsBoundary_id`, `OSim.keepsBoundary_idOps`, `Branch.keepsBoundary`,
  `EntryCopy.keepsBoundary` and `Alloc.keepsBoundary`: each pass keeps boundaries, because it keeps
  the reactor loop's test `jz 1` at the related position and has no activation suspended when the
  source has none.
- `OSim.trace`: the same refinement carries `OTrace`, the bound of the run's events by the source
  program's, by `OSim.reachRel` and `CallsMeet.events`.
- `PassBoundary.chain`: the passes carry `ORuns` from the view before them to the allocated view.
- `ORuns.openRuns` and `ORuns.of_openRuns`: `ORuns` with a source program's events and step
  bounds is `OpenRuns` with the calls of imports on their preconditions.
-/

namespace Millipede.Comp.X64

open Lin (State Instr)
open Millipede.Flat (Frame Heap)
open Millipede.Mod

variable {costModel : CostModel}

/-- A sequence chosen one step at a time: when `inv 0 x₀` holds and each `x` with `inv k x` has a
successor `y` with `next k x y` and `inv (k + 1) y`, some sequence from `x₀` takes such a step at
every `k`. -/
theorem seq_of_next {α : Type} {inv : Nat → α → Prop} {next : Nat → α → α → Prop} {x₀ : α}
    (h₀ : inv 0 x₀) (h : ∀ k x, inv k x → ∃ y, next k x y ∧ inv (k + 1) y) :
    ∃ f : Nat → α, f 0 = x₀ ∧ ∀ k, inv k (f k) ∧ next k (f k) (f (k + 1)) := by
  let g : (k : Nat) → {x // inv k x} := fun k => Nat.rec (motive := fun k => {x // inv k x})
    ⟨x₀, h₀⟩ (fun k x => ⟨Classical.choose (h k x.1 x.2), (Classical.choose_spec (h k x.1 x.2)).2⟩) k
  exact ⟨fun k => (g k).1, rfl, fun k => ⟨(g k).2, (Classical.choose_spec (h k (g k).1 (g k).2)).1⟩⟩

/-- The open run of program `P` with the imports `I` from `s₁` reaches a reactor-step boundary at
each of the marks `μ (k + 1)`, with the events `events k`, after an advance of the open clock since
the mark `μ k` of at most `bound k` (proof-only). -/
def OMarks (costModel : CostModel) (P : Lin.Prog) (I : ImpMap) (oracle : Oracle) (s₁ : State)
    (events : Nat → List Event) (bound : Nat → Nat) : Prop :=
  ∃ μ : Nat → Nat, μ 0 = 0 ∧ ∀ k, μ k ≤ μ (k + 1) ∧
    ∃ s, (osem costModel P I).run oracle s₁ (μ (k + 1)) = some s ∧
      s.world.events = events k ∧ AtBoundary P s ∧
      (osem costModel P I).clockAt oracle s₁ (μ (k + 1)) ≤
        (osem costModel P I).clockAt oracle s₁ (μ k) + bound k

/-- The events of the open run of program `P` with the imports `I` from `s₁` after every number of
steps are a prefix of some `events m` (proof-only). -/
def OTrace (costModel : CostModel) (P : Lin.Prog) (I : ImpMap) (oracle : Oracle) (s₁ : State)
    (events : Nat → List Event) : Prop :=
  ∀ n, ∃ m, (osem costModel P I).traceAt oracle s₁ n <+: events m

/-- The open run of program `P` with the imports `I` from `s₁` never gets stuck, its calls of
imports meet their preconditions, it has the marks `OMarks`, and its events stay within `events`
(proof-only). -/
structure ORuns (costModel : CostModel) (P : Lin.Prog) (I : ImpMap) (oracle : Oracle) (s₁ : State)
    (events : Nat → List Event) (bound : Nat → Nat) : Prop where
  /-- every call of an import meets its precondition -/
  meet : CallsMeet costModel P I oracle s₁
  /-- the run is defined at every length -/
  run : ∀ k, ∃ s, (osem costModel P I).run oracle s₁ k = some s
  /-- the reactor-step boundaries -/
  marks : OMarks costModel P I oracle s₁ events bound
  /-- the events after every number of steps are a prefix of some `events m` -/
  trace : OTrace costModel P I oracle s₁ events

/-- An open refinement keeps reactor-step boundaries: a state of `P'` related to a state of `P` at
a boundary is at a boundary. -/
def OSim.KeepsBoundary {P P' : Lin.Prog} {I I' : ImpMap} (L : OSim costModel P P' I I') : Prop :=
  ∀ {s t}, L.R s t → AtBoundary P s → AtBoundary P' t

/-- A refinement keeps boundaries when a related state of a running state at the reactor loop's
test with no activation suspended is at that test with none suspended, since related states have
one world. -/
theorem OSim.KeepsBoundary.of_running {P P' : Lin.Prog} {I I' : ImpMap} (L : OSim costModel P P' I I')
    (h : ∀ {s t}, L.R s t → s.stack = [] →
      (∃ fn l, P.funs[s.fn]? = some fn ∧ fn.code[s.pc]? = some (.jz (.imm 1) l)) →
      t.stack = [] ∧ ∃ fn l, P'.funs[t.fn]? = some fn ∧ fn.code[t.pc]? = some (.jz (.imm 1) l)) :
    L.KeepsBoundary := fun hR hb hw => by
  rw [L.world hR] at hw
  obtain ⟨hst, hj⟩ := hb hw
  exact h hR hst hj

/-- The clock of a run at a time where it is defined is that state's clock. -/
theorem clockAt_of_run {P : Lin.Prog} {I : ImpMap} {oracle : Oracle} {s₀ s : State} {n : Nat}
    (h : (osem costModel P I).run oracle s₀ n = some s) :
    (osem costModel P I).clockAt oracle s₀ n = s.clock := by
  unfold Sem.clockAt; rw [h]

namespace OSim

variable {P P' : Lin.Prog} {I I' : ImpMap} {oracle : Oracle} {events : Nat → List Event}
  {bound : Nat → Nat}

/-- An open refinement that keeps boundaries carries the marks of a run of `P` whose calls of
imports meet their preconditions to the run of `P'` from a related start. The target's mark `k`
is a time at which its state is related to the source's state at mark `k`. From there `OSim.follow`
follows the source to its next mark, so the target reaches a related state, at a boundary with the
same world, whose clock advanced no more than the source's. -/
theorem marks (L : OSim costModel P P' I I') (hB : L.KeepsBoundary) {s₀ t₀ : State}
    (h₀ : L.R s₀ t₀) (hC : CallsMeet costModel P I oracle s₀)
    (hM : OMarks costModel P I oracle s₀ events bound) :
    OMarks costModel P' I' oracle t₀ events bound := by
  obtain ⟨μ, hμ0, hμ⟩ := hM
  -- the target's mark `k` and its state, related to the source's state at mark `k`
  let inv : Nat → Nat × State → Prop := fun k x =>
    (osem costModel P' I').run oracle t₀ x.1 = some x.2 ∧
      ∃ s, (osem costModel P I).run oracle s₀ (μ k) = some s ∧ L.R s x.2
  let next : Nat → Nat × State → Nat × State → Prop := fun k x y => x.1 ≤ y.1 ∧
    y.2.world.events = events k ∧ AtBoundary P' y.2 ∧ y.2.clock ≤ x.2.clock + bound k
  have h0 : inv 0 (0, t₀) := ⟨rfl, s₀, by rw [hμ0]; rfl, h₀⟩
  -- one reactor step: follow the source from mark `k` to mark `k + 1`
  have hnext : ∀ k x, inv k x → ∃ y, next k x y ∧ inv (k + 1) y := by
    rintro k ⟨N, t⟩ ⟨hr, s, hs, hR⟩
    dsimp only at hr hR
    obtain ⟨hle, s', hs', hev, hb, hc⟩ := hμ k
    rw [clockAt_of_run hs', clockAt_of_run hs] at hc
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    have hs'' := hs'
    rw [hd, Sem.run_add_of hs] at hs''
    obtain ⟨t', N', hr', hR', hc', -⟩ := L.follow hR (hC.run hs) d hs''
    exact ⟨(N + N', t'), ⟨Nat.le_add_right _ _, by rw [L.world hR', hev], hB hR' hb, by show t'.clock ≤ t.clock + bound k; omega⟩,
      by show (osem costModel P' I').run oracle t₀ (N + N') = some t'; rw [Sem.run_add_of hr]; exact hr',
      s', hs', hR'⟩
  obtain ⟨f, hf0, hf⟩ := seq_of_next h0 hnext
  refine ⟨fun k => (f k).1, by show (f 0).1 = 0; rw [hf0], fun k => ?_⟩
  obtain ⟨⟨hr, -⟩, hle, hev, hb, hc⟩ := hf k
  obtain ⟨⟨hr', -⟩, -⟩ := hf (k + 1)
  exact ⟨hle, _, hr', hev, hb, by rw [clockAt_of_run hr', clockAt_of_run hr]; exact hc⟩

/-- An open refinement with a progress index carries `OTrace` from a run of `P` whose calls of
imports meet their preconditions to the run of `P'` from a related start, when the imports of `P'`
extend the events and its run is never stuck and meets their preconditions. After `n` steps the
target's run has reached a state related to one of the source's, or halted (`OSim.reachRel`), and
its events grow until then (`CallsMeet.events`). -/
theorem trace (L : OSim costModel P P' I I') (G : L.Progress) {s₀ t₀ : State} (h₀ : L.R s₀ t₀)
    (hC : CallsMeet costModel P I oracle s₀)
    (hrun : ∀ k, ∃ s, (osem costModel P I).run oracle s₀ k = some s)
    (hI' : ImpsExtend I') (hC' : CallsMeet costModel P' I' oracle t₀)
    (hrun' : ∀ k, ∃ t, (osem costModel P' I').run oracle t₀ k = some t)
    (hT : OTrace costModel P I oracle s₀ events) : OTrace costModel P' I' oracle t₀ events := by
  intro n
  obtain ⟨k, N, s, t, hk, hr, hR, -, hB⟩ := L.reachRel G h₀ hC hrun n
  obtain ⟨m, hm⟩ := hT k
  -- the related state has the source state's events
  have ht : t.world.events <+: events m := by
    unfold Sem.traceAt at hm; rw [hk] at hm; rw [L.world hR]; exact hm
  refine ⟨m, ?_⟩
  obtain ⟨u, hu⟩ := hrun' n
  unfold Sem.traceAt; rw [hu]
  by_cases hn : n ≤ N
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    exact (CallsMeet.events hI' hC' hu d t hr).trans ht
  · -- past `N` the target's run stays at the halted state `t`
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_le hn)
    rw [Sem.run_add_of hr, ostep_run_halted (hB.resolve_left hn)] at hu; cases hu; exact ht

/-- An open refinement with a progress index that keeps boundaries carries `ORuns` from a start of
`P` to a related start of `P'` when the imports of `P'` extend the events: `OSim.forever` gives the
never-stuck run whose calls of imports meet their preconditions, `OSim.marks` the marks and
`OSim.trace` the trace. -/
theorem keep (L : OSim costModel P P' I I') (G : L.Progress) (hB : L.KeepsBoundary) {s₀ t₀ : State}
    (hI' : ImpsExtend I') (h₀ : L.R s₀ t₀) (O : ORuns costModel P I oracle s₀ events bound) :
    ORuns costModel P' I' oracle t₀ events bound :=
  have F := L.forever G h₀ O.meet O.run
  ⟨F.1, F.2, L.marks hB h₀ O.meet O.marks, L.trace G h₀ O.meet O.run hI' F.1 F.2 O.trace⟩

/-- The identity refinement keeps boundaries. -/
theorem keepsBoundary_id (P : Lin.Prog) (I : ImpMap) : (OSim.id (costModel := costModel) P I).KeepsBoundary :=
  fun {_ _} (h : _ = _) hb => h ▸ hb

/-- The identity operations keep boundaries, since they rewrite no conditional jump. -/
theorem keepsBoundary_idOps (P : Lin.Prog) (I : ImpMap) :
    (OSim.idOps (costModel := costModel) P I).KeepsBoundary :=
  KeepsBoundary.of_running _ fun {s t} (h : s = t) hs hb => by
    subst h
    obtain ⟨fn, l, hf, hc⟩ := hb
    exact ⟨hs, RegAlloc.idOpsFn fn, l, by simp [RegAlloc.idOps, hf],
      by simp [RegAlloc.idOpsFn, hc, RegAlloc.idOp]⟩

end OSim

namespace OMarks

variable {P P' : Lin.Prog} {I I' : ImpMap} {oracle : Oracle} {events : Nat → List Event}
  {bound : Nat → Nat}

/-- Marks after a prefix of the run that does not tick are marks of the whole run: each mark moves
by the prefix's length, except the first, which stays at the start. -/
theorem of_prefix {t₀ t₁ : State} {a : Nat} (hr : (osem costModel P I).run oracle t₀ a = some t₁)
    (hc : t₁.clock = t₀.clock) (hM : OMarks costModel P I oracle t₁ events bound) :
    OMarks costModel P I oracle t₀ events bound := by
  obtain ⟨μ, h0, hμ⟩ := hM
  have e : ∀ n, (osem costModel P I).clockAt oracle t₀ (a + n) = (osem costModel P I).clockAt oracle t₁ n :=
    fun n => by unfold Sem.clockAt; rw [Sem.run_add_of hr]
  refine ⟨fun k => if k = 0 then 0 else a + μ k, rfl, fun k => ?_⟩
  obtain ⟨hle, s, hs, hev, hb, hcl⟩ := hμ k
  have hs' : (osem costModel P I).run oracle t₀ (a + μ (k + 1)) = some s := by
    rw [Sem.run_add_of hr]; exact hs
  simp only [Nat.add_one_ne_zero, ↓reduceIte]
  cases k with
  | zero =>
    -- the first mark stays at the start, whose clock is the prefix's end's
    rw [h0, clockAt_of_run (rfl : (osem costModel P I).run oracle t₁ 0 = _)] at hcl
    refine ⟨Nat.zero_le _, s, hs', hev, hb, ?_⟩
    simp only [↓reduceIte]
    rw [e, clockAt_of_run (rfl : (osem costModel P I).run oracle t₀ 0 = _), ← hc]; exact hcl
  | succ k =>
    simp only [Nat.add_one_ne_zero, ↓reduceIte]
    exact ⟨by omega, s, hs', hev, hb, by rw [e, e]; exact hcl⟩

/-- The marks of a run from a halted world carry to every start with the same world: both runs stay
at their start, so the target's marks are all at its start, which has the source's events. -/
theorem halted {s₀ t₀ : State} (hh : s₀.world.halted = true) (hw : t₀.world = s₀.world)
    (hM : OMarks costModel P I oracle s₀ events bound) : OMarks costModel P' I' oracle t₀ events bound := by
  obtain ⟨μ, -, hμ⟩ := hM
  refine ⟨fun _ => 0, rfl, fun k => ?_⟩
  obtain ⟨-, s, hs, hev, -, -⟩ := hμ k
  rw [ostep_run_halted hh] at hs; cases hs
  have hb : AtBoundary P' t₀ := fun h => by rw [hw, hh] at h; cases h
  exact ⟨Nat.le_refl _, t₀, rfl, by rw [hw, hev], hb, Nat.le_add_right _ _⟩

end OMarks

namespace ORuns

variable {P P' : Lin.Prog} {I I' : ImpMap} {oracle : Oracle} {events : Nat → List Event}
  {bound : Nat → Nat}

/-- `ORuns` after a quiet prefix of the run that does not tick holds of the whole run, when the
imports extend the events, since the events within the prefix grow to those at its end. -/
theorem of_prefix {t₀ t₁ : State} {a : Nat} (hI : ImpsExtend I)
    (hr : (osem costModel P I).run oracle t₀ a = some t₁)
    (hq : Quiet costModel P I oracle t₀ a) (hc : t₁.clock = t₀.clock)
    (O : ORuns costModel P I oracle t₁ events bound) : ORuns costModel P I oracle t₀ events bound := by
  have F := forever_of_prefix hr hq O.meet O.run
  refine ⟨F.1, F.2, O.marks.of_prefix hr hc, fun n => ?_⟩
  by_cases hn : n ≤ a
  · -- within the prefix: a prefix of the events at its end
    obtain ⟨m, hm⟩ := O.trace 0
    obtain ⟨u, hu⟩ := F.2 n
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    refine ⟨m, ?_⟩
    unfold Sem.traceAt at hm ⊢; rw [hu]
    exact (CallsMeet.events hI F.1 hu d t₁ hr).trans hm
  · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_le hn)
    obtain ⟨m, hm⟩ := O.trace e
    refine ⟨m, ?_⟩
    unfold Sem.traceAt at hm ⊢; rw [Sem.run_add_of hr]; exact hm

/-- `ORuns` from a halted world carries to every start with the same world. -/
theorem halted {s₀ t₀ : State} (hh : s₀.world.halted = true) (hw : t₀.world = s₀.world)
    (O : ORuns costModel P I oracle s₀ events bound) : ORuns costModel P' I' oracle t₀ events bound :=
  have F := forever_halted (costModel := costModel) (P := P') (I := I') (oracle := oracle)
    (t := t₀) (by rw [hw]; exact hh)
  ⟨F.1, F.2, O.marks.halted hh hw, fun n => by
    obtain ⟨m, hm⟩ := O.trace 0
    refine ⟨m, ?_⟩
    unfold Sem.traceAt at hm ⊢
    rw [ostep_run_halted (by rw [hw]; exact hh)]
    show t₀.world.events <+: _
    rw [hw]; exact hm⟩

end ORuns

/-! ## Each pass keeps boundaries -/

open RegAlloc RegAlloc.Branch in
/-- The branch pass keeps boundaries. A source state at the reactor loop's test skips no jump,
since `jz 1` is not a jump the pass skips, and the checker rewrites that test to itself. -/
theorem Branch.keepsBoundary {P P' : Lin.Prog} {FS : Array (Array (List Fact))} (hc : Checked P P' FS)
    (I : ImpMap) : (Comp.X64.Branch.osim (costModel := costModel) hc I).KeepsBoundary :=
  OSim.KeepsBoundary.of_running _ fun {s t} hR hs hb => by
    obtain ⟨fn, l, hf, hi⟩ := hb
    obtain ⟨n, u, hH, -, hA⟩ := hR
    cases hH with
    | hop _ hf' hi' hj _ =>
      rw [hf] at hf'; cases hf'; rw [hi] at hi'; cases hi'
      simp [silent] at hj
    | refl =>
    obtain ⟨fn', hf', hok⟩ := hc.fn _ _ hf
    obtain ⟨ins', hi', hrw, -⟩ := (fnOk_spec hok).2.2.2.2 _ _ hi
    refine ⟨hA.stack.trans hs, fn', ?_⟩
    rw [hA.fn, hA.pc]
    cases ins' <;> simp only [instrRw, beq_iff_eq, Bool.or_eq_true, Bool.and_eq_true,
      reduceCtorEq, Bool.false_eq_true, isZero, nonZero, jzSame, or_false] at hrw
    case jz c l' => obtain ⟨rfl, -⟩ := hrw; exact ⟨_, hf', hi'⟩
    all_goals simp at hrw

open RegAlloc.EntryCopy in
/-- The entry-copy pass keeps boundaries: the related state is at the same instruction moved by the
copies at its function's entry, with no activation suspended. -/
theorem EntryCopy.keepsBoundary (cp : Nat → List Nat) (zs : List (List Nat)) (P : Lin.Prog) (I : ImpMap) :
    (Comp.X64.EntryCopy.osim (costModel := costModel) cp zs P I).KeepsBoundary :=
  OSim.KeepsBoundary.of_running _ fun {s t} h hs hb => by
    obtain ⟨fn, l, hf, hi⟩ := hb
    refine ⟨by have := h.stack; rw [hs] at this; cases ht : t.stack <;> simp_all [StackRel], _,
      l + off cp zs P s.fn, by rw [funs_insert, h.fn, hf]; rfl, ?_⟩
    rw [h.pc, off_of hf, code_shift, hi]; rfl

/-- Register allocation keeps boundaries: the checker's relation keeps the reactor loop's test and
the empty stack (`rel_boundary`), and the other related states are halted. -/
theorem Alloc.keepsBoundary {P P' : Lin.Prog} {maps : Array (Array RegAlloc.LocMap)}
    (hc : RegAlloc.Checked P P' maps) {I I' : ImpMap} (hI : Alloc.ImpsMoved P maps I I') :
    (Alloc.osim (costModel := costModel) hc hI).KeepsBoundary := fun hR hb hw => by
  rcases hR with hR | ⟨hh, hw', -⟩
  · rw [hR.world] at hw
    obtain ⟨hst, hj⟩ := hb hw
    exact RegAlloc.rel_boundary hc hR hst hj
  · rw [hw', hh] at hw; cases hw

/-! ## The passes in sequence -/

/-- The passes carry `ORuns` from the view of a compiled module before them to the allocated view.
Let the imports `I'` of the allocated view be the imports `I` of the view before the passes moved
to the allocation's entry maps. When the open run of function `g` of the view before the passes,
from frame `f`, never gets stuck, meets the preconditions of the imports it calls and reaches a
reactor-step boundary at each mark within the clock bound `bound`, then so does the open run of
`g` in the allocated view from every frame `f'` that agrees with `f` under `g`'s entry map, with
the same events at its marks and within the same events throughout, when both sets of imports
extend the events and `f` is zero in each slot that `g` zeroes at its entry.

The proof follows `Part.passesForever`, carrying the marks through each pass with `OSim.keep`,
since each pass keeps boundaries. The entry copies are a quiet prefix that does not tick
(`ORuns.of_prefix`), and a halted world keeps every run at its entry (`ORuns.halted`). -/
theorem PassBoundary.chain {P : Part} {I I' : List Imp} {g : Nat} {oracle : Oracle} {f f' : Frame}
    {h : Heap} {w : World} {b : Blocks} {events : Nat → List Event} {bound : Nat → Nat}
    (hC : P.Compiled) (hp : P.passes.p ≠ []) (hlen : I.length = P.base)
    (hI : Alloc.ImpsMoved P.viewPre P.passes.maps I I')
    (hE : ImpsExtend (I : ImpMap)) (hE' : ImpsExtend (I' : ImpMap))
    (hA : RegAlloc.Agree (RegAlloc.mapOf P.passes.maps g 0) f f')
    (hz : ∀ y ∈ P.zerosAt.getD g [], f y = 0)
    (O : ORuns costModel P.viewPre I oracle (linEntry g f h w b) events bound) :
    ORuns costModel (viewP P.out P.passes) I' oracle (linEntry g f' h w b) events bound := by
  cases hw : w.halted
  case true => exact ORuns.halted (s₀ := linEntry g f h w b) (by simpa [linEntry] using hw) rfl O
  have hlin : P.s.lin ≠ [] := by
    obtain ⟨-, -, hl, -, -⟩ := (Part.facts hC.run).lengths
    rintro h0; rw [h0] at hl; exact hp (List.eq_nil_of_length_eq_zero hl)
  -- the identity operations
  have h₁ : ORuns costModel (P.viewAt P.passes.f1) I oracle (linEntry g f h w b) events bound := by
    rw [Part.viewPre_eq] at O
    have e := Part.viewAt_f1 hC.run
    cases hid : P.o.idOps <;> simp only [hid] at e <;> rw [e]
    · exact (OSim.id _ _).keep (OSim.Progress.id _ _) (OSim.keepsBoundary_id _ _) hE rfl O
    · exact (OSim.idOps _ _).keep (OSim.Progress.idOps _ _) (OSim.keepsBoundary_idOps _ _) hE rfl O
  -- the branch pass
  have h₂ : ORuns costModel (P.viewAt P.passes.qb) I oracle (linEntry g f h w b) events bound := by
    cases hb : Mod.branchesOn P.o
    · rw [(Part.facts hC.run).noBranch hb]
      exact (OSim.id _ _).keep (OSim.Progress.id _ _) (OSim.keepsBoundary_id _ _) hE rfl h₁
    · have hc := RegAlloc.Branch.checked_of (P.branch_check hC.run hb hlin)
      exact (Branch.osim hc I).keep (Branch.progress hc I) (Branch.keepsBoundary hc I) hE
        (Branch.osim_entry hc g f h w b) h₁
  -- the entry instructions: a quiet prefix, then a run related to the one without them
  let Vb := P.viewAt P.passes.qb
  obtain ⟨t₁, hr₁, hq₁, hc₁, hR₁⟩ := EntryCopy.osim_entry (costModel := costModel)
    (cp := P.copiesAt) (zs := P.zerosAt) (P := Vb) (I := I) (oracle := oracle) g f h w b hw
    (fun y hy _ => hz y hy)
  have h₃ := ((EntryCopy.osim P.copiesAt P.zerosAt Vb I).keep (EntryCopy.progress P.copiesAt P.zerosAt Vb I)
    (EntryCopy.keepsBoundary _ _ _ _) hE hR₁ h₂).of_prefix hE hr₁ hq₁ (by rw [hc₁]; rfl)
  -- the allocation
  obtain ⟨hck, hI'⟩ := Part.allocMoved hC.run hp hlen hI
  exact (Alloc.osim hck hI').keep (Alloc.progress hck hI') (Alloc.keepsBoundary hck hI') hE'
    (Alloc.osim_entry hA) h₃

/-- An open run with the marks and the trace bound of a source program `p`'s reactor steps runs `p`
(`OpenRuns`): its events after every number of steps lie within `p`'s, and the events of each of
`p`'s reactor steps are the events at that step's mark. -/
theorem ORuns.openRuns {p : Program} {P : Lin.Prog} {I : ImpMap} {oracle : Oracle} {s₁ : State}
    (O : ORuns costModel P I oracle s₁ (p.events oracle) (p.stepSteps oracle costModel)) :
    OpenRuns p costModel P I oracle s₁ := by
  refine ⟨fun n => by obtain ⟨u, hu⟩ := O.run n; rw [hu]; rfl, ⟨O.trace, fun m => ?_⟩, O.marks⟩
  obtain ⟨μ, -, hμ⟩ := O.marks
  obtain ⟨-, s, hs, hev, -⟩ := hμ m
  refine ⟨μ (m + 1), ?_⟩
  unfold Sem.traceAt; rw [hs]
  show p.events oracle m <+: s.world.events
  rw [hev]; exact List.prefix_refl _

/-- An open run that runs a source program `p` and calls each import on its precondition has
`ORuns` with `p`'s events and step bounds. -/
theorem ORuns.of_openRuns {p : Program} {P : Lin.Prog} {I : ImpMap} {oracle : Oracle} {s₁ : State}
    (O : OpenRuns p costModel P I oracle s₁) (hC : CallsMeet costModel P I oracle s₁) :
    ORuns costModel P I oracle s₁ (p.events oracle) (p.stepSteps oracle costModel) :=
  ⟨hC, fun n => Option.isSome_iff_exists.1 (O.neverStuck n), O.marks, O.trace.1⟩

end Millipede.Comp.X64
