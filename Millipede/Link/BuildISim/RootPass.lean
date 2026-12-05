module

public import Millipede.Link.BuildISim.Lock

@[expose] public section

/-!
# The passes keep the reactor-step boundaries of an open run

The open run of a root part's entry function runs a reactor loop and never returns, so the passes
must carry the whole run and its reactor-step boundaries from the view before them to the allocated
view. An open refinement (`OSim`) may match a step of the source by no step of the target, so on its
own it says nothing about the target's run past the last state it relates. A progress index rules
out stuttering for ever: the relation is split by a natural number that drops at every step the
target does not match by a step of its own. With it the target's run follows the source's for ever,
and a refinement under which a state related to one at a boundary is at a boundary carries the
marks of the source's run (`ORuns`) to the target's.

## Theorem map

- `OSim.advance` feeds `OSim.reachRel`: from related states the target's run grows or halts, by
  induction on the progress index, so it reaches every length or halts at a state related to one of
  the source's run. `OSim.forever` concludes from it that the target's run is never stuck and calls
  each import on its precondition at a call matched by one of the source, so `OSim.keepLend`
  carries the lending of the calls.
- `OSim.marks`: a refinement that keeps boundaries carries `OMarks`, the target's marks chosen one
  at a time by `seq_of_next`, each by `OSim.follow`. `OSim.trace` carries `OTrace` by
  `OSim.reachRel`, and `OSim.keep` puts the three together into `ORuns`.
- `ORuns.of_prefix` and `ORuns.halted`: `ORuns` across a quiet prefix that does not tick, and from a
  halted world.
- `Branch.keepsBoundary`, `EntryCopy.keepsBoundary` and `Alloc.keepsBoundary`: each pass keeps
  boundaries, because it keeps the reactor loop's test `jz 1` at the related position with no
  activation suspended. `Branch.progress`, `EntryCopy.progress` and `Alloc.progress` are their
  progress indices.
- `PassBoundary.chain`: the passes carry `ORuns` and `CallsLend` from the view before them to the
  allocated view, by `OSim.keep` and `OSim.keepLend` per pass and `ORuns.of_prefix` and
  `CallsLend.of_prefix` for the entry copies.
-/

namespace Millipede.Comp.X64

open Lin (State Instr)
open Flat (Operand Frame Heap)
open Millipede.Mod

variable {costModel : CostModel} {oracle : Oracle}

/-! ## Progress along a run that never ends -/

/-- A Lin step from a state that calls no import is a quiet open run of one step. -/
theorem orun_one {P : Lin.Prog} {I : ImpMap} {t t' : State} (hq : impAt P I t = none)
    (ht : Lin.step costModel P oracle t = some t') :
    (osem costModel P I).run oracle t 1 = some t' ∧ Quiet costModel P I oracle t 1 :=
  ⟨Sem.run_one (by show ostep _ _ _ _ _ = _; rw [ostep_of_quiet fun _ => hq]; exact ht),
    fun m hm u hu _ => by obtain rfl : m = 0 := by omega
                          cases hu; exact hq⟩

/-- A progress index of an open refinement `L`: the relation, split by a natural number, under
which every step of the source that calls no import is matched by a quiet run of the target that
takes a step or lowers the index. This is proof-only evidence apart from the indexed relation. -/
structure OSim.Progress {P P' : Lin.Prog} {I I' : ImpMap} (L : OSim costModel P P' I I') where
  /-- the relation at index `m` -/
  idx : Nat → State → State → Prop
  /-- related states are related at some index -/
  of_R : ∀ {s t}, L.R s t → ∃ m, idx m s t
  /-- the indexed relation is the relation -/
  to_R : ∀ {m s t}, idx m s t → L.R s t
  /-- a step that calls no import is matched by a quiet run that steps or lowers the index -/
  step : ∀ {oracle m s t s'}, idx m s t → s.world.halted = false → impAt P I s = none →
    Lin.step costModel P oracle s = some s' →
    ∃ t' n m', (osem costModel P' I').run oracle t n = some t' ∧ Quiet costModel P' I' oracle t n ∧
      idx m' s' t' ∧ (0 < n ∨ m' < m)

/-- An open refinement whose every non-call step is matched by at least one step has the trivial
progress index. -/
def OSim.Progress.ofPos {P P' : Lin.Prog} {I I' : ImpMap} (L : OSim costModel P P' I I')
    (h : ∀ {oracle s t s'}, L.R s t → s.world.halted = false → impAt P I s = none →
      Lin.step costModel P oracle s = some s' →
      ∃ t' n, (osem costModel P' I').run oracle t n = some t' ∧ Quiet costModel P' I' oracle t n ∧
        L.R s' t' ∧ 0 < n) : L.Progress where
  idx _ := L.R
  of_R h := ⟨0, h⟩
  to_R h := h
  step hR hw hi hs := by
    obtain ⟨t', n, hr, hq, hR', hn⟩ := h hR hw hi hs
    exact ⟨t', n, 0, hr, hq, hR', .inl hn⟩

/-- A run that starts with a quiet prefix to `t₁` meets `CallsMeet` and is never stuck when the
run from `t₁` is. -/
theorem forever_of_prefix {P : Lin.Prog} {I : ImpMap} {t₀ t₁ : State} {a : Nat}
    (hr : (osem costModel P I).run oracle t₀ a = some t₁) (hq : Quiet costModel P I oracle t₀ a)
    (hC : CallsMeet costModel P I oracle t₁) (hn : ∀ k, ∃ t, (osem costModel P I).run oracle t₁ k = some t) :
    CallsMeet costModel P I oracle t₀ ∧ ∀ k, ∃ t, (osem costModel P I).run oracle t₀ k = some t := by
  refine ⟨fun n u im args d hu huw hiu => ?_, fun k => ?_⟩
  · by_cases hlt : n < a
    · rw [hq n hlt u hu huw] at hiu; cases hiu
    · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hlt)
      rw [Sem.run_add_of hr] at hu
      exact hC e u im args d hu huw hiu
  · by_cases hle : k ≤ a
    · exact Option.isSome_iff_exists.1 (Sem.run_isSome_of_le hle (by rw [hr]; rfl))
    · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_le hle)
      rw [Sem.run_add_of hr]; exact hn e

/-- The open run of a halted state meets `CallsMeet` and is never stuck. -/
theorem forever_halted {P : Lin.Prog} {I : ImpMap} {t : State} (hh : t.world.halted = true) :
    CallsMeet costModel P I oracle t ∧ ∀ k, ∃ u, (osem costModel P I).run oracle t k = some u :=
  ⟨fun n u _ _ _ hu huw _ => (by
      rw [ostep_run_halted hh n] at hu; cases hu; rw [hh] at huw; cases huw),
    fun k => ⟨t, ostep_run_halted hh k⟩⟩

namespace OSim

variable {P P' : Lin.Prog} {I I' : ImpMap}

/-- From states `s` and `t` reached by the two runs and related at index `m`, with the target's
first `N` steps covered and matched by the source's first `k`, the runs reach related states with
the target's run longer, covered and matched, or halted. The proof is by induction on the index: a call of an import and a step matched by a
step lengthen the target's run, and any other step lowers the index. -/
theorem advance (L : OSim costModel P P' I I') (G : L.Progress) {s₀ t₀ : State}
    (hC : CallsMeet costModel P I oracle s₀)
    (hrun : ∀ k, ∃ s, (osem costModel P I).run oracle s₀ k = some s) :
    ∀ (m k N : Nat) {s t : State}, G.idx m s t → (osem costModel P I).run oracle s₀ k = some s →
      (osem costModel P' I').run oracle t₀ N = some t → Covered costModel P' I' oracle t₀ N →
      L.Matched oracle s₀ t₀ k N →
      ∃ k' N' s' t', (osem costModel P I).run oracle s₀ k' = some s' ∧
        (osem costModel P' I').run oracle t₀ N' = some t' ∧ L.R s' t' ∧
        Covered costModel P' I' oracle t₀ N' ∧ L.Matched oracle s₀ t₀ k' N' ∧
        (N < N' ∨ t'.world.halted = true) := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m IH =>
  intro k N s t hI hk hr hcov hM
  have hR := G.to_R hI
  cases hw : s.world.halted
  · -- the source's next state
    obtain ⟨s', hs'⟩ := hrun (k + 1)
    rw [Sem.run_succ_right, hk] at hs'
    change ostep costModel P I oracle s = some s' at hs'
    cases hi : impAt P I s with
    | some x =>
      -- a call of an import: the target makes a call too
      obtain ⟨im, args, d⟩ := x
      obtain ⟨im', args', d', hi', hR', -, hp⟩ := L.call hR hw hi
      have htw : t.world.halted = false := by rw [L.world hR]; exact hw
      simp only [ostep, hw, hi, Bool.false_eq_true, ite_false] at hs'; cases hs'
      have hto : ostep costModel P' I' oracle t = some (im'.exec oracle args' d' t) := by
        simp [ostep, htw, hi']
      have hpk := hC k s im args d hk hw hi
      refine ⟨k + 1, N + 1, _, _, by rw [Sem.run_succ_right, hk]; simp [osem, ostep, hw, hi],
        by rw [Sem.run_add_of hr]; exact Sem.run_one hto, hR' hpk, ?_, ?_, .inl (by omega)⟩
      · intro m' hm u im₂ args₂ d₂ hu huw hiu
        rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
        · exact hcov m' hm u im₂ args₂ d₂ hu huw hiu
        · rw [hr] at hu; cases hu
          rw [hi'] at hiu; cases hiu
          exact hp hpk
      · -- the new call is matched by the source's call at step `k`
        intro m' hm u im₂ args₂ d₂ hu huw hiu
        rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
        · obtain ⟨j, hj, H⟩ := hM m' hm u im₂ args₂ d₂ hu huw hiu
          exact ⟨j, by omega, H⟩
        · rw [hr] at hu; cases hu
          exact ⟨k, Nat.lt_succ_self k, s, im, args, d, hk, hw, hi, hR⟩
    | none =>
      -- any other step: a quiet run of the target that steps or lowers the index
      rw [ostep_of_quiet (fun _ => hi)] at hs'
      obtain ⟨t', n, m', hr', hq, hI', hn⟩ := G.step hI hw hi hs'
      have hk' : (osem costModel P I).run oracle s₀ (k + 1) = some s' := by
        rw [Sem.run_succ_right, hk]
        show ostep costModel P I oracle s = some s'
        rw [ostep_of_quiet (fun _ => hi)]; exact hs'
      have hr'' : (osem costModel P' I').run oracle t₀ (N + n) = some t' := by
        rw [Sem.run_add_of hr]; exact hr'
      -- the quiet run makes no call
      have hnew : ∀ m₂, N ≤ m₂ → m₂ < N + n → ∀ u, (osem costModel P' I').run oracle t₀ m₂ = some u →
          u.world.halted = false → impAt P' I' u = none := fun m₂ h1 h2 u hu huw => by
        obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h1
        rw [Sem.run_add_of hr] at hu
        exact hq e (by omega) u hu huw
      have hcov' : Covered costModel P' I' oracle t₀ (N + n) := by
        intro m₂ hm u im₂ args₂ d₂ hu huw hiu
        by_cases hlt : m₂ < N
        · exact hcov m₂ hlt u im₂ args₂ d₂ hu huw hiu
        · rw [hnew m₂ (by omega) hm u hu huw] at hiu; cases hiu
      have hM' : L.Matched oracle s₀ t₀ (k + 1) (N + n) := by
        intro m₂ hm u im₂ args₂ d₂ hu huw hiu
        by_cases hlt : m₂ < N
        · obtain ⟨j, hj, H⟩ := hM m₂ hlt u im₂ args₂ d₂ hu huw hiu
          exact ⟨j, by omega, H⟩
        · rw [hnew m₂ (by omega) hm u hu huw] at hiu; cases hiu
      rcases hn with hn | hm'
      · exact ⟨k + 1, N + n, s', t', hk', hr'', G.to_R hI', hcov', hM', .inl (by omega)⟩
      · obtain ⟨k₂, N₂, s₂, t₂, h1, h2, h3, h4, h4', h5⟩ := IH m' hm' (k + 1) (N + n) hI' hk' hr'' hcov' hM'
        exact ⟨k₂, N₂, s₂, t₂, h1, h2, h3, h4, h4', h5.imp (fun h => by omega) _root_.id⟩
  · -- a halted source: the target is halted too
    exact ⟨k, N, s, t, hk, hr, hR, hcov, hM, .inr (by rw [L.world hR]; exact hw)⟩

/-- From related starts, with the source's run never stuck and its calls of imports on their
preconditions, the target's run reaches every length, or a halted state, at a state related to a
state of the source's run, with the target's calls covered up to it. The proof applies
`OSim.advance` until the target's run is long enough or halted. -/
theorem reachRel (L : OSim costModel P P' I I') (G : L.Progress) {s₀ t₀ : State} (h₀ : L.R s₀ t₀)
    (hC : CallsMeet costModel P I oracle s₀)
    (hrun : ∀ k, ∃ s, (osem costModel P I).run oracle s₀ k = some s) :
    ∀ B, ∃ k N s t, (osem costModel P I).run oracle s₀ k = some s ∧
      (osem costModel P' I').run oracle t₀ N = some t ∧ L.R s t ∧
      Covered costModel P' I' oracle t₀ N ∧ L.Matched oracle s₀ t₀ k N ∧ (B ≤ N ∨ t.world.halted = true)
  | 0 => ⟨0, 0, s₀, t₀, rfl, rfl, h₀, fun m hm => absurd hm (Nat.not_lt_zero _),
      fun m hm => absurd hm (Nat.not_lt_zero _), .inl (Nat.le_refl _)⟩
  | B + 1 => by
    obtain ⟨k, N, s, t, hk, hr, hR, hcov, hM, hB⟩ := reachRel L G h₀ hC hrun B
    by_cases hle : B + 1 ≤ N
    · exact ⟨k, N, s, t, hk, hr, hR, hcov, hM, .inl hle⟩
    · rcases hB with hB | hh
      · obtain ⟨m, hI⟩ := G.of_R hR
        obtain ⟨k', N', s', t', h1, h2, h3, h4, h4', h5⟩ := advance L G hC hrun m k N hI hk hr hcov hM
        exact ⟨k', N', s', t', h1, h2, h3, h4, h4', h5.imp (fun h => by omega) _root_.id⟩
      · exact ⟨k, N, s, t, hk, hr, hR, hcov, hM, .inr hh⟩

/-- From related starts, with the source's run never stuck and its calls of imports on their
preconditions, the target's run reaches every length with its calls covered, or a halted state,
by `OSim.reachRel`. -/
theorem reach (L : OSim costModel P P' I I') (G : L.Progress) {s₀ t₀ : State} (h₀ : L.R s₀ t₀)
    (hC : CallsMeet costModel P I oracle s₀)
    (hrun : ∀ k, ∃ s, (osem costModel P I).run oracle s₀ k = some s) (B : Nat) :
    ∃ N t, (osem costModel P' I').run oracle t₀ N = some t ∧
      Covered costModel P' I' oracle t₀ N ∧ (∃ k, L.Matched oracle s₀ t₀ k N) ∧
      (B ≤ N ∨ t.world.halted = true) := by
  obtain ⟨k, N, -, t, -, hr, -, hcov, hM, hB⟩ := reachRel L G h₀ hC hrun B
  exact ⟨N, t, hr, hcov, ⟨k, hM⟩, hB⟩

/-- From related starts, with the source's open run never stuck and its calls of imports on their
preconditions, the target's open run is never stuck, its calls of imports meet their
preconditions and each of them is matched by a call of the source, although the runs may never end.
`OSim.reach` gives a covered run of the target of every length, or one that halts, after which the
run stays at the halted state. -/
theorem forever (L : OSim costModel P P' I I') (G : L.Progress) {s₀ t₀ : State} (h₀ : L.R s₀ t₀)
    (hC : CallsMeet costModel P I oracle s₀)
    (hrun : ∀ k, ∃ s, (osem costModel P I).run oracle s₀ k = some s) :
    CallsMeet costModel P' I' oracle t₀ ∧ (∀ n, ∃ t, (osem costModel P' I').run oracle t₀ n = some t) ∧
      ∀ n, ∃ k, L.Matched oracle s₀ t₀ k n := by
  -- a run of length `N` is defined at every earlier length, and stays at a halted state after
  have hlen : ∀ n N t, (osem costModel P' I').run oracle t₀ N = some t →
      (n ≤ N ∨ t.world.halted = true) → ∃ u, (osem costModel P' I').run oracle t₀ n = some u ∧
        (N ≤ n → u = t) := by
    intro n N t hr hB
    by_cases hle : n ≤ N
    · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (Sem.run_isSome_of_le hle (by rw [hr]; rfl))
      refine ⟨u, hu, fun h => ?_⟩
      obtain rfl : n = N := by omega
      rw [hr] at hu; cases hu; rfl
    · have hh := hB.resolve_left hle
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_le hle)
      exact ⟨t, by rw [Sem.run_add_of hr]; exact ostep_run_halted hh d, fun _ => rfl⟩
  refine ⟨fun n u im args d hu huw hiu => ?_, fun n => ?_, fun n => ?_⟩
  · obtain ⟨N, t, hr, hcov, -, hB⟩ := reach L G h₀ hC hrun (n + 1)
    rcases hB with hB | hh
    · exact hcov n (by omega) u im args d hu huw hiu
    · by_cases hlt : n < N
      · exact hcov n hlt u im args d hu huw hiu
      · obtain ⟨u', hu', he⟩ := hlen n N t hr (.inr hh)
        rw [hu] at hu'; cases hu'
        rw [he (by omega)] at huw; rw [hh] at huw; cases huw
  · obtain ⟨N, t, hr, -, -, hB⟩ := reach L G h₀ hC hrun n
    obtain ⟨u, hu, -⟩ := hlen n N t hr hB
    exact ⟨u, hu⟩
  · -- a call before `N` is matched, and past `N` the run stays at the halted state `t`
    obtain ⟨N, t, hr, -, ⟨k, hM⟩, hB⟩ := reach L G h₀ hC hrun n
    refine ⟨k, fun m hm u im args d hu huw hiu => ?_⟩
    by_cases hlt : m < N
    · exact hM m hlt u im args d hu huw hiu
    · obtain ⟨u', hu', he⟩ := hlen m N t hr (.inr (hB.resolve_left (by omega)))
      rw [hu] at hu'; cases hu'
      rw [he (by omega), hB.resolve_left (by omega)] at huw; cases huw

end OSim

/-- A sequence chosen one step at a time: when `inv 0 x₀` holds and each `x` with `inv k x` has a
successor `y` with `next k x y` and `inv (k + 1) y`, some sequence from `x₀` takes such a step at
every `k`. -/
theorem seq_of_next {α : Type} {inv : Nat → α → Prop} {next : Nat → α → α → Prop} {x₀ : α}
    (h₀ : inv 0 x₀) (h : ∀ k x, inv k x → ∃ y, next k x y ∧ inv (k + 1) y) :
    ∃ f : Nat → α, f 0 = x₀ ∧ ∀ k, inv k (f k) ∧ next k (f k) (f (k + 1)) := by
  let g : (k : Nat) → {x // inv k x} := fun k => Nat.rec (motive := fun k => {x // inv k x})
    ⟨x₀, h₀⟩ (fun k x => ⟨Classical.choose (h k x.1 x.2), (Classical.choose_spec (h k x.1 x.2)).2⟩) k
  exact ⟨fun k => (g k).1, rfl, fun k => ⟨(g k).2, (Classical.choose_spec (h k (g k).1 (g k).2)).1⟩⟩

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
  obtain ⟨k, N, s, t, hk, hr, hR, -, -, hB⟩ := L.reachRel G h₀ hC hrun n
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
  ⟨F.1, F.2.1, L.marks hB h₀ O.meet O.marks, L.trace G h₀ O.meet O.run hI' F.1 F.2.1 O.trace⟩

/-- An open refinement with a progress index that keeps the block state carries the lending of the
calls of imports of a run with `ORuns` forward, because each call of the target is matched by one
of the source (`OSim.forever`). -/
theorem keepLend (L : OSim costModel P P' I I') (G : L.Progress) (K : L.KeepsBlocks) {s₀ t₀ : State}
    (h₀ : L.R s₀ t₀) (O : ORuns costModel P I oracle s₀ events bound)
    (hL : CallsLend costModel P I oracle s₀) : CallsLend costModel P' I' oracle t₀ := fun m u hu huw => by
  obtain ⟨k, hM⟩ := (L.forever G h₀ O.meet O.run).2.2 (m + 1)
  exact hM.lends K (fun j x _ hx hxw => hL j x hx hxw) m u (Nat.lt_succ_self m) hu huw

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

/-! ## Each pass has a progress index and keeps boundaries -/

/-- The identity refinement matches every step by one step. -/
def OSim.Progress.id (P : Lin.Prog) (I : ImpMap) : (OSim.id (costModel := costModel) P I).Progress :=
  .ofPos _ fun h _ hi hs => by
    subst h; obtain ⟨hr, hq⟩ := orun_one hi hs; exact ⟨_, 1, hr, hq, rfl, Nat.one_pos⟩

/-- The identity operations match every step by one step. -/
def OSim.Progress.idOps (P : Lin.Prog) (I : ImpMap) :
    (OSim.idOps (costModel := costModel) P I).Progress :=
  .ofPos _ fun h _ hi hs => by
    subst h
    obtain ⟨hr, hq⟩ := orun_one (P := RegAlloc.idOps P) (by rw [impAt_idOps]; exact hi)
      (by rw [RegAlloc.step_idOps]; exact hs)
    exact ⟨_, 1, hr, hq, rfl, Nat.one_pos⟩

namespace Branch

open RegAlloc RegAlloc.Branch

variable {P P' : Lin.Prog} {FS : Array (Array (List Fact))}

/-- The branch pass's progress index is its count of skipped source steps. -/
def progress (hc : Checked P P' FS) (I : ImpMap) : (osim (costModel := costModel) hc I).Progress where
  idx n s t := ∃ u, Hops P n s u ∧ Inv P FS u ∧ Agree (StaleIn (factsOf FS u.fn u.pc)) u t
  of_R h := h
  to_R h := ⟨_, h⟩
  step hR _ hi hs := by
    obtain ⟨t', k, m, hr, hq, hR', -, hk⟩ := step_idx hc I hR hi hs
    exact ⟨t', k, m, hr, hq, hR', hk⟩

/-- The branch pass keeps boundaries. A source state at the reactor loop's test skips no jump,
since `jz 1` is not a jump the pass skips, and the checker rewrites that test to itself. -/
theorem keepsBoundary {P P' : Lin.Prog} {FS : Array (Array (List Fact))} (hc : Checked P P' FS)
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

end Branch

namespace EntryCopy

open RegAlloc.EntryCopy

/-- The entry copies match every step by at least one step. -/
def progress (cp : Nat → List Nat) (zs : List (List Nat)) (P : Lin.Prog) (I : ImpMap) :
    (osim (costModel := costModel) cp zs P I).Progress :=
  .ofPos _ fun hR _ hi hs => step_pos hR hi hs

/-- The entry-copy pass keeps boundaries: the related state is at the same instruction moved by the
copies at its function's entry, with no activation suspended. -/
theorem keepsBoundary (cp : Nat → List Nat) (zs : List (List Nat)) (P : Lin.Prog) (I : ImpMap) :
    (Comp.X64.EntryCopy.osim (costModel := costModel) cp zs P I).KeepsBoundary :=
  OSim.KeepsBoundary.of_running _ fun {s t} h hs hb => by
    obtain ⟨fn, l, hf, hi⟩ := hb
    refine ⟨by have := h.stack; rw [hs] at this; cases ht : t.stack <;> simp_all [StackRel], _,
      l + off cp zs P s.fn, by rw [funs_insert, h.fn, hf]; rfl, ?_⟩
    rw [h.pc, off_of hf, code_shift, hi]; rfl

end EntryCopy

namespace Alloc

open RegAlloc

/-- The allocation matches every step by one step. -/
def progress {P P' : Lin.Prog} {maps : Array (Array LocMap)} (hc : Checked P P' maps) {I I' : ImpMap} (hI : ImpsMoved P maps I I') :
    (osim (costModel := costModel) hc hI).Progress :=
  .ofPos _ fun hR hw hi hs => by
    obtain ⟨t', n, hr, hq, hR', -, hn⟩ := step_pos hc hI hR hw hi hs
    exact ⟨t', n, hr, hq, hR', hn⟩

/-- Register allocation keeps boundaries: the checker's relation keeps the reactor loop's test and
the empty stack (`rel_boundary`), and the other related states are halted. -/
theorem keepsBoundary {P P' : Lin.Prog} {maps : Array (Array RegAlloc.LocMap)}
    (hc : RegAlloc.Checked P P' maps) {I I' : ImpMap} (hI : Alloc.ImpsMoved P maps I I') :
    (Alloc.osim (costModel := costModel) hc hI).KeepsBoundary := fun hR hb hw => by
  rcases hR with hR | ⟨hh, hw', -⟩
  · rw [hR.world] at hw
    obtain ⟨hst, hj⟩ := hb hw
    exact RegAlloc.rel_boundary hc hR hst hj
  · rw [hw', hh] at hw; cases hw

end Alloc

/-! ## The passes in sequence -/

/-- The lending of the calls of imports holds across a quiet prefix of the run, which calls no
import. -/
theorem CallsLend.of_prefix {P : Lin.Prog} {I : ImpMap} {oracle : Oracle} {t₀ t₁ : State} {a : Nat}
    (hr : (osem costModel P I).run oracle t₀ a = some t₁) (hq : Quiet costModel P I oracle t₀ a)
    (hL : CallsLend costModel P I oracle t₁) : CallsLend costModel P I oracle t₀ := by
  intro m u hu huw im args d hi
  by_cases hlt : m < a
  · rw [hq m hlt u hu huw] at hi; cases hi
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hlt)
  rw [Sem.run_add_of hr] at hu
  exact hL e u hu huw im args d hi

/-- The passes carry the reactor-step boundaries and the lending of one open run of a compiled
module's function. Let the imports `I'` of the allocated view be the imports `I` of the view before
the passes moved to the allocation's entry maps, with stacks no smaller. When the open run of
function `g` before the passes from frame `f` never gets stuck, meets the preconditions of the
imports it calls, lends bytes of its blocks at each such call and reaches a reactor-step boundary
at each mark within the clock bound `bound`, then so does the open run of `g` in the allocated view
from every frame `f'` that agrees with `f` under `g`'s entry map, with the same events at its marks
and within the same events throughout, when both sets of imports extend the events and `f` is zero
in each slot that `g` zeroes at its entry.

The proof carries the marks through each pass with `OSim.keep` and the lending with
`OSim.keepLend`, since each pass keeps boundaries and the block state. The entry copies are a quiet
prefix that does not tick (`ORuns.of_prefix`, `CallsLend.of_prefix`), and a halted world keeps
every run at its entry (`ORuns.halted`). -/
theorem PassBoundary.chain {P : Part} {I I' : List Imp} {g : Nat} {oracle : Oracle} {f f' : Frame}
    {h : Heap} {w : World} {b : Blocks} {events : Nat → List Event} {bound : Nat → Nat}
    (hC : ModRun (x64Tgt P.o) P.o P.s P.out P.passes) (hp : P.passes.p ≠ []) (hlen : I.length = P.base)
    (hI : Alloc.ImpsMoved P.viewPre P.passes.maps I I')
    (hS : ∀ g im im', Imp.ofList I g = some im → Imp.ofList I' g = some im' → im.stack ≤ im'.stack)
    (hE : ImpsExtend (I : ImpMap)) (hE' : ImpsExtend (I' : ImpMap))
    (hA : RegAlloc.Agree (RegAlloc.mapOf P.passes.maps g 0) f f')
    (hz : ∀ y ∈ P.zerosAt.getD g [], f y = 0)
    (O : ORuns costModel P.viewPre I oracle (linEntry g f h w b) events bound)
    (hL : CallsLend costModel P.viewPre I oracle (linEntry g f h w b)) :
    ORuns costModel (viewP P.out P.passes) I' oracle (linEntry g f' h w b) events bound ∧
      CallsLend costModel (viewP P.out P.passes) I' oracle (linEntry g f' h w b) := by
  cases hw : w.halted
  case true => exact ⟨ORuns.halted (s₀ := linEntry g f h w b) (by simpa [linEntry] using hw) rfl O,
    callsLend_halted hw⟩
  have hlin : P.s.lin ≠ [] := by
    obtain ⟨-, -, hl, -, -⟩ := (Part.facts hC).lengths
    rintro h0; rw [h0] at hl; exact hp (List.eq_nil_of_length_eq_zero hl)
  -- one pass carries both facts
  have step : ∀ {P₁ P₂ : Lin.Prog} {I₁ I₂ : ImpMap} (L : OSim costModel P₁ P₂ I₁ I₂), L.Progress →
      L.KeepsBoundary → L.KeepsBlocks → ImpsExtend I₂ → ∀ {s₀ t₀}, L.R s₀ t₀ →
      ORuns costModel P₁ I₁ oracle s₀ events bound ∧ CallsLend costModel P₁ I₁ oracle s₀ →
      ORuns costModel P₂ I₂ oracle t₀ events bound ∧ CallsLend costModel P₂ I₂ oracle t₀ :=
    fun L G hB K hE₂ _ _ h₀ H => ⟨L.keep G hB hE₂ h₀ H.1, L.keepLend G K h₀ H.1 H.2⟩
  -- the identity operations
  have h₁ : ORuns costModel (P.viewAt P.passes.f1) I oracle (linEntry g f h w b) events bound ∧
      CallsLend costModel (P.viewAt P.passes.f1) I oracle (linEntry g f h w b) := by
    rw [Part.viewPre_eq] at O hL
    have e := Part.viewAt_f1 hC
    cases hid : P.o.idOps <;> simp only [hid] at e <;> rw [e]
    · exact step (OSim.id _ _) (OSim.Progress.id _ _) (OSim.keepsBoundary_id _ _) (OSim.keeps_id _ _) hE rfl ⟨O, hL⟩
    · exact step (OSim.idOps _ _) (OSim.Progress.idOps _ _) (OSim.keepsBoundary_idOps _ _) (OSim.keeps_idOps _ _)
        hE rfl ⟨O, hL⟩
  -- the branch pass
  have h₂ : ORuns costModel (P.viewAt P.passes.qb) I oracle (linEntry g f h w b) events bound ∧
      CallsLend costModel (P.viewAt P.passes.qb) I oracle (linEntry g f h w b) := by
    cases hb : Mod.branchesOn P.o
    · rw [(Part.facts hC).noBranch hb]
      exact step (OSim.id _ _) (OSim.Progress.id _ _) (OSim.keepsBoundary_id _ _) (OSim.keeps_id _ _) hE rfl h₁
    · have hc := RegAlloc.Branch.checked_of (P.branch_check hC hb hlin)
      exact step (Branch.osim hc I) (Branch.progress hc I) (Branch.keepsBoundary hc I) (Branch.keeps hc I) hE
        (Branch.osim_entry hc g f h w b) h₁
  -- the entry instructions: a quiet prefix, then a run related to the one without them
  let Vb := P.viewAt P.passes.qb
  obtain ⟨t₁, hr₁, hq₁, hc₁, hR₁⟩ := EntryCopy.osim_entry (costModel := costModel)
    (cp := P.copiesAt) (zs := P.zerosAt) (P := Vb) (I := I) (oracle := oracle) g f h w b hw
    (fun y hy _ => hz y hy)
  have h₃ := step (EntryCopy.osim P.copiesAt P.zerosAt Vb I) (EntryCopy.progress P.copiesAt P.zerosAt Vb I)
    (EntryCopy.keepsBoundary _ _ _ _) (EntryCopy.keeps _ _ _ _) hE hR₁ h₂
  have h₃' := And.intro (h₃.1.of_prefix hE hr₁ hq₁ (by rw [hc₁]; rfl)) (CallsLend.of_prefix hr₁ hq₁ h₃.2)
  -- the allocation
  obtain ⟨hck, hI'⟩ := Part.allocMoved hC hp hlen hI
  exact step (Alloc.osim hck hI') (Alloc.progress hck hI') (Alloc.keepsBoundary hck hI') (Alloc.keeps hck hI' hS) hE'
    (Alloc.osim_entry hA) h₃'

end Millipede.Comp.X64
