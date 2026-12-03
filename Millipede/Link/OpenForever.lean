module

public import Millipede.Link.OpenSim

@[expose] public section

/-!
# Open refinements along a run that never ends

An open refinement (`OSim`) may match a step of the source by no step of the target, so on its own
it says nothing about the target's run past the last state it relates. A progress index rules out
stuttering for ever: the relation is split by a natural number that drops at every step the
target does not match by a step of its own. With it the target's run follows the source's for
ever, so the target never gets stuck and its calls of imports meet their preconditions whenever the
source's do.

Theorem map:
- `orun_one`: a step that calls no import is a quiet run of one step.
- `OSim.advance`: from related states, the target's run grows or halts, by induction on the index.
- `OSim.reachRel`: the target's run reaches every length or halts at a state related to one of the
  source's run, with its calls covered; `OSim.reach` forgets the source's state.
- `OSim.forever`: the target's open run is never stuck and meets `CallsMeet`.
- `forever_of_prefix`, `forever_halted`: the same after a quiet prefix, and from a halted state.
-/

namespace Millipede.Comp.X64

open Lin (State Instr)
open Flat (Operand Frame Heap)

variable {costModel : CostModel} {oracle : Oracle}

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
first `N` steps covered, the runs reach related states with the target's run longer and covered,
or halted. The proof is by induction on the index: a call of an import and a step matched by a
step lengthen the target's run, and any other step lowers the index. -/
theorem advance (L : OSim costModel P P' I I') (G : L.Progress) {s₀ t₀ : State}
    (hC : CallsMeet costModel P I oracle s₀)
    (hrun : ∀ k, ∃ s, (osem costModel P I).run oracle s₀ k = some s) :
    ∀ (m k N : Nat) {s t : State}, G.idx m s t → (osem costModel P I).run oracle s₀ k = some s →
      (osem costModel P' I').run oracle t₀ N = some t → Covered costModel P' I' oracle t₀ N →
      ∃ k' N' s' t', (osem costModel P I).run oracle s₀ k' = some s' ∧
        (osem costModel P' I').run oracle t₀ N' = some t' ∧ L.R s' t' ∧
        Covered costModel P' I' oracle t₀ N' ∧ (N < N' ∨ t'.world.halted = true) := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m IH =>
  intro k N s t hI hk hr hcov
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
        by rw [Sem.run_add_of hr]; exact Sem.run_one hto, hR' hpk, ?_, .inl (by omega)⟩
      intro m' hm u im₂ args₂ d₂ hu huw hiu
      rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
      · exact hcov m' hm u im₂ args₂ d₂ hu huw hiu
      · rw [hr] at hu; cases hu
        rw [hi'] at hiu; cases hiu
        exact hp hpk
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
      have hcov' : Covered costModel P' I' oracle t₀ (N + n) := by
        intro m₂ hm u im₂ args₂ d₂ hu huw hiu
        by_cases hlt : m₂ < N
        · exact hcov m₂ hlt u im₂ args₂ d₂ hu huw hiu
        · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hlt)
          rw [Sem.run_add_of hr] at hu
          rw [hq e (by omega) u hu huw] at hiu; cases hiu
      rcases hn with hn | hm'
      · exact ⟨k + 1, N + n, s', t', hk', hr'', G.to_R hI', hcov', .inl (by omega)⟩
      · obtain ⟨k₂, N₂, s₂, t₂, h1, h2, h3, h4, h5⟩ := IH m' hm' (k + 1) (N + n) hI' hk' hr'' hcov'
        exact ⟨k₂, N₂, s₂, t₂, h1, h2, h3, h4, h5.imp (fun h => by omega) id⟩
  · -- a halted source: the target is halted too
    exact ⟨k, N, s, t, hk, hr, hR, hcov, .inr (by rw [L.world hR]; exact hw)⟩

/-- From related starts, with the source's run never stuck and its calls of imports on their
preconditions, the target's run reaches every length, or a halted state, at a state related to a
state of the source's run, with the target's calls covered up to it. The proof applies
`OSim.advance` until the target's run is long enough or halted. -/
theorem reachRel (L : OSim costModel P P' I I') (G : L.Progress) {s₀ t₀ : State} (h₀ : L.R s₀ t₀)
    (hC : CallsMeet costModel P I oracle s₀)
    (hrun : ∀ k, ∃ s, (osem costModel P I).run oracle s₀ k = some s) :
    ∀ B, ∃ k N s t, (osem costModel P I).run oracle s₀ k = some s ∧
      (osem costModel P' I').run oracle t₀ N = some t ∧ L.R s t ∧
      Covered costModel P' I' oracle t₀ N ∧ (B ≤ N ∨ t.world.halted = true)
  | 0 => ⟨0, 0, s₀, t₀, rfl, rfl, h₀, fun m hm => absurd hm (Nat.not_lt_zero _), .inl (Nat.le_refl _)⟩
  | B + 1 => by
    obtain ⟨k, N, s, t, hk, hr, hR, hcov, hB⟩ := reachRel L G h₀ hC hrun B
    by_cases hle : B + 1 ≤ N
    · exact ⟨k, N, s, t, hk, hr, hR, hcov, .inl hle⟩
    · rcases hB with hB | hh
      · obtain ⟨m, hI⟩ := G.of_R hR
        obtain ⟨k', N', s', t', h1, h2, h3, h4, h5⟩ := advance L G hC hrun m k N hI hk hr hcov
        exact ⟨k', N', s', t', h1, h2, h3, h4, h5.imp (fun h => by omega) id⟩
      · exact ⟨k, N, s, t, hk, hr, hR, hcov, .inr hh⟩

/-- From related starts, with the source's run never stuck and its calls of imports on their
preconditions, the target's run reaches every length with its calls covered, or a halted state,
by `OSim.reachRel`. -/
theorem reach (L : OSim costModel P P' I I') (G : L.Progress) {s₀ t₀ : State} (h₀ : L.R s₀ t₀)
    (hC : CallsMeet costModel P I oracle s₀)
    (hrun : ∀ k, ∃ s, (osem costModel P I).run oracle s₀ k = some s) (B : Nat) :
    ∃ N t, (osem costModel P' I').run oracle t₀ N = some t ∧
      Covered costModel P' I' oracle t₀ N ∧ (B ≤ N ∨ t.world.halted = true) := by
  obtain ⟨-, N, -, t, -, hr, -, hcov, hB⟩ := reachRel L G h₀ hC hrun B
  exact ⟨N, t, hr, hcov, hB⟩

/-- From related starts, with the source's open run never stuck and its calls of imports on their
preconditions, the target's open run is never stuck and its calls of imports meet their
preconditions, although the runs may never end. `OSim.reach` gives a covered run of the target of
every length, or one that halts, after which the run stays at the halted state. -/
theorem forever (L : OSim costModel P P' I I') (G : L.Progress) {s₀ t₀ : State} (h₀ : L.R s₀ t₀)
    (hC : CallsMeet costModel P I oracle s₀)
    (hrun : ∀ k, ∃ s, (osem costModel P I).run oracle s₀ k = some s) :
    CallsMeet costModel P' I' oracle t₀ ∧ ∀ n, ∃ t, (osem costModel P' I').run oracle t₀ n = some t := by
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
  refine ⟨fun n u im args d hu huw hiu => ?_, fun n => ?_⟩
  · obtain ⟨N, t, hr, hcov, hB⟩ := reach L G h₀ hC hrun (n + 1)
    rcases hB with hB | hh
    · exact hcov n (by omega) u im args d hu huw hiu
    · by_cases hlt : n < N
      · exact hcov n hlt u im args d hu huw hiu
      · obtain ⟨u', hu', he⟩ := hlen n N t hr (.inr hh)
        rw [hu] at hu'; cases hu'
        rw [he (by omega)] at huw; rw [hh] at huw; cases huw
  · obtain ⟨N, t, hr, -, hB⟩ := reach L G h₀ hC hrun n
    obtain ⟨u, hu, -⟩ := hlen n N t hr hB
    exact ⟨u, hu⟩

end OSim

end Millipede.Comp.X64
