module

public import Millipede.Link.OpenDet

@[expose] public section

/-!
# Refinements of one open call

A pass that rewrites a module's functions must keep each call of a function that a caller outside
the module makes, in the module's open semantics, where a call of an import runs the import's
meaning in one step. An open refinement `OSim P P' I I'` is a relation of the states of `P` under
the imports `I` and those of `P'` under the imports `I'` that each step of `P` keeps. A step that is
not a call of an import is matched by zero or more steps of `P'` that call no import, and a call of
an import is matched by a call of an import of `I'` that charges no more and whose precondition
holds when the source's does. Related states have the same world and memory, and when `P` returns
from the function it entered, `P'` does too, with the same returned words. Nothing in the relation
refers to a program's initial state, so it applies to an open call that starts at any pair of
related entries.

Theorem map:
- `ostep_of_quiet` and `orun_of_lin`: a run of Lin that calls no import is a run of the open
  semantics.
- `OSim.steps`: a run of `P` that calls no import is matched by a run of `P'` that calls none.
- `OSim.trans`: two open refinements in sequence are one, from `OSim.steps`.
- `OSim.follow`: each state of an open run of `P` from related entries is related to a state of
  the open run of `P'`, whose clock has advanced no more, and the calls of imports that `P'` made
  before it are matched by calls of `P`, so they meet the imports' preconditions when those of `P`
  do.
- `OSim.oreturns` and `OSim.callsMeet`: from related entries, an open call of `P` that ends gives
  an open call of `P'` that ends with the same outcome no later, and whose calls of imports meet
  their preconditions when those of `P` do. Both follow from `OSim.follow`, through
  `OSim.oreturns_pre` and `OSim.callsMeet_pre`, which start `P'` after a run that calls no import
  and does not tick, as a pass that puts instructions at a function's entry needs.
- `oreturns_halted`: an open call entered in a halted world stops at its entry.
-/

namespace Millipede.Comp.X64

open Lin (State Instr)
open Flat (Operand Frame Heap)

variable {costModel : CostModel} {oracle : Oracle}

/-- The first `n` states of the open run of `P` from `t` that are running call no import. -/
def Quiet (costModel : CostModel) (P : Lin.Prog) (I : ImpMap) (oracle : Oracle) (t : State)
    (n : Nat) : Prop :=
  ∀ m < n, ∀ u, (osem costModel P I).run oracle t m = some u → u.world.halted = false →
    impAt P I u = none

theorem Quiet.zero {P : Lin.Prog} {I : ImpMap} (t : State) : Quiet costModel P I oracle t 0 :=
  fun _ h => absurd h (Nat.not_lt_zero _)

/-- A quiet run followed by a quiet run is quiet. -/
theorem Quiet.append {P : Lin.Prog} {I : ImpMap} {t t₁ : State} {a b : Nat}
    (ha : Quiet costModel P I oracle t a) (hr : (osem costModel P I).run oracle t a = some t₁)
    (hb : Quiet costModel P I oracle t₁ b) : Quiet costModel P I oracle t (a + b) := by
  intro m hm u hu hw
  by_cases hlt : m < a
  · exact ha m hlt u hu hw
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hlt)
    rw [Sem.run_add_of hr] at hu
    exact hb d (by omega) u hu hw

/-- A state that calls no import when it runs steps in the open semantics as in Lin. -/
theorem ostep_of_quiet {P : Lin.Prog} {I : ImpMap} {s : State}
    (h : s.world.halted = false → impAt P I s = none) :
    ostep costModel P I oracle s = Lin.step costModel P oracle s := by
  cases hw : s.world.halted
  · simp [ostep, hw, h hw]
  · simp [ostep, Lin.step, hw]

/-- A run of Lin whose running states call no import is a quiet run of the open semantics. -/
theorem orun_of_lin {P : Lin.Prog} {I : ImpMap} : ∀ (n : Nat) {t t' : State},
    (Lin.sem costModel P).run oracle t n = some t' →
    (∀ m < n, ∀ u, (Lin.sem costModel P).run oracle t m = some u → u.world.halted = false →
      impAt P I u = none) →
    (osem costModel P I).run oracle t n = some t' ∧ Quiet costModel P I oracle t n
  | 0, _, _, h, _ => ⟨h, Quiet.zero _⟩
  | n + 1, t, t', h, hq => by
    rw [Sem.run_succ] at h
    cases h₁ : Lin.step costModel P oracle t with
    | none => simp [h₁] at h
    | some t₁ =>
      simp only [h₁, Option.bind_some] at h
      have ho : ostep costModel P I oracle t = some t₁ := by
        rw [ostep_of_quiet (hq 0 (Nat.zero_lt_succ _) t rfl)]; exact h₁
      have hr1 : (osem costModel P I).run oracle t 1 = some t₁ := Sem.run_one ho
      obtain ⟨hr, hq'⟩ := orun_of_lin n h fun m hm u hu => hq (m + 1) (by omega) u (by
        rw [Sem.run_succ]; show (Lin.step costModel P oracle t).bind _ = _; rw [h₁]; exact hu)
      have hq1 : Quiet costModel P I oracle t 1 := fun m hm u hu hw => by
        obtain rfl : m = 0 := by omega
        cases hu; exact hq 0 (Nat.zero_lt_succ _) _ rfl hw
      rw [Nat.add_comm]
      exact ⟨by rw [Sem.run_add_of hr1]; exact hr, hq1.append hr1 hq'⟩

/-- An open refinement of `P` by `P'` under the imports `I`, with the cost model `costModel`: a
relation of states under which each step of the open semantics of `P` is
matched by the open semantics of `P'`. It is proof-only evidence apart from the relation `R`. -/
structure OSim (costModel : CostModel) (P P' : Lin.Prog) (I I' : ImpMap) where
  /-- the relation of a state of `P` and a state of `P'` -/
  R : State → State → Prop
  /-- related states have the same world -/
  world : ∀ {s t}, R s t → t.world = s.world
  /-- related states have the same memory -/
  mem : ∀ {s t}, R s t → t.mem = s.mem
  /-- related states have counted as many calls of the stack oracle, so a counted call of `P` is
  one of `P'`, imports included -/
  calls : ∀ {s t}, R s t → t.blocks.calls = s.blocks.calls
  /-- a step of `P` that calls no import is matched by a quiet run of `P'`, maybe empty, whose
  clock advances no more -/
  step : ∀ {oracle s t s'}, R s t → s.world.halted = false → impAt P I s = none →
    Lin.step costModel P oracle s = some s' →
    ∃ t' n, (osem costModel P' I').run oracle t n = some t' ∧ Quiet costModel P' I' oracle t n ∧
      R s' t' ∧ t'.clock + s.clock ≤ t.clock + s'.clock
  /-- a call of an import is matched by a call of an import of `I'` whose clock advances no more and
  whose precondition holds when the source's does; the states after the two calls are related when
  the source's call meets the import's precondition, outside which the import's meaning is not the
  callee's -/
  call : ∀ {oracle s t im args d}, R s t → s.world.halted = false → impAt P I s = some (im, args, d) →
    ∃ im' args' d', impAt P' I' t = some (im', args', d') ∧
      (im.pre oracle (args.map (Operand.eval s.frame)) s.mem s.world →
        R (im.exec oracle args d s) (im'.exec oracle args' d' t)) ∧
      (im'.exec oracle args' d' t).clock + s.clock ≤ t.clock + (im.exec oracle args d s).clock ∧
      (im.pre oracle (args.map (Operand.eval s.frame)) s.mem s.world →
        im'.pre oracle (args'.map (Operand.eval t.frame)) t.mem t.world)
  /-- a return from the function entered is matched by one with the same returned words -/
  ret : ∀ {s t fn}, R s t → s.world.halted = false → s.stack = [] → P.funs[s.fn]? = some fn →
    fn.code[s.pc]? = some .ret →
    ∃ fn', t.stack = [] ∧ P'.funs[t.fn]? = some fn' ∧ fn'.code[t.pc]? = some .ret ∧
      fn'.ret.map (·.eval t.frame) = fn.ret.map (·.eval s.frame)

/-- Two calls of one import from states with the same memory and world and the same argument words
charge the same cost, and meet the import's precondition together. A pass that keeps each call of
an import discharges the clock and precondition parts of `OSim.call` with it. -/
theorem Imp.exec_same {s t : State} {im : Imp} {args args' : List Operand} {d d' : Nat}
    (hm : t.mem = s.mem) (hw : t.world = s.world)
    (he : args'.map (Operand.eval t.frame) = args.map (Operand.eval s.frame)) :
    (im.exec oracle args' d' t).clock + s.clock ≤ t.clock + (im.exec oracle args d s).clock ∧
      (im.pre oracle (args.map (Operand.eval s.frame)) s.mem s.world →
        im.pre oracle (args'.map (Operand.eval t.frame)) t.mem t.world) :=
  ⟨by simp only [Imp.exec, he, hm, hw]; omega, fun h => by rw [he, hm, hw]; exact h⟩

namespace OSim

variable {P P' P'' : Lin.Prog} {I I' I'' : ImpMap}

/-- A quiet run of `P` is matched by a quiet run of `P'` whose clock advances no more. -/
theorem steps (L : OSim costModel P P' I I') : ∀ (n : Nat) {s t s' : State}, L.R s t →
    (osem costModel P I).run oracle s n = some s' → Quiet costModel P I oracle s n →
    ∃ t' n', (osem costModel P' I').run oracle t n' = some t' ∧ Quiet costModel P' I' oracle t n' ∧
      L.R s' t' ∧ t'.clock + s.clock ≤ t.clock + s'.clock
  | 0, _, t, _, hR, h, _ => by cases h; exact ⟨t, 0, rfl, Quiet.zero _, hR, Nat.le_refl _⟩
  | n + 1, s, t, s', hR, h, hq => by
    rw [Sem.run_succ] at h
    cases h₁ : ostep costModel P I oracle s with
    | none => simp [osem, h₁] at h
    | some s₁ =>
      simp only [osem, h₁, Option.bind_some] at h
      have hr1 : (osem costModel P I).run oracle s 1 = some s₁ := Sem.run_one h₁
      have hq' : Quiet costModel P I oracle s₁ n := fun m hm u hu hw =>
        hq (1 + m) (by omega) u (by rw [Sem.run_add_of hr1]; exact hu) hw
      -- the first step: a halted state stutters, and a running one steps as in Lin
      obtain ⟨t₁, n₁, hr₁, hq₁, hR₁, hc₁⟩ : ∃ t₁ n₁, (osem costModel P' I').run oracle t n₁ = some t₁ ∧
          Quiet costModel P' I' oracle t n₁ ∧ L.R s₁ t₁ ∧ t₁.clock + s.clock ≤ t.clock + s₁.clock := by
        cases hw : s.world.halted
        · have hi := hq 0 (Nat.zero_lt_succ _) s rfl hw
          rw [ostep_of_quiet (fun _ => hi)] at h₁
          exact L.step hR hw hi h₁
        · simp [ostep, hw] at h₁; subst h₁
          exact ⟨t, 0, rfl, Quiet.zero _, hR, Nat.le_refl _⟩
      obtain ⟨t', n', hr', hq'', hR', hc'⟩ := steps L n hR₁ h hq'
      exact ⟨t', n₁ + n', by rw [Sem.run_add_of hr₁]; exact hr', hq₁.append hr₁ hq'', hR', by omega⟩

/-- Two open refinements in sequence are one, whose relation passes through a state of the
middle program. -/
def trans (L₁ : OSim costModel P P' I I') (L₂ : OSim costModel P' P'' I' I'') :
    OSim costModel P P'' I I'' where
  R s u := ∃ t, L₁.R s t ∧ L₂.R t u
  world := fun ⟨_, h₁, h₂⟩ => (L₂.world h₂).trans (L₁.world h₁)
  mem := fun ⟨_, h₁, h₂⟩ => (L₂.mem h₂).trans (L₁.mem h₁)
  calls := fun ⟨_, h₁, h₂⟩ => (L₂.calls h₂).trans (L₁.calls h₁)
  step := fun ⟨t, h₁, h₂⟩ hw hi hs => by
    obtain ⟨t', n, hr, hq, hR₁, hc₁⟩ := L₁.step h₁ hw hi hs
    obtain ⟨u', n', hr', hq', hR₂, hc₂⟩ := L₂.steps n h₂ hr hq
    exact ⟨u', n', hr', hq', ⟨t', hR₁, hR₂⟩, by omega⟩
  call := fun ⟨t, h₁, h₂⟩ hw hi => by
    obtain ⟨im', args', d', hi', hR₁, hc₁, hp₁⟩ := L₁.call h₁ hw hi
    obtain ⟨im'', args'', d'', hi'', hR₂, hc₂, hp₂⟩ := L₂.call h₂ (by rw [L₁.world h₁]; exact hw) hi'
    exact ⟨im'', args'', d'', hi'', fun h => ⟨_, hR₁ h, hR₂ (hp₁ h)⟩, by omega, fun h => hp₂ (hp₁ h)⟩
  ret := fun ⟨t, h₁, h₂⟩ hw hst hf hi => by
    obtain ⟨fn', hst', hf', hi', he⟩ := L₁.ret h₁ hw hst hf hi
    obtain ⟨fn'', hst'', hf'', hi'', he'⟩ := L₂.ret h₂ (by rw [L₁.world h₁]; exact hw) hst' hf' hi'
    exact ⟨fn'', hst'', hf'', hi'', he'.trans he⟩

/-- The calls of imports that the open run of `P'` from `t₀` makes in its first `N` steps meet the
imports' preconditions. -/
def Covered (costModel : CostModel) (P' : Lin.Prog) (I : ImpMap) (oracle : Oracle) (t₀ : State)
    (N : Nat) : Prop :=
  ∀ m < N, ∀ u im args d, (osem costModel P' I).run oracle t₀ m = some u → u.world.halted = false →
    impAt P' I u = some (im, args, d) → im.pre oracle (args.map (Operand.eval u.frame)) u.mem u.world

/-- Each state of the open run of `P` from `s₀` is related to a state of the open run of `P'` from
`t₀` when the two starts are related and the calls of imports that the run of `P` makes meet their
preconditions, the clock of `P'` having advanced no more, and the calls of imports that the run of
`P'` made before that state meet theirs too. The proof follows the run of `P` step by step: a call
of an import is matched by the same call, and any other step by a quiet run of `P'`. -/
theorem follow (L : OSim costModel P P' I I') {s₀ t₀ : State} (h₀ : L.R s₀ t₀)
    (hC : CallsMeet costModel P I oracle s₀) :
    ∀ (k : Nat) {s : State}, (osem costModel P I).run oracle s₀ k = some s →
      ∃ t N, (osem costModel P' I').run oracle t₀ N = some t ∧ L.R s t ∧
        t.clock + s₀.clock ≤ t₀.clock + s.clock ∧ Covered costModel P' I' oracle t₀ N
  | 0, s, h => by
    cases h
    exact ⟨t₀, 0, rfl, h₀, Nat.le_refl _, fun m hm => absurd hm (Nat.not_lt_zero _)⟩
  | k + 1, s', h => by
    rw [Sem.run_succ_right] at h
    cases hk : (osem costModel P I).run oracle s₀ k with
    | none => rw [hk] at h; cases h
    | some s =>
      rw [hk] at h
      change ostep costModel P I oracle s = some s' at h
      obtain ⟨t, N, hr, hR, hc, hcov⟩ := follow L h₀ hC k hk
      cases hw : s.world.halted
      · cases hi : impAt P I s with
        | some x =>
          -- a call of an import: `P'` makes the same call
          obtain ⟨im, args, d⟩ := x
          obtain ⟨im', args', d', hi', hR', hc', hp⟩ := L.call hR hw hi
          have htw : t.world.halted = false := by rw [L.world hR]; exact hw
          simp only [ostep, hw, hi, Bool.false_eq_true, ite_false] at h; cases h
          have hto : ostep costModel P' I' oracle t = some (im'.exec oracle args' d' t) := by
            simp [ostep, htw, hi']
          have hpk := hC k s im args d hk hw hi
          refine ⟨_, N + 1, by rw [Sem.run_add_of hr]; exact Sem.run_one hto, hR' hpk, by omega, ?_⟩
          intro m hm u im₂ args₂ d₂ hu huw hiu
          rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
          · exact hcov m hm u im₂ args₂ d₂ hu huw hiu
          · rw [hr] at hu; cases hu
            rw [hi'] at hiu; cases hiu
            exact hp hpk
        | none =>
          -- any other step: a quiet run of `P'`
          rw [ostep_of_quiet (fun _ => hi)] at h
          obtain ⟨t', n, hr', hq, hR', hc'⟩ := L.step hR hw hi h
          refine ⟨t', N + n, by rw [Sem.run_add_of hr]; exact hr', hR', by omega, ?_⟩
          intro m hm u im₂ args₂ d₂ hu huw hiu
          by_cases hlt : m < N
          · exact hcov m hlt u im₂ args₂ d₂ hu huw hiu
          · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hlt)
            rw [Sem.run_add_of hr] at hu
            rw [hq e (by omega) u hu huw] at hiu; cases hiu
      · -- a halted state stutters
        simp [ostep, hw] at h; subst h
        exact ⟨t, N, hr, hR, hc, hcov⟩

/-- A related state of a state where an open run stops is one where the run of `P'` stops. -/
theorem final (L : OSim costModel P P' I I') {s t : State} (hR : L.R s t) (hs : OFinal P s) :
    OFinal P' t := by
  rcases hs with hh | ⟨fn, hst, hf, hi⟩
  · exact .inl (by rw [L.world hR]; exact hh)
  · cases hw : s.world.halted
    · obtain ⟨fn', hst', hf', hi', -⟩ := L.ret hR hw hst hf hi
      exact .inr ⟨fn', hst', hf', hi'⟩
    · exact .inl (by rw [L.world hR]; exact hw)

/-- When the open run of `P'` from an entry reaches without ticking a state related to an entry of
`P`, an open call of `P` that ends gives an open call of `P'` that ends with the same outcome, after
ticks worth no more, when the calls of imports of `P` meet their preconditions. A pass that puts
instructions at a function's entry runs them first. -/
theorem oreturns_pre (L : OSim costModel P P' I I') {g g' : Nat} {f f' : Frame} {h : Heap} {w : World} {b : Blocks}
    {o : Outcome} {clk n₀ : Nat} {t₁ : State}
    (hpre : (osem costModel P' I').run oracle (linEntry g' f' h w b) n₀ = some t₁) (hc₁ : t₁.clock = 0)
    (h₀ : L.R (linEntry g f h w b) t₁) (hret : OReturns costModel P I oracle g f h w b o clk)
    (hC : CallsMeet costModel P I oracle (linEntry g f h w b)) :
    ∃ clk', clk' ≤ clk ∧ OReturns costModel P' I' oracle g' f' h w b o clk' := by
  obtain ⟨n, s, hr, hclk, hmem, hwo, hend⟩ := hret
  obtain ⟨t, N, hr', hR, hc, -⟩ := L.follow h₀ hC n hr
  simp only [linEntry] at hc
  refine ⟨t.clock, by omega, n₀ + N, t, by rw [Sem.run_add_of hpre]; exact hr', rfl, by rw [L.mem hR]; exact hmem,
    by rw [L.world hR]; exact hwo, ?_⟩
  rcases hend with hh | ⟨fn, hst, hf, hi, hrets⟩
  · exact .inl (by rw [L.world hR]; exact hh)
  · cases hw : s.world.halted
    · obtain ⟨fn', hst', hf', hi', he⟩ := L.ret hR hw hst hf hi
      exact .inr ⟨fn', hst', hf', hi', by rw [he]; exact hrets⟩
    · exact .inl (by rw [L.world hR]; exact hw)

/-- From related entries, an open call of `P` that ends with its calls of imports meeting their
preconditions gives an open call of `P'` that ends with the same outcome, after ticks worth no
more. -/
theorem oreturns (L : OSim costModel P P' I I') {g g' : Nat} {f f' : Frame} {h : Heap} {w : World} {b : Blocks}
    {o : Outcome} {clk : Nat} (h₀ : L.R (linEntry g f h w b) (linEntry g' f' h w b))
    (hret : OReturns costModel P I oracle g f h w b o clk)
    (hC : CallsMeet costModel P I oracle (linEntry g f h w b)) :
    ∃ clk', clk' ≤ clk ∧ OReturns costModel P' I' oracle g' f' h w b o clk' :=
  L.oreturns_pre (n₀ := 0) rfl rfl h₀ hret hC

/-- When the open run of `P'` from an entry reaches by a quiet run a state related to an entry of
`P`, and an open call of `P` ends with its calls of imports meeting their preconditions, the calls of
imports of the open run of `P'` meet them too. Up to the end each call of `P'` is matched by a call
of `P`, and after it the run of `P'` stays where it stopped. -/
theorem callsMeet_pre (L : OSim costModel P P' I I') {g g' : Nat} {f f' : Frame} {h : Heap} {w : World} {b : Blocks}
    {o : Outcome} {clk n₀ : Nat} {t₁ : State}
    (hpre : (osem costModel P' I').run oracle (linEntry g' f' h w b) n₀ = some t₁)
    (hq : Quiet costModel P' I' oracle (linEntry g' f' h w b) n₀)
    (h₀ : L.R (linEntry g f h w b) t₁)
    (hret : OReturns costModel P I oracle g f h w b o clk)
    (hC : CallsMeet costModel P I oracle (linEntry g f h w b)) :
    CallsMeet costModel P' I' oracle (linEntry g' f' h w b) := by
  obtain ⟨n, s, hr, -, -, -, hend⟩ := hret
  obtain ⟨t, N, hr', hR, -, hcov⟩ := L.follow h₀ hC n hr
  have hft : OFinal P' t :=
    L.final hR (hend.imp id fun ⟨fn, a, b, c, _⟩ => ⟨fn, a, b, c⟩)
  intro m u im args d hu huw hiu
  -- the quiet start calls no import
  by_cases hm0 : m < n₀
  · rw [hq m hm0 u hu huw] at hiu; cases hiu
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hm0)
  rw [Sem.run_add_of hpre] at hu
  by_cases hlt : m < N
  · exact hcov m hlt u im args d hu huw hiu
  · -- past the end the run of `P'` stays at a state where it stops, which calls no import
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hlt)
    rw [Sem.run_add_of hr'] at hu
    obtain rfl := orun_from_final hft hu
    rcases hft with hh | ⟨fn, -, hf, hi⟩
    · rw [hh] at huw; cases huw
    · simp [impAt, hf, hi] at hiu

/-- From related entries, when an open call of `P` ends and its calls of imports meet their
preconditions, the calls of imports of the open run of `P'` meet them too. -/
theorem callsMeet (L : OSim costModel P P' I I') {g g' : Nat} {f f' : Frame} {h : Heap} {w : World} {b : Blocks}
    {o : Outcome} {clk : Nat} (h₀ : L.R (linEntry g f h w b) (linEntry g' f' h w b))
    (hret : OReturns costModel P I oracle g f h w b o clk)
    (hC : CallsMeet costModel P I oracle (linEntry g f h w b)) :
    CallsMeet costModel P' I' oracle (linEntry g' f' h w b) :=
  L.callsMeet_pre (n₀ := 0) rfl (Quiet.zero _) h₀ hret hC

end OSim

/-- An open call entered in a halted world stops at its entry, so an open call of any program
entered in the same halted world, heap and world ends with the same outcome and clock and calls no
import. -/
theorem oreturns_halted {P P' : Lin.Prog} {I I' : ImpMap} {g g' : Nat} {f f' : Frame} {h : Heap}
    {w : World} {b : Blocks} {o : Outcome} {clk : Nat} (hw : w.halted = true)
    (hret : OReturns costModel P I oracle g f h w b o clk) :
    OReturns costModel P' I' oracle g' f' h w b o clk ∧ CallsMeet costModel P' I' oracle (linEntry g' f' h w b) := by
  obtain ⟨n, s, hr, hclk, hmem, hwo, -⟩ := hret
  obtain rfl := orun_from_final (Or.inl hw) hr
  refine ⟨⟨0, _, rfl, hclk, hmem, hwo, .inl hw⟩, fun m u im args d hu huw _ => ?_⟩
  obtain rfl := orun_from_final (P := P') (Or.inl hw) hu
  simp [linEntry, hw] at huw

end Millipede.Comp.X64
