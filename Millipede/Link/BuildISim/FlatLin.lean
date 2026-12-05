module

public import Millipede.Link.OpenLin
public import Millipede.Link.FlatOpen
public import Millipede.Compile.LinearizeProof
public import Millipede.Compile.LowerSim

@[expose] public section

/-!
# One call from Flat to Lin

The linearization's simulation relates a whole Flat program to its Lin program from their initial
states. A call of one exported function starts instead at the function's entry with an empty Lin
stack, which `LinReturns` runs until the function's `ret`. This module lifts a Flat run of the
function's body to that Lin call. The Flat body runs with one pending return, and the Lin call is
matched by the same call run on top of one extra activation, which returns to a self-jump. A
compiled program need not have a self-jump, so the lift runs in the program with one appended
self-jump function, whose runs that end are runs of the program itself. Running Lin on top of an extra activation does what running it alone does, until the
call returns, so the Lin call returns with the Flat run's frame, memory, world and clock.

The lift is proved once for the open semantics of a module, in which a call of an import runs the
import's meaning in one step, both in Flat (`onext`, keyed by the callee's name) and in Lin (`osem`,
keyed by the function's number). The two sides call the same imports when `ImpsMatch` holds.

Theorem map:
- `ostep_of_none`, `orun_eq_run` and `NoCall.orun`: Lin steps that make no call of an import are
  open steps.
- `osim_step` and `orel_run`: from related states, `n` open Flat steps whose accesses lie in live
  blocks are matched by open Lin steps to a related state. A Flat call of an import is matched
  by the Lin call of the same import, and every other step by `sim_step_path`, whose Lin steps make
  no call unless the Flat step is a call. Every Lin state at a call of an import is related to a
  Flat state at a call of the same import.
- `rel_entry`: a Flat state that runs a function's body with one pending return is related to the
  function's Lin entry on top of an activation at a self-jump, from `EntryCode`.
- `ostep_under_inv`, `ostep_under`, `orun_under` and `run_strip`: an open run on top of an extra
  activation is the run without it, until the run returns past it, which `jmpSelf_run` shows does
  not happen when the run ends inside the call.
- `withSpin_strip`, `OReturns.ofSpin` and `CallsMeet.ofSpin`: a run of `P.withSpin` that ends is
  a run of `P`, because a run that enters the appended self-jump spins there; `EntryCode.spin` and
  `ImpsMatch.spin` carry the lift's premises to `P.withSpin`.
- `call_orun`, `call_oreturns` and `call_callsMeet`: an open Flat run of the body that halts or
  returns gives `OReturns` with its outcome, and every call of an import of the open Lin call is one
  of the Flat run (`ImpCallsFrom`), so it meets `CallsMeet` when the Flat run's calls of imports meet
  their preconditions. From `rel_entry`, `orel_run`, `MatchK.unjmp` and `run_strip` in
  `P.withSpin`.
- `entryCode_linearizeTab`: `EntryCode` holds of a function of the table of a linearized
  program.
-/

namespace Millipede.Lin

open Flat (Stmt Kont Operand)
open Flat.Tab (hoistS)
open Millipede.Comp.X64 (LinReturns linEntry Outcome ImpMap Imp impAt ostep osem OReturns CallsMeet
  impAt_eq_some Imp.exec Imp.flatExec impCall onext onextN onext_imp onext_exec1 onextN_closed)

/-- State `s` with activation `a` added below its stack. This is data. -/
def State.under (s : State) (a : Act) : State := { s with stack := s.stack ++ [a] }

section Run

variable {costModel : CostModel} {P : Prog} {oracle : Oracle}

/-- A step on top of an extra activation `a` is the step without it, unless the state returns
past the bottom of its stack, in which case it resumes `a` with an empty stack. -/
theorem step_under_inv {s x : State} (a : Act) (h : step costModel P oracle (s.under a) = some x) :
    (∃ s1, step costModel P oracle s = some s1 ∧ x = s1.under a) ∨
      (x.fn = a.fn ∧ x.pc = a.pc ∧ x.stack = [] ∧ x.world = s.world ∧ s.world.halted = false) := by
  unfold step at h ⊢
  simp only [State.under] at h ⊢
  by_cases hw : s.world.halted = true
  · simp only [hw, ite_true, Option.some.injEq] at h ⊢
    exact Or.inl ⟨_, rfl, h.symm⟩
  · simp only [hw, Bool.false_eq_true, ite_false] at h ⊢
    cases hf : P.funs[s.fn]? with
    | none => simp [hf] at h
    | some fn =>
      cases hi : fn.code[s.pc]? with
      | none => simp [hf, hi] at h
      | some i =>
        simp only [hf, hi] at h ⊢
        cases hm : i.memOk s.blocks s.frame with
        | false => simp [hm] at h
        | true =>
          simp only [hm, ite_true] at h ⊢
          cases i <;> simp only [exec, Option.some.injEq] at h ⊢
          case ret =>
            cases hs : s.stack with
            | nil =>
              simp only [hs, List.nil_append, Option.some.injEq] at h
              subst h; exact Or.inr ⟨rfl, rfl, rfl, rfl, trivial⟩
            | cons b st =>
              simp only [hs, List.cons_append, Option.some.injEq] at h
              subst h; exact Or.inl ⟨_, rfl, rfl⟩
          all_goals (subst h; exact Or.inl ⟨_, rfl, rfl⟩)

end Run

/-! ## The open semantics on top of an extra activation -/

section Open

variable {costModel : CostModel} {P : Prog} {I : ImpMap} {oracle : Oracle}

/-- A state that is not at a call of an import steps in the open semantics as in Lin. -/
theorem ostep_of_none {s : State} (h : impAt P I s = none) :
    ostep costModel P I oracle s = step costModel P oracle s := by
  unfold ostep
  by_cases hw : s.world.halted = true
  · simp only [hw, ite_true]; exact (step_halted costModel P oracle s hw).symm
  · simp only [hw, Bool.false_eq_true, ite_false, h]

/-- A state at a call of an import is at a call instruction. -/
theorem atCall_of_impAt {u : State} {x : Imp × List Operand × Nat} (h : impAt P I u = some x) :
    AtCall P u := by
  obtain ⟨im, args, d⟩ := x
  obtain ⟨fn, g, hf, hc, -⟩ := impAt_eq_some.1 h
  obtain ⟨hl, he⟩ := List.getElem?_eq_some_iff.1 hc
  exact ⟨g, args, d, fn, hf, _, by rw [List.drop_eq_getElem_cons hl, he]; rfl⟩

/-- The open run from `t` is the Lin run for its first `n` steps when no running state among them
is at a call of an import. -/
theorem orun_eq_run {t : State} {n : Nat}
    (h : ∀ m u, m < n → Steps costModel P oracle t m u → u.world.halted = false →
      impAt P I u = none) :
    ∀ m, m ≤ n → (osem costModel P I).run oracle t m = (sem costModel P).run oracle t m
  | 0, _ => rfl
  | m + 1, hm => by
    rw [Millipede.Comp.X64.Sem.run_succ_right, Millipede.Comp.X64.Sem.run_succ_right, orun_eq_run h m (by omega)]
    cases hu : (sem costModel P).run oracle t m with
    | none => rfl
    | some u =>
      show ostep costModel P I oracle u = step costModel P oracle u
      by_cases hw : u.world.halted = true
      · simp [ostep, hw, step_halted costModel P oracle u hw]
      · exact ostep_of_none (h m u (by omega) hu (by simpa using hw))

/-- Lin steps that make no call are open steps. -/
theorem NoCall.orun {t : State} {n : Nat} (h : NoCall costModel P oracle t n) :
    ∀ m, m ≤ n → (osem costModel P I).run oracle t m = (sem costModel P).run oracle t m :=
  orun_eq_run fun m u hm hu hw => by
    cases hx : impAt P I u with
    | none => rfl
    | some x => exact absurd (atCall_of_impAt hx) (h m u hm hu hw)

/-- An open step on top of an extra activation `a` is the open step without it, unless the state
returns past the bottom of its stack, in which case it resumes `a` with an empty stack. -/
theorem ostep_under_inv {s x : State} (a : Act) (h : ostep costModel P I oracle (s.under a) = some x) :
    (∃ s1, ostep costModel P I oracle s = some s1 ∧ x = s1.under a) ∨
      (x.fn = a.fn ∧ x.pc = a.pc ∧ x.stack = [] ∧ x.world = s.world ∧ s.world.halted = false) := by
  have himp : impAt P I (s.under a) = impAt P I s := rfl
  cases hi : impAt P I s with
  | none =>
    rw [ostep_of_none (by rw [himp, hi])] at h
    rcases step_under_inv a h with ⟨s1, h1, rfl⟩ | hr
    · exact Or.inl ⟨s1, by rw [ostep_of_none hi]; exact h1, rfl⟩
    · exact Or.inr hr
  | some y =>
    obtain ⟨im, args, d⟩ := y
    left
    by_cases hw : s.world.halted = true
    · have hw2 : (s.under a).world.halted = true := hw
      simp only [ostep, hw2, ite_true, Option.some.injEq] at h
      exact ⟨s, by simp only [ostep, hw, ite_true], h.symm⟩
    · have hw3 : s.world.halted = false := by simpa using hw
      have hw2 : (s.under a).world.halted = false := hw3
      simp only [ostep, hw2, Bool.false_eq_true, ite_false, himp, hi, Option.some.injEq] at h
      exact ⟨im.exec oracle args d s, by simp only [ostep, hw3, Bool.false_eq_true, ite_false, hi],
        by rw [← h]; rfl⟩

/-- An open step is also the step on top of an extra activation `a`. -/
theorem ostep_under {s s1 : State} (a : Act) (h : ostep costModel P I oracle s = some s1) :
    ostep costModel P I oracle (s.under a) = some (s1.under a) := by
  have himp : impAt P I (s.under a) = impAt P I s := rfl
  cases hi : impAt P I s with
  | none =>
    rw [ostep_of_none (by rw [himp, hi])]
    rw [ostep_of_none hi] at h
    exact Millipede.Comp.X64.step_lift [a] 0 h
  | some y =>
    obtain ⟨im, args, d⟩ := y
    unfold ostep at h ⊢
    by_cases hw : s.world.halted = true
    · have hw2 : (s.under a).world.halted = true := hw
      simp only [hw, ite_true, Option.some.injEq] at h
      rw [← h]; simp only [hw2, ite_true]
    · have hw3 : s.world.halted = false := by simpa using hw
      have hw2 : (s.under a).world.halted = false := hw3
      simp only [hw2, hw3, Bool.false_eq_true, ite_false, himp, hi, Option.some.injEq] at h ⊢
      rw [← h]; rfl

/-- An open run is also the run on top of an extra activation `a`. -/
theorem orun_under (a : Act) :
    ∀ (n : Nat) (s u : State), (osem costModel P I).run oracle s n = some u →
      (osem costModel P I).run oracle (s.under a) n = some (u.under a)
  | 0, _, _, h => by cases h; rfl
  | n + 1, s, u, h => by
    rw [Sem.run_succ] at h ⊢
    cases hs : ostep costModel P I oracle s with
    | none => simp [osem, hs] at h
    | some s₁ =>
      simp only [osem, hs, Option.bind_some] at h
      simp only [osem, ostep_under a hs, Option.bind_some]
      exact orun_under a n s₁ u h

/-- An open run from a halted state stays there. -/
theorem orun_halted {s : State} (hw : s.world.halted = true) :
    ∀ (n : Nat) (u : State), (osem costModel P I).run oracle s n = some u → u = s :=
  fun n _ h => by rw [Comp.X64.ostep_run_halted hw n] at h; exact (Option.some.inj h).symm

/-- A running state at a self-jump with an empty stack keeps its empty stack and its world in the
open run. -/
theorem jmpSelf_run {f pc : Nat} (hJ : CodeAt P f pc [.jmp pc]) :
    ∀ (n : Nat) (x u : State), x.fn = f → x.pc = pc → x.stack = [] → x.world.halted = false →
      (osem costModel P I).run oracle x n = some u → u.stack = [] ∧ u.world = x.world
  | 0, x, u, _, _, hs, _, h => by cases h; exact ⟨hs, rfl⟩
  | n + 1, x, u, hf, hp, hs, hw, h => by
    obtain ⟨fn, hfn, hi⟩ := hJ.fetch1
    have h1 : ostep costModel P I oracle x = some { x with pc := pc } := by
      rw [ostep_of_none (by simp only [impAt, hf, hp, hfn, hi]),
        step_fetch hw (by rw [hf]; exact hfn) (by rw [hp]; exact hi) rfl]; rfl
    rw [Sem.run_succ] at h
    simp only [osem, h1, Option.bind_some] at h
    have hx : ({ x with pc := pc } : State) = x := by subst hp; rfl
    rw [hx] at h
    exact jmpSelf_run hJ n x u hf hp hs hw h

/-- An open run on top of an extra activation `a` at a self-jump, which ends with a nonempty stack
or a halted world, is the open run without `a`. -/
theorem run_strip {a : Act} (hJ : CodeAt P a.fn a.pc [.jmp a.pc]) :
    ∀ (n : Nat) (s u : State), (osem costModel P I).run oracle (s.under a) n = some u →
      (u.stack ≠ [] ∨ u.world.halted = true) →
      ∃ s', (osem costModel P I).run oracle s n = some s' ∧ u = s'.under a
  | 0, s, u, h, _ => by cases h; exact ⟨s, rfl, rfl⟩
  | n + 1, s, u, h, hu => by
    rw [Sem.run_succ] at h
    cases hx : ostep costModel P I oracle (s.under a) with
    | none => simp [osem, hx] at h
    | some x =>
      simp only [osem, hx, Option.bind_some] at h
      rcases ostep_under_inv a hx with ⟨s1, h1, rfl⟩ | ⟨hf, hp, hs, hw, hh⟩
      · obtain ⟨s', h', rfl⟩ := run_strip hJ n s1 u h hu
        exact ⟨s', by rw [Sem.run_succ]; simp only [osem, h1, Option.bind_some]; exact h', rfl⟩
      · -- the run returned past `a` and spins at the self-jump, which contradicts `hu`
        obtain ⟨hs', hw'⟩ := jmpSelf_run hJ n x u hf hp hs (by rw [hw]; exact hh) h
        rw [hw', hw] at hu; simp [hs', hh] at hu

end Open

/-- The open Flat semantics with the imports `imps` by callee and the open semantics of `P` with the
imports `I` by number call the same imports: a Flat call compiled at a position of `P`, whose call
instruction there calls function `g`, calls import `im` exactly when `g` is import `im`. This is
proof-only evidence. -/
structure ImpsMatch (P : Prog) (imps : Flat.Callee → Option Imp) (I : ImpMap) : Prop where
  /-- the call instruction of a compiled Flat call calls the import of the Flat call's callee -/
  same : ∀ (f pc : Nat) (name : String) (fr : Nat) (body : Stmt) (ret args : List Operand)
    (d data g : Nat), Compiled P f pc (.call name fr body ret args d data) → CodeAt P f pc [.call g args d] →
    I g = imps ⟨name, fr, body, ret⟩

section OpenRun

variable {costModel : CostModel} {P : Prog} {I : ImpMap} {oracle : Oracle}
  {imps : Flat.Callee → Option Imp}

/-- One open Flat step is matched by open Lin steps between related states. When the Flat state is
at a call of an import, both sides run the import's meaning in one step; otherwise `sim_step_path`
gives Lin steps that make no call of an import, so they are open steps. The only state of the Lin
steps at a call of an import is the first, when the Flat step is that call. -/
theorem osim_step (hM : ImpsMatch P imps I) {s : Flat.State} {t : State} (h : Rel P s t)
    (hmi : s.world.halted = false → MemIn s) :
    ∃ k t', (osem costModel P I).run oracle t k = some t' ∧
      Rel P (onext costModel imps oracle s) t' ∧
      (0 < k ∨ measure (onext costModel imps oracle s) < measure s ∨ s.world.halted = true) ∧
      ∀ j u x, j < k → (osem costModel P I).run oracle t j = some u → u.world.halted = false →
        impAt P I u = some x → j = 0 ∧ impCall imps s = some x := by
  by_cases hw : s.world.halted = true
  · -- a halted state stutters
    refine ⟨0, t, rfl, ?_, .inr (.inr hw), fun j _ _ hj => absurd hj (Nat.not_lt_zero _)⟩
    simp only [onext, hw, ite_true]; exact h
  have hw' : s.world.halted = false := by simpa using hw
  cases hc : impCall imps s with
  | some x =>
    -- a call of an import: both sides run its meaning in one step
    obtain ⟨im, args, d⟩ := x
    rw [onext_imp hw' hc]
    obtain ⟨cur, kont, sframe, smem, sworld, sclock, sblk⟩ := s
    obtain ⟨fn, pc, tframe, stk, tmem, tworld, tclock, tblk⟩ := t
    obtain ⟨hf, hm, hwd, hcl, hbl, hcur, hk⟩ := h
    simp only at hf hm hwd hcl hbl hcur hk hw'
    subst hf hm hwd hcl hbl
    cases cur with
    | call name fr body ret args₀ d₀ data₀ =>
      simp only [impCall, Option.map_eq_some_iff, Prod.mk.injEq] at hc
      obtain ⟨im₀, himp, rfl, rfl, rfl⟩ := hc
      obtain ⟨g, -, hcall, -, -, -, -⟩ := hcur.call
      have hI : I g = some im₀ := by rw [hM.same _ _ _ _ _ _ _ _ _ _ hcur hcall, himp]
      obtain ⟨fn', hf', hi'⟩ := hcall.fetch1
      have hat : impAt P I ⟨fn, pc, tframe, stk, tmem, tworld, tclock, tblk⟩ = some (im₀, args₀, d₀) :=
        impAt_eq_some.2 ⟨fn', g, hf', hi', hI⟩
      have hst : ostep costModel P I oracle ⟨fn, pc, tframe, stk, tmem, tworld, tclock, tblk⟩ =
          some (im₀.exec oracle args₀ d₀ ⟨fn, pc, tframe, stk, tmem, tworld, tclock, tblk⟩) := by
        simp only [ostep, hw', Bool.false_eq_true, ite_false, hat]
      refine ⟨1, _, Sem.run_one hst, ⟨rfl, rfl, rfl, rfl, rfl,
        by simp only [Imp.exec, Imp.flatExec]; exact Compiled.skip hcur.valid _, ?_⟩, .inl Nat.one_pos, ?_⟩
      · simpa [Stmt.len, Imp.exec, Imp.flatExec] using hk
      · intro j u x hj hu _ hx
        have hj0 : j = 0 := by omega
        subst hj0
        have hut := Option.some.inj hu
        subst hut
        rw [hat] at hx
        exact ⟨rfl, hx⟩
    | _ => simp [impCall] at hc
  | none =>
    -- any other step: Lin's steps from `sim_step_path` make no call of an import
    have hnext : onext costModel imps oracle s = Flat.next costModel oracle s := by
      rw [onext_exec1 hw' hc]; simp [Flat.next, hw']
    obtain ⟨n, t', hn, hr, hprog, hpath⟩ := sim_step_path costModel oracle P s t h (hmi hw')
    have hnone : ∀ m u, m < n → Steps costModel P oracle t m u → u.world.halted = false →
        impAt P I u = none := by
      intro m u hm hu huw
      cases hx : impAt P I u with
      | none => rfl
      | some x =>
        exfalso
        rcases hpath with hnc | ⟨⟨name, fr, body, ret, args, d, data, hcur⟩, rfl⟩
        · exact hnc m u hm hu huw (atCall_of_impAt hx)
        · -- the Flat call is not of an import, so neither is its call instruction
          have hm0 : m = 0 := by omega
          subst hm0
          have hut := Option.some.inj hu
          subst hut
          have hcomp : Compiled P t.fn t.pc (.call name fr body ret args d data) := by
            rw [← hcur]; exact h.cur
          obtain ⟨g, -, hcall, -, -, -, -⟩ := hcomp.call
          have hnm : imps ⟨name, fr, body, ret⟩ = none := by
            simpa [impCall, hcur] using hc
          have hI := hM.same _ _ _ _ _ _ _ _ _ _ hcomp hcall
          rw [hnm] at hI
          obtain ⟨im, args', d'⟩ := x
          obtain ⟨fn, g', hf, hcd, hg'⟩ := impAt_eq_some.1 hx
          obtain ⟨fn2, hf2, hcd2⟩ := hcall.fetch1
          rw [hf] at hf2; cases hf2
          rw [hcd] at hcd2; cases hcd2
          rw [hI] at hg'; cases hg'
    have heq := orun_eq_run (I := I) hnone
    refine ⟨n, t', by rw [heq n (Nat.le_refl n)]; exact hn, by rw [hnext]; exact hr,
      by rw [hnext]; exact hprog.imp id .inl, fun j u x hj hu huw hx => ?_⟩
    rw [heq j (by omega)] at hu
    rw [hnone j u hj hu huw] at hx; cases hx

/-- Open Flat steps from related states, whose accesses lie in live blocks, are matched by open
Lin steps to a related state, and every running state of the Lin steps at a call of an import is
related to a state of the Flat run at a call of the same import. -/
theorem orel_run (hM : ImpsMatch P imps I) :
    ∀ (n : Nat) (s : Flat.State) (t : State), Rel P s t →
      (∀ m, m < n → MemIn (onextN costModel imps oracle m s)) →
      ∃ k t', (osem costModel P I).run oracle t k = some t' ∧
        Rel P (onextN costModel imps oracle n s) t' ∧
        ∀ j u x, j < k → (osem costModel P I).run oracle t j = some u → u.world.halted = false →
          impAt P I u = some x → ∃ i, i < n ∧ impCall imps (onextN costModel imps oracle i s) = some x ∧
            Rel P (onextN costModel imps oracle i s) u
  | 0, _, t, h, _ => ⟨0, t, rfl, h, fun _ _ _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | n + 1, s, t, h, hm => by
    obtain ⟨k1, t1, h1, hr, -, ht1⟩ := osim_step (costModel := costModel) hM h fun _ => hm 0 (Nat.zero_lt_succ _)
    obtain ⟨k2, t2, h2, hr2, ht2⟩ := orel_run hM n _ t1 hr fun m hm' => hm (m + 1) (by omega)
    refine ⟨k1 + k2, t2, by rw [Sem.run_add_of h1]; exact h2, hr2, fun j u x hj hu huw hx => ?_⟩
    by_cases hj1 : j < k1
    · obtain ⟨rfl, hc⟩ := ht1 j u x hj1 hu huw hx
      have hut := Option.some.inj hu
      subst hut
      exact ⟨0, Nat.zero_lt_succ _, hc, h⟩
    · obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hj1)
      rw [Sem.run_add_of h1] at hu
      obtain ⟨i, hi, hc, hR⟩ := ht2 j' u x (by omega) hu huw hx
      exact ⟨i + 1, by omega, hc, hR⟩

/-- The open Flat run takes its steps one after another. -/
theorem onextN_succ' (n : Nat) (s : Flat.State) :
    onextN costModel imps oracle (n + 1) s = onext costModel imps oracle (onextN costModel imps oracle n s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => exact ih (onext costModel imps oracle s)

end OpenRun

/-- Function `g` of `P` is `fn`, whose code starts with the compiled Flat statement `body` and has
`ret` right after it. This is proof-only evidence. -/
structure EntryCode (P : Prog) (g : Nat) (fn : Fn) (body : Stmt) : Prop where
  /-- the function is `fn` -/
  fnAt : P.funs[g]? = some fn
  /-- the body is compiled at the start of the function -/
  bodyAt : Compiled P g 0 body
  /-- `ret` follows the body -/
  retAt : CodeAt P g (Stmt.len body) [.ret]

/-- The Flat state that runs `body` from frame `f`, memory `h` and world `w` at clock zero, with one
pending return of the operands `ops` into `saved` at `d`. This is data. -/
def callState (body : Stmt) (ops : List Operand) (d : Nat) (saved : Flat.Frame) (f : Flat.Frame)
    (h : Flat.Heap) (w : World) (b : Blocks) : Flat.State :=
  ⟨body, [.ret ops d saved], f, h, w, 0, b⟩

/-- The Flat state that runs a function's body with one pending return is related to the Lin
entry of the function on top of an activation that resumes at a self-jump with the pending
return's frame and destination. -/
theorem rel_entry {P : Prog} {g : Nat} {fn : Fn} {body : Stmt} (E : EntryCode P g fn body)
    {jf jpc : Nat} (hJ : CodeAt P jf jpc [.jmp jpc]) (d : Nat) (saved f : Flat.Frame) (h : Flat.Heap)
    (w : World) (b : Blocks) :
    Rel P (callState body fn.ret d saved f h w b) ((linEntry g f h w b).under ⟨jf, jpc, saved, d⟩) :=
  ⟨rfl, rfl, rfl, rfl, rfl, E.bodyAt, MatchK.ret E.fnAt rfl (by simp only [State.under, linEntry, callState, Nat.zero_add]; exact E.retAt) (MatchK.stop hJ)⟩

/-- A matched continuation with nothing pending has an empty Lin stack. -/
theorem MatchK.nil_stack {P : Prog} {f : Nat} {k : List Kont} {pc : Nat} {stk : List Act}
    (h : MatchK P f k pc stk) : k = [] → stk = [] := by
  induction h with
  | stop _ => intro _; rfl
  | jmp _ _ ih => exact ih
  | _ => intro h; cases h

/-! ## A proof-only self-jump

The lift runs the call on top of an activation that resumes at a self-jump, and a compiled
program need not have one. `Prog.withSpin` appends a function that is a self-jump, and an open
run that ends returned or halted is the same run in both programs: the appended function is
reached only by a call of its number, after which the run spins there and never ends. -/

section Spin

/-- The function `Prog.withSpin` appends: one self-jump, with no data. This is data. -/
def spinFn : Fn := ⟨"", 0, [.jmp 0], [], 0⟩

/-- Program `P` with `spinFn` appended at number `P.funs.length`. This is data. -/
def Prog.withSpin (P : Prog) : Prog := ⟨P.funs ++ [spinFn], P.main⟩

variable {costModel : CostModel} {P : Prog} {I : ImpMap} {oracle : Oracle}

theorem withSpin_get {i : Nat} (h : i ≠ P.funs.length) : P.withSpin.funs[i]? = P.funs[i]? := by
  simp only [Prog.withSpin]
  rcases Nat.lt_or_ge i P.funs.length with hl | hl
  · exact List.getElem?_append_left hl
  · rw [List.getElem?_append_right hl, List.getElem?_eq_none hl]
    exact List.getElem?_eq_none (by simp; omega)

theorem withSpin_spin : P.withSpin.funs[P.funs.length]? = some spinFn := by
  simp [Prog.withSpin]

theorem withSpin_exec (fn : Fn) (i : Instr) (s : State) :
    exec costModel oracle P.withSpin fn i s = exec costModel oracle P fn i s := by
  have hd : ∀ f : Nat, (P.withSpin.funs[f]?.map Fn.data).getD 0 = (P.funs[f]?.map Fn.data).getD 0 := by
    intro f
    by_cases hf : f = P.funs.length
    · subst hf; rw [withSpin_spin, List.getElem?_eq_none (Nat.le_refl _)]; rfl
    · rw [withSpin_get hf]
  cases i <;> simp only [exec, hd]

/-- Away from the appended function, the two programs step alike. -/
theorem withSpin_ostep {s : State} (h : s.fn ≠ P.funs.length) :
    ostep costModel P.withSpin I oracle s = ostep costModel P I oracle s := by
  simp only [ostep, impAt, step, withSpin_get h, withSpin_exec]

/-- A step of `P` is a step of `P.withSpin`. -/
theorem withSpin_ostep_of {s x : State} (h : ostep costModel P I oracle s = some x) :
    ostep costModel P.withSpin I oracle s = some x := by
  by_cases hf : s.fn = P.funs.length
  · by_cases hw : s.world.halted = true
    · simp only [ostep, hw, ite_true] at h ⊢; exact h
    · simp [ostep, impAt, step, hw, hf] at h
  · rw [withSpin_ostep hf]; exact h

theorem withSpin_impAt {s : State} {x : Imp × List Operand × Nat} (h : impAt P I s = some x) :
    impAt P.withSpin I s = some x := by
  by_cases hf : s.fn = P.funs.length
  · simp [impAt, hf] at h
  · simp only [impAt, withSpin_get hf] at h ⊢; exact h

/-- A run of `P` is a run of `P.withSpin`. -/
theorem withSpin_run : ∀ (n : Nat) (s u : State), (osem costModel P I).run oracle s n = some u →
    (osem costModel P.withSpin I).run oracle s n = some u
  | 0, _, _, h => h
  | n + 1, s, u, h => by
    rw [Sem.run_succ] at h ⊢
    cases hx : ostep costModel P I oracle s with
    | none => simp [osem, hx] at h
    | some x =>
      simp only [osem, hx, Option.bind_some] at h
      simp only [osem, withSpin_ostep_of hx, Option.bind_some]
      exact withSpin_run n x u h

/-- A running state in the appended function stays there with its world. -/
theorem withSpin_spins : ∀ (n : Nat) (s u : State), s.fn = P.funs.length → s.world.halted = false →
    (osem costModel P.withSpin I).run oracle s n = some u → u.fn = P.funs.length ∧ u.world = s.world
  | 0, _, _, hf, _, h => by cases h; exact ⟨hf, rfl⟩
  | n + 1, s, u, hf, hw, h => by
    rw [Sem.run_succ] at h
    have h1 : ostep costModel P.withSpin I oracle s = none ∨
        ostep costModel P.withSpin I oracle s = some { s with pc := 0 } := by
      rcases Nat.eq_zero_or_pos s.pc with hp | hp
      · right
        rw [ostep_of_none (by simp [impAt, hf, hp, withSpin_spin, spinFn]),
          step_fetch hw (by rw [hf]; exact withSpin_spin) (by rw [hp]; rfl) rfl]; rfl
      · left
        have hn : [Instr.jmp 0][s.pc]? = none := List.getElem?_eq_none (by simp; omega)
        simp [ostep, impAt, step, hw, hf, withSpin_spin, spinFn, hn]
    rcases h1 with h1 | h1
    · simp [osem, h1] at h
    · simp only [osem, h1, Option.bind_some] at h
      exact withSpin_spins n { s with pc := 0 } u hf hw h

/-- A run of `P.withSpin` from outside the appended function that ends outside it or halted is a
run of `P`. -/
theorem withSpin_strip : ∀ (n : Nat) (s u : State), (osem costModel P.withSpin I).run oracle s n = some u →
    (s.fn ≠ P.funs.length ∨ s.world.halted = true) → (u.fn ≠ P.funs.length ∨ u.world.halted = true) →
    (osem costModel P I).run oracle s n = some u
  | 0, _, _, h, _, _ => h
  | n + 1, s, u, h, hs, hu => by
    rw [Sem.run_succ] at h ⊢
    -- the first step is a step of `P`
    have hstep : ostep costModel P.withSpin I oracle s = ostep costModel P I oracle s := by
      rcases hs with hs | hs
      · exact withSpin_ostep hs
      · simp [ostep, hs]
    cases hx : ostep costModel P.withSpin I oracle s with
    | none => simp [osem, hx] at h
    | some x =>
      simp only [osem, hx, Option.bind_some] at h
      simp only [osem, ← hstep, hx, Option.bind_some]
      by_cases hx' : x.fn ≠ P.funs.length ∨ x.world.halted = true
      · exact withSpin_strip n x u h hx' hu
      · -- the run entered the appended function, where it spins and never ends
        simp only [not_or, Ne, Decidable.not_not, Bool.not_eq_true] at hx'
        obtain ⟨hf, hw⟩ := withSpin_spins n x u hx'.1 hx'.2 h
        rw [hw] at hu; simp [hf, hx'.2] at hu

/-- An open call of `P.withSpin` that ends is the open call of `P`. -/
theorem OReturns.ofSpin {g : Nat} {f : Flat.Frame} {h : Flat.Heap} {w : World} {b : Blocks} {o : Outcome} {clk : Nat}
    (hg : g < P.funs.length) (hr : OReturns costModel P.withSpin I oracle g f h w b o clk) :
    OReturns costModel P I oracle g f h w b o clk := by
  obtain ⟨n, s, hs, hc, hm, hw, hend⟩ := hr
  -- a `ret` is not in the appended function
  have hret : ∀ fn, P.withSpin.funs[s.fn]? = some fn → fn.code[s.pc]? = some .ret → s.fn ≠ P.funs.length :=
    fun fn hf hc he => by
      rw [he, withSpin_spin] at hf; cases hf
      rcases hpc : s.pc with _ | pc <;> simp [spinFn, hpc] at hc
  have hout : s.fn ≠ P.funs.length ∨ s.world.halted = true := by
    rcases hend with hh | ⟨fn, -, hf, hc, -⟩
    · exact Or.inr hh
    · exact Or.inl (hret fn hf hc)
  refine ⟨n, s, withSpin_strip n _ s hs (Or.inl (by simp only [linEntry]; omega)) hout, hc, hm, hw, ?_⟩
  rcases hend with hh | ⟨fn, hst, hf, hc, hr⟩
  · exact Or.inl hh
  · exact Or.inr ⟨fn, hst, by rw [← withSpin_get (hret fn hf hc)]; exact hf, hc, hr⟩

/-- Every call of an import of a run of `P` is one of `P.withSpin`. -/
theorem CallsMeet.ofSpin {s₀ : State} (h : CallsMeet costModel P.withSpin I oracle s₀) :
    CallsMeet costModel P I oracle s₀ :=
  fun n s _ _ _ hr hw hx => h n s _ _ _ (withSpin_run n _ s hr) hw (withSpin_impAt hx)

theorem spin_codeAt : CodeAt P.withSpin P.funs.length 0 [.jmp 0] := ⟨spinFn, withSpin_spin, [], rfl⟩

theorem withSpin_codeAt {f pc : Nat} {is : List Instr} (h : CodeAt P f pc is) :
    CodeAt P.withSpin f pc is := by
  obtain ⟨fn, hf, post, hp⟩ := h
  have hl : f < P.funs.length := (List.getElem?_eq_some_iff.1 hf).1
  exact ⟨fn, by rw [withSpin_get (by omega)]; exact hf, post, hp⟩

theorem withSpin_codeAt_inv {f pc : Nat} {is : List Instr} (h : CodeAt P.withSpin f pc is)
    (hf : f ≠ P.funs.length) : CodeAt P f pc is := by
  obtain ⟨fn, hfn, post, hp⟩ := h
  exact ⟨fn, by rw [← withSpin_get hf]; exact hfn, post, hp⟩

theorem withSpin_agrees {fs : List Flat.Tab.Fn} (h : Agrees fs P) : Agrees fs P.withSpin := by
  intro i e hi
  obtain ⟨fn, hf, hrest⟩ := h i e hi
  have hl : i < P.funs.length := (List.getElem?_eq_some_iff.1 hf).1
  exact ⟨fn, by rw [withSpin_get (by omega)]; exact hf, hrest⟩

theorem withSpin_agrees_inv {fs : List Flat.Tab.Fn} (h : Agrees fs P.withSpin) : Agrees fs P := by
  intro i e hi
  obtain ⟨fn, hf, hfr, hc, hrest⟩ := h i e hi
  have hne : i ≠ P.funs.length := fun he => by
    rw [he, withSpin_spin] at hf; cases hf
    have := congrArg List.getLast? hc; simp [spinFn] at this
  exact ⟨fn, by rw [← withSpin_get hne]; exact hf, hfr, hc, hrest⟩

theorem withSpin_compiled {f pc : Nat} {s : Stmt} (h : Compiled P f pc s) : Compiled P.withSpin f pc s := by
  obtain ⟨fs, ha, hc⟩ := h; exact ⟨fs, withSpin_agrees ha, withSpin_codeAt hc⟩

theorem EntryCode.spin {g : Nat} {fn : Fn} {body : Stmt} (E : EntryCode P g fn body) :
    EntryCode P.withSpin g fn body := by
  have hl : g < P.funs.length := (List.getElem?_eq_some_iff.1 E.fnAt).1
  exact ⟨by rw [withSpin_get (by omega)]; exact E.fnAt, withSpin_compiled E.bodyAt, withSpin_codeAt E.retAt⟩

theorem ImpsMatch.spin {imps : Flat.Callee → Option Imp} (hM : ImpsMatch P imps I) :
    ImpsMatch P.withSpin imps I := by
  refine ⟨fun f pc name fr body ret args d data g hC hA => ?_⟩
  -- a call instruction is not in the appended function
  have hne : f ≠ P.funs.length := fun he => by
    obtain ⟨fn, hf, post, hp⟩ := hA
    rw [he, withSpin_spin] at hf; cases hf
    rcases pc with _ | pc <;> simp [spinFn] at hp
  obtain ⟨fs, ha, hc⟩ := hC
  exact hM.same f pc name fr body ret args d data g
    ⟨fs, withSpin_agrees_inv ha, withSpin_codeAt_inv hc hne⟩ (withSpin_codeAt_inv hA hne)

end Spin

/-- Every running state among the first `K` open steps from `t` that is at a call of an import is
at a call that the open Flat run of `n` steps from `s₀` makes, of the same import with the same
arguments and destination, from a state with the same frame, memory and world. This is proof-only
evidence. -/
def ImpCallsFrom (costModel : CostModel) (P : Prog) (I : ImpMap) (oracle : Oracle)
    (imps : Flat.Callee → Option Imp) (t : State) (K : Nat) (s₀ : Flat.State) (n : Nat) : Prop :=
  ∀ j v x, j < K → (osem costModel P I).run oracle t j = some v → v.world.halted = false →
    impAt P I v = some x → ∃ i, i < n ∧
      impCall imps (onextN costModel imps oracle i s₀) = some x ∧
      (onextN costModel imps oracle i s₀).frame = v.frame ∧
      (onextN costModel imps oracle i s₀).mem = v.mem ∧
      (onextN costModel imps oracle i s₀).world = v.world

section OpenCall

variable {costModel : CostModel} {P : Prog} {I : ImpMap} {oracle : Oracle}
  {imps : Flat.Callee → Option Imp}

/-- An open Flat run of a function's body, with its accesses in live blocks, that halts or
returns from the function gives an open Lin run of the function's call from the same frame, memory
and world. The Lin run ends after `K` steps with the Flat run's memory, world and clock, halted or
at the function's `ret` with an empty stack and the Flat run's return words, and every call of an
import among its steps is one the Flat run makes. The proof relates the run to the call on top of an
activation at a self-jump (`rel_entry`, `orel_run`), takes the jumps before the `ret`, which call
nothing, and strips the activation (`run_strip`). -/
theorem call_orun (hM : ImpsMatch P imps I) {g : Nat} {fn : Fn} {body : Stmt}
    (E : EntryCode P g fn body) {jf jpc : Nat} (hJ : CodeAt P jf jpc [.jmp jpc]) (d : Nat)
    (saved f : Flat.Frame) (h : Flat.Heap) (w : World) (b : Blocks) (n : Nat)
    (hmem : ∀ m, m < n → MemIn
      (onextN costModel imps oracle m (callState body fn.ret d saved f h w b)))
    (hend : (onextN costModel imps oracle n (callState body fn.ret d saved f h w b)).world.halted = true ∨
      ((onextN costModel imps oracle n (callState body fn.ret d saved f h w b)).cur = .skip ∧
       (onextN costModel imps oracle n (callState body fn.ret d saved f h w b)).kont =
         [.ret fn.ret d saved])) :
    let s' := onextN costModel imps oracle n (callState body fn.ret d saved f h w b)
    ∃ K u, (osem costModel P I).run oracle (linEntry g f h w b) K = some u ∧ u.clock = s'.clock ∧
      u.mem = s'.mem ∧ u.world = s'.world ∧
      (u.world.halted = true ∨ ∃ fn', u.stack = [] ∧ P.funs[u.fn]? = some fn' ∧
        fn'.code[u.pc]? = some .ret ∧ fn.ret.map (·.eval s'.frame) = fn'.ret.map (·.eval u.frame)) ∧
      ImpCallsFrom costModel P I oracle imps (linEntry g f h w b) K
        (callState body fn.ret d saved f h w b) n := by
  intro s'
  -- the Flat run is matched on top of the activation `a`
  let a : Act := ⟨jf, jpc, saved, d⟩
  obtain ⟨k, t', hk, hr, ht⟩ := orel_run (costModel := costModel) (oracle := oracle) hM n _ _
    (rel_entry E hJ d saved f h w b) hmem
  -- a call of an import among the first `k` steps is one the Flat run makes
  have hfirst : ImpCallsFrom costModel P I oracle imps (linEntry g f h w b) k
      (callState body fn.ret d saved f h w b) n := by
    intro j v x hj hv hw hx
    obtain ⟨i, hi, hc, hR⟩ := ht j (v.under a) x hj (orun_under a j _ v hv) hw hx
    exact ⟨i, hi, hc, hR.frame.symm, hR.mem.symm, hR.world.symm⟩
  by_cases hw : s'.world.halted = true
  · -- halted: the Lin run halts too, still above `a`
    obtain ⟨u, hu, rfl⟩ := run_strip (a := a) hJ k _ t' hk (Or.inr (by rw [hr.world]; exact hw))
    exact ⟨k, u, hu, hr.clock, hr.mem, hr.world, Or.inl (by rw [← hr.world] at hw; exact hw), hfirst⟩
  · -- returned: take the jumps to the `ret`, whose activation is `a`
    have hkont := hend.resolve_left hw
    have hm := hr.kont
    rw [hkont.2, hkont.1] at hm
    simp only [Stmt.len, Nat.add_zero] at hm
    have hw' : t'.world.halted = false := by rw [hr.world]; simpa using hw
    obtain ⟨j, pc', hj, hnc, fn', g', rpc, st, hfn', hret, hcode, hstk, hk'⟩ :=
      MatchK.unjmp (costModel := costModel) (oracle := oracle) hm t' rfl rfl rfl hw'
    have hst := MatchK.nil_stack hk' rfl
    subst hst
    have hj' : (osem costModel P I).run oracle t' j = some { t' with pc := pc' } := by
      rw [hnc.orun j (Nat.le_refl j)]; exact hj
    obtain ⟨u, hu, hut⟩ := run_strip (a := a) hJ (k + j) _ { t' with pc := pc' }
      (by rw [Sem.run_add_of hk]; exact hj') (Or.inl (by rw [hstk]; simp))
    have hus : u.stack = [] := by
      have := congrArg State.stack hut
      simp only [State.under, hstk] at this
      simpa using (congrArg List.length this).symm
    have hfn : u.fn = t'.fn := (congrArg State.fn hut).symm
    have hpc : u.pc = pc' := (congrArg State.pc hut).symm
    have hfr : u.frame = t'.frame := (congrArg State.frame hut).symm
    refine ⟨k + j, u, hu, ?_, ?_, ?_, Or.inr ⟨fn', hus, by rw [hfn]; exact hfn', ?_, ?_⟩, ?_⟩
    · rw [← hr.clock]; exact (congrArg State.clock hut).symm
    · rw [← hr.mem]; exact (congrArg State.mem hut).symm
    · rw [← hr.world]; exact (congrArg State.world hut).symm
    · rw [hpc]; obtain ⟨_, hf2, hi⟩ := hcode.fetch1; rw [hfn'] at hf2; cases hf2; exact hi
    · show fn.ret.map (·.eval s'.frame) = fn'.ret.map (·.eval u.frame)
      rw [hret, hfr, hr.frame]
    · -- the steps after the first `k` are jumps, which call nothing
      intro jj v x hjj hv hvw hx
      by_cases hjk : jj < k
      · exact hfirst jj v x hjk hv hvw hx
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hjk)
        have hv' := orun_under a _ _ v hv
        rw [Sem.run_add_of hk, hnc.orun m (by omega)] at hv'
        exact absurd (atCall_of_impAt (u := v.under a) hx) (hnc m (v.under a) (by omega) hv' hvw)

/-- An open Flat run of a function's body, with its accesses in live blocks, that halts or
returns from the function gives the function's open call from the same frame, memory and world:
the call ends with the Flat run's memory, world and clock, and, when it returns, with the function's
return operands read in the Flat run's final frame. -/
theorem call_oreturns (hM : ImpsMatch P imps I) {g : Nat} {fn : Fn} {body : Stmt}
    (E : EntryCode P g fn body) (d : Nat)
    (saved f : Flat.Frame) (h : Flat.Heap) (w : World) (b : Blocks) (n : Nat)
    (hmem : ∀ m, m < n → MemIn
      (onextN costModel imps oracle m (callState body fn.ret d saved f h w b)))
    (hend : (onextN costModel imps oracle n (callState body fn.ret d saved f h w b)).world.halted = true ∨
      ((onextN costModel imps oracle n (callState body fn.ret d saved f h w b)).cur = .skip ∧
       (onextN costModel imps oracle n (callState body fn.ret d saved f h w b)).kont =
         [.ret fn.ret d saved])) :
    let s' := onextN costModel imps oracle n (callState body fn.ret d saved f h w b)
    OReturns costModel P I oracle g f h w b ⟨fn.ret.map (·.eval s'.frame), s'.mem, s'.world⟩ s'.clock := by
  obtain ⟨K, u, hu, hc, hm, hw, hend', -⟩ :=
    call_orun (I := I) hM.spin E.spin spin_codeAt d saved f h w b n hmem hend
  exact OReturns.ofSpin (List.getElem?_eq_some_iff.1 E.fnAt).1 ⟨K, u, hu, hc, hm, hw, hend'⟩

/-- Every call of an import that the open call of a function makes meets the import's
precondition when every call of an import that the open Flat run of its body makes does, for a
Flat run as in `call_oreturns`. Before the call ends, each Lin call of an import is a Flat one with
the same arguments, memory and world (`call_orun`); after it, the run is halted or stuck at the
`ret` with an empty stack. -/
theorem call_callsMeet (hM : ImpsMatch P imps I) {g : Nat} {fn : Fn} {body : Stmt}
    (E : EntryCode P g fn body) (d : Nat)
    (saved f : Flat.Frame) (h : Flat.Heap) (w : World) (b : Blocks) (n : Nat)
    (hmem : ∀ m, m < n → MemIn
      (onextN costModel imps oracle m (callState body fn.ret d saved f h w b)))
    (hend : (onextN costModel imps oracle n (callState body fn.ret d saved f h w b)).world.halted = true ∨
      ((onextN costModel imps oracle n (callState body fn.ret d saved f h w b)).cur = .skip ∧
       (onextN costModel imps oracle n (callState body fn.ret d saved f h w b)).kont =
         [.ret fn.ret d saved]))
    (hpre : ∀ i (im : Imp) (args : List Operand) (d' : Nat), i < n →
      (onextN costModel imps oracle i (callState body fn.ret d saved f h w b)).world.halted = false →
      impCall imps (onextN costModel imps oracle i (callState body fn.ret d saved f h w b)) =
        some (im, args, d') →
      im.pre oracle (args.map (Operand.eval
          (onextN costModel imps oracle i (callState body fn.ret d saved f h w b)).frame))
        (onextN costModel imps oracle i (callState body fn.ret d saved f h w b)).mem
        (onextN costModel imps oracle i (callState body fn.ret d saved f h w b)).world) :
    CallsMeet costModel P I oracle (linEntry g f h w b) := by
  refine CallsMeet.ofSpin ?_
  obtain ⟨K, u, hu, -, -, -, hend', hT⟩ :=
    call_orun (I := I) hM.spin E.spin spin_codeAt d saved f h w b n hmem hend
  intro m v im args d' hv hvw hx
  by_cases hmK : m < K
  · -- before the call ends: a call the Flat run makes
    obtain ⟨i, hi, hc, hfr, hme, hwo⟩ := hT m v _ hmK hv hvw hx
    have hp := hpre i im args d' hi (by rw [hwo]; exact hvw) hc
    rw [hfr, hme, hwo] at hp; exact hp
  · -- after it: the run is halted, or stuck at the `ret`
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hmK)
    rw [Sem.run_add_of hu] at hv
    by_cases huw : u.world.halted = true
    · have hvu := orun_halted huw r v hv
      subst hvu; rw [huw] at hvw; cases hvw
    rcases hend' with hh | ⟨fn', hs, hf, hc, -⟩
    · exact absurd hh huw
    have hn : impAt P.withSpin I u = none := by simp [impAt, hf, hc]
    cases r with
    | zero =>
      have hvu := Option.some.inj hv
      subst hvu; rw [hn] at hx; cases hx
    | succ r =>
      have hstuck : ostep costModel P.withSpin I oracle u = none := by
        rw [ostep_of_none hn, step_fetch (by simpa using huw) hf hc rfl]
        simp [exec, hs]
      rw [Sem.run_succ] at hv
      simp [osem, hstuck] at hv

end OpenCall

/-- Function `g` of a table program `tp`, whose body is the hoisted form of a Flat statement `s`
against a prefix `fs` of the table that hoisting leaves unchanged, meets `EntryCode` in the
linearized program. -/
theorem entryCode_linearizeTab {tp : Flat.Tab.Prog} {M g : Nat} {e : Flat.Tab.Fn} {s : Stmt}
    {fs : List Flat.Tab.Fn} (he : tp.funs[g]? = some e) (hfs : fs <+: tp.funs)
    (hs : (hoistS s fs).2 = fs) (hb : e.body = (hoistS s fs).1) :
    EntryCode (linearizeTab tp M) g (linFn e) s := by
  have hg : (linearizeTab tp M).funs[g]? = some (linFn e) := by
    have hl : g < tp.funs.length := (List.getElem?_eq_some_iff.1 he).1
    simp only [linearizeTab]
    rw [List.getElem?_append_left (by simpa using hl), List.getElem?_map, he]; rfl
  -- the table agrees with its linearization
  have hag : Agrees tp.funs (linearizeTab tp M) := by
    intro i e' hi
    have hl : i < tp.funs.length := (List.getElem?_eq_some_iff.1 hi).1
    refine ⟨linFn e', ?_, rfl, rfl, rfl, Or.inl rfl, rfl⟩
    simp only [linearizeTab]
    rw [List.getElem?_append_left (by simpa using hl), List.getElem?_map, hi]; rfl
  refine ⟨hg, ⟨fs, by rw [hs]; exact hag.mono hfs, linFn e, hg, [.ret], by
    simp [linFn, hb]⟩, linFn e, hg, [], ?_⟩
  simp only [linFn, List.append_nil, hb]
  rw [← len_hoistS s fs, ← linT_length _ 0]; exact List.drop_left' rfl

end Millipede.Lin
