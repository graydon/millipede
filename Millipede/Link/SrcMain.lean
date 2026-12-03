module

public import Millipede.Compile.LowerFinal
public import Millipede.Link.FlatOpen
public import Millipede.Link.SrcLin

@[expose] public section

/-!
# The entry function's open run, one reactor step at a time

The entry function of a program runs its reactor loop for ever, so no lemma about a call that
ends covers the calls of imports that it makes. This file follows the open run of the lowered
reactor from its start one reactor step at a time. Each reactor step of a safe source program is a
run of `step`'s lowered code from a state at the loop's test back to that test, so the open run
reaches every reactor boundary, and every call of an import that it makes on the way meets the
import's precondition, as long as the live blocks have stayed apart.

Theorem map:
- `Flat.stepH_of_hookAt`: a state at no hooked call steps as the closed semantics does.
- `Flat.MReactorRel.erase`: the reactor relation after the first step reads no clock.
- `Flat.reactorH_next`: from a state related to a reactor step, the open run of the lowered
  reactor, with hooks in whose run setting `init` and `step` lower soundly, reaches a state related
  to the next one within that step's steps, by `mreactor_stepH`.
- `Flat.reactorH_marks`: that run has `ReactorMarks`, one per reactor step, by `reactorH_next`.
- `Flat.reactorH_hookPre`: every such state of that open run meets the precondition of the hook it
  calls and accesses a live block.
- `reactor_linRuns`: a Lin program whose start is related to the lowered reactor's, and whose calls
  of imports are the reactor's hooked calls (`Lin.ImpsMatch`), runs for ever from its start and
  calls each import on its precondition, when the open Flat run keeps its blocks apart, by
  `Flat.reactorH_hookPre` and `Lin.orel_forever`.
-/

namespace Millipede.Flat

/-- A state at no hooked call takes the step of the closed semantics. -/
theorem stepH_of_hookAt {costModel : CostModel} {oracle : Oracle}
    {hooks : Callee → Option CallHook} {s : State} (h : hookAt hooks s = none) :
    stepH costModel oracle hooks s = next costModel oracle s := by
  unfold stepH next; split <;> simp [h]

/-- Two states that differ only in their clocks are related at the same reactor step after the
first, because the relation reads no clock. -/
theorem MReactorRel.erase {p : Program} {oracle : Oracle} {k : Nat} {a b : State}
    (he : eraseClock a = eraseClock b) (hb : MReactorRel p oracle (k + 1) b) :
    MReactorRel p oracle (k + 1) a := by
  have hab : a = { b with clock := a.clock } := by
    cases a; cases b; simp only [eraseClock, State.mk.injEq] at he ⊢; simp [he]
  rw [hab]; exact hb

/-- One reactor step of the open run from `s₀` of the lowered reactor of a program `p`, with call
hooks `hooks` in whose run setting the lowerings of `init` and `step` are sound. Suppose the state
after `n` steps is related to reactor step `k` when the live blocks stayed apart up to it, and
every earlier running state whose run kept the blocks apart accesses a live block and meets the
precondition of the hook it calls. Then a later state `n'` is related to step `k + 1`, with a clock
at most `n`'s plus the steps of reactor step `k`, when the blocks stayed apart up to it, and every
running state before `n'` meets the same conditions.

When the blocks did not stay apart up to `n`, nothing past it is claimed. Otherwise the state at
`n` is at the loop's test, which calls no hook, so the open run takes the closed step there, and
`mreactor_stepH` gives an open run from that step to a state related to step `k + 1` up to the
clock. -/
theorem reactorH_next (p : Program) (costModel : CostModel) (oracle : Oracle)
    (hooks : Callee → Option CallHook) (hH : MemHyp p)
    (hIS : MSoundAt ⟨costModel, oracle, some hooks⟩ p.init)
    (hSS : MSoundAt ⟨costModel, oracle, some hooks⟩ p.step) (s₀ : State) (k n : Nat)
    (hR : SepH ⟨costModel, oracle, some hooks⟩ hooks n s₀ →
      MReactorRel p oracle k (stepHN costModel oracle hooks n s₀))
    (hpre : ∀ m, m < n → SepH ⟨costModel, oracle, some hooks⟩ hooks m s₀ →
      HookPre hooks (stepHN costModel oracle hooks m s₀) ∧
      ((stepHN costModel oracle hooks m s₀).world.halted = false →
        AccIn (stepHN costModel oracle hooks m s₀))) :
    ∃ n', n < n' ∧
      (SepH ⟨costModel, oracle, some hooks⟩ hooks n' s₀ →
        MReactorRel p oracle (k + 1) (stepHN costModel oracle hooks n' s₀) ∧
        (stepHN costModel oracle hooks n' s₀).clock ≤
          (stepHN costModel oracle hooks n s₀).clock + p.stepSteps oracle costModel k) ∧
      ∀ m, m < n' → SepH ⟨costModel, oracle, some hooks⟩ hooks m s₀ →
        HookPre hooks (stepHN costModel oracle hooks m s₀) ∧
        ((stepHN costModel oracle hooks m s₀).world.halted = false →
          AccIn (stepHN costModel oracle hooks m s₀)) := by
  have hmono : ∀ a b, a ≤ b → SepH ⟨costModel, oracle, some hooks⟩ hooks b s₀ →
      SepH ⟨costModel, oracle, some hooks⟩ hooks a s₀ :=
    fun a b hab h j hj => h j (by omega)
  -- when the blocks did not stay apart up to step `k`'s state, nothing past it is claimed
  by_cases hsn : SepH ⟨costModel, oracle, some hooks⟩ hooks n s₀
  case neg =>
    refine ⟨n + 1, by omega, fun h => absurd (hmono n _ (by omega) h) hsn, fun m hm hs => ?_⟩
    rcases Nat.lt_or_ge m n with hmn | hmn
    · exact hpre m hmn hs
    · exact absurd (hmono n m hmn hs) hsn
  have hR := hR hsn
  generalize hu : stepHN costModel oracle hooks n s₀ = u at hR hpre ⊢
  -- the state related to step `k` steps as the closed run does, calls no hook and accesses no
  -- memory when running
  have hno : stepH costModel oracle hooks u = next costModel oracle u ∧
      HookPre hooks u ∧ (u.world.halted = false → AccIn u) := by
    refine ⟨?_, ?_, fun hw => hR.accIn fun h => by rw [hw] at h; cases h⟩
    · cases hw : u.world.halted
      · apply stepH_of_hookAt
        cases k with
        | zero => obtain ⟨_, _, rfl⟩ := hR; rfl
        | succ j =>
          rcases hR.2 with hh | ⟨hcur, -⟩
          · rw [hw] at hh; cases hh
          · simp only [hookAt, hcur]
      · simp [stepH, next, hw]
    · intro hw hk args d h
      cases k with
      | zero => obtain ⟨_, _, rfl⟩ := hR; cases h
      | succ j =>
        rcases hR.2 with hh | ⟨hcur, -⟩
        · rw [hw] at hh; cases hh
        · simp only [hookAt, hcur] at h; cases h
  -- one reactor step of the open run
  obtain ⟨n', hacc, hend⟩ := mreactor_stepH p ⟨costModel, oracle, some hooks⟩ hH hIS hSS k u hR
  have hrun : ∀ j, stepHN costModel oracle hooks (n + (j + 1)) s₀ =
      stepHN costModel oracle hooks j (next costModel oracle u) := by
    intro j; rw [stepHN_add, hu, stepHN, hno.1]
  -- separation up to `n + 1 + j` from `s₀` is separation up to `j` from after step `k`'s state
  have hsepShift : ∀ j, SepH ⟨costModel, oracle, some hooks⟩ hooks (n + (j + 1)) s₀ →
      SepH ⟨costModel, oracle, some hooks⟩ hooks j (next costModel oracle u) := by
    intro j h i hi
    have := h (n + (i + 1)) (by omega)
    rwa [hrun] at this
  refine ⟨n + (n' + 1), by omega, fun hs => ?_, fun m hm hs => ?_⟩
  · obtain ⟨s', he, hc, hR', hc'⟩ := hend (hsepShift n' hs)
    rw [hrun]; exact ⟨MReactorRel.erase he hR', Nat.le_trans hc hc'⟩
  rcases Nat.lt_or_ge m n with hmn | hmn
  · exact hpre m hmn hs
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hmn
  cases e with
  | zero => rw [Nat.add_zero, hu]; exact ⟨hno.2.1, hno.2.2⟩
  | succ j =>
    rw [hrun]
    obtain ⟨ha, hp⟩ := hacc j (by omega) (hsepShift j hs)
    exact ⟨hp, fun _ => ha⟩

/-- The marks of the open run of the lowered reactor of a program `p` from a start whose root block
has `p.mainData` bytes, with call hooks `hooks` in whose run setting the lowerings of `init` and
`step` are sound (proof-only). The marks grow strictly, and the state at mark `k + 1` is related to
reactor step `k + 1`, with a clock at most mark `k`'s plus the steps of reactor step `k`, when the
live blocks stayed apart up to it. Every running state before mark `k + 1` whose run kept the
blocks apart accesses a live block and meets the precondition of the hook it calls. -/
structure ReactorMarks (p : Program) (costModel : CostModel) (oracle : Oracle)
    (hooks : Callee → Option CallHook) (s₀ : State) (μ : Nat → Nat) : Prop where
  /-- the first mark is the start -/
  zero : μ 0 = 0
  /-- the marks grow strictly -/
  lt : ∀ k, μ k < μ (k + 1)
  /-- the state at a mark is related to its reactor step, within that step's steps -/
  rel : ∀ k, SepH ⟨costModel, oracle, some hooks⟩ hooks (μ (k + 1)) s₀ →
    MReactorRel p oracle (k + 1) (stepHN costModel oracle hooks (μ (k + 1)) s₀) ∧
    (stepHN costModel oracle hooks (μ (k + 1)) s₀).clock ≤
      (stepHN costModel oracle hooks (μ k) s₀).clock + p.stepSteps oracle costModel k
  /-- every running state before a mark accesses a live block and meets its hook's precondition -/
  pre : ∀ k m, m < μ k → SepH ⟨costModel, oracle, some hooks⟩ hooks m s₀ →
    HookPre hooks (stepHN costModel oracle hooks m s₀) ∧
    ((stepHN costModel oracle hooks m s₀).world.halted = false →
      AccIn (stepHN costModel oracle hooks m s₀))

/-- The open run of the lowered reactor of a program `p` from a start whose root block has
`p.mainData` bytes, with call hooks in whose run setting the lowerings of `init` and `step` are
sound, has `ReactorMarks`. The marks are chosen one reactor step at a time by `reactorH_next`. -/
theorem reactorH_marks (p : Program) (costModel : CostModel) (oracle : Oracle)
    (hooks : Callee → Option CallHook) (hH : MemHyp p)
    (hIS : MSoundAt ⟨costModel, oracle, some hooks⟩ p.init)
    (hSS : MSoundAt ⟨costModel, oracle, some hooks⟩ p.step)
    (start : Start) (hroot : start.root.size = p.mainData) :
    ∃ μ, ReactorMarks p costModel oracle hooks ((lowerProg p).init start) μ := by
  let s₀ := (lowerProg p).init start
  -- what holds at mark `k`
  let Inv : Nat → Nat → Prop := fun k n =>
    (SepH ⟨costModel, oracle, some hooks⟩ hooks n s₀ → MReactorRel p oracle k (stepHN costModel oracle hooks n s₀)) ∧
    ∀ m, m < n → SepH ⟨costModel, oracle, some hooks⟩ hooks m s₀ →
      HookPre hooks (stepHN costModel oracle hooks m s₀) ∧
      ((stepHN costModel oracle hooks m s₀).world.halted = false → AccIn (stepHN costModel oracle hooks m s₀))
  have hnext : ∀ k n, Inv k n → ∃ n', n < n' ∧ Inv (k + 1) n' ∧
      (SepH ⟨costModel, oracle, some hooks⟩ hooks n' s₀ →
        (stepHN costModel oracle hooks n' s₀).clock ≤
          (stepHN costModel oracle hooks n s₀).clock + p.stepSteps oracle costModel k) := by
    intro k n ⟨hR, hpre⟩
    obtain ⟨n', hlt, hR', hpre'⟩ := reactorH_next p costModel oracle hooks hH hIS hSS s₀ k n hR hpre
    exact ⟨n', hlt, ⟨fun h => (hR' h).1, hpre'⟩, fun h => (hR' h).2⟩
  -- the marks, chosen one reactor step at a time
  let g : (k : Nat) → {n // Inv k n} := fun k => Nat.rec (motive := fun k => {n // Inv k n})
    ⟨0, fun _ => ⟨start, hroot, rfl⟩, fun m hm => absurd hm (Nat.not_lt_zero _)⟩
    (fun k x => ⟨Classical.choose (hnext k x.1 x.2), (Classical.choose_spec (hnext k x.1 x.2)).2.1⟩) k
  have hg : ∀ k, (g (k + 1)).1 = Classical.choose (hnext k (g k).1 (g k).2) := fun _ => rfl
  refine ⟨fun k => (g k).1, ⟨rfl, fun k => ?_, fun k hs => ?_, fun k => (g k).2.2⟩⟩
  · rw [hg]; exact (Classical.choose_spec (hnext k (g k).1 (g k).2)).1
  · refine ⟨(g (k + 1)).2.1 hs, ?_⟩
    have := (Classical.choose_spec (hnext k (g k).1 (g k).2)).2.2
    rw [← hg] at this; exact this hs

/-- Every state of the open run of the lowered reactor of a program from a start whose root block
has `p.mainData` bytes, with call hooks in whose run setting the lowerings of `init` and `step` are
sound, meets the precondition of the hook it calls and accesses memory in a live block when it is
running, if the live blocks stayed apart up to it, because a mark lies past it (`reactorH_marks`). -/
theorem reactorH_hookPre (p : Program) (costModel : CostModel) (oracle : Oracle)
    (hooks : Callee → Option CallHook) (hH : MemHyp p)
    (hIS : MSoundAt ⟨costModel, oracle, some hooks⟩ p.init)
    (hSS : MSoundAt ⟨costModel, oracle, some hooks⟩ p.step)
    (start : Start) (hroot : start.root.size = p.mainData) (m : Nat)
    (hsep : SepH ⟨costModel, oracle, some hooks⟩ hooks m ((lowerProg p).init start)) :
    HookPre hooks (stepHN costModel oracle hooks m ((lowerProg p).init start)) ∧
      ((stepHN costModel oracle hooks m ((lowerProg p).init start)).world.halted = false →
        AccIn (stepHN costModel oracle hooks m ((lowerProg p).init start))) := by
  obtain ⟨μ, M⟩ := reactorH_marks p costModel oracle hooks hH hIS hSS start hroot
  -- the marks grow strictly, so mark `m + 1` lies past `m`
  have hge : ∀ k, k ≤ μ k := fun k => by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih => have := M.lt k; omega
  exact M.pre (m + 1) m (by have := hge (m + 1); omega) hsep

end Millipede.Flat

namespace Millipede.Comp.X64

/-- A Lin program `P` with imports `I` runs for ever from a state `t₀` and calls each import on its
precondition, when `t₀` is related to the start of the lowered reactor of a program `q`, each Lin
call of an import is a hooked call of the open Flat run (`Lin.ImpsMatch` with the callee map
`imps`), the lowerings of `q`'s `init` and `step` are sound with the imports run as hooks, and the
open Flat run keeps its live blocks apart at every step. The open Flat run meets every hook's
precondition and accesses live blocks while it runs (`Flat.reactorH_hookPre`), so
`Lin.orel_forever` carries it to the Lin run, and each Lin call of an import is a Flat one with the
same arguments, memory and world. -/
theorem reactor_linRuns {P : Lin.Prog} {q : Program} {imps : Flat.Callee → Option Imp} {I : ImpMap}
    {costModel : CostModel} {oracle : Oracle} {start : Millipede.Start} {t₀ : Lin.State}
    (hM : Lin.ImpsMatch P imps I) (hroot : start.root.size = q.mainData)
    (h₀ : Lin.Rel P ((Flat.lowerProg q).init start) t₀) (hH : Flat.MemHyp q)
    (hIS : Flat.MSoundAt (openRun costModel oracle imps) q.init)
    (hSS : Flat.MSoundAt (openRun costModel oracle imps) q.step)
    (hsep : ∀ m, Flat.SepH (openRun costModel oracle imps) (Imp.hooks oracle imps) m
      ((Flat.lowerProg q).init start)) :
    CallsMeet costModel P I oracle t₀ ∧ ∀ n, ∃ u, (osem costModel P I).run oracle t₀ n = some u := by
  -- every state of the open Flat run meets its hook's precondition and accesses a live block
  have hR : ∀ m, Flat.HookPre (Imp.hooks oracle imps) (onextN costModel imps oracle m ((Flat.lowerProg q).init start)) ∧
      ((onextN costModel imps oracle m ((Flat.lowerProg q).init start)).world.halted = false →
        Flat.AccIn (onextN costModel imps oracle m ((Flat.lowerProg q).init start))) := by
    intro m
    rw [onextN_eq_stepHN]
    exact Flat.reactorH_hookPre q costModel oracle _ hH hIS hSS start hroot m (hsep m)
  obtain ⟨hrun, hcall⟩ := Lin.orel_forever (costModel := costModel) (oracle := oracle) hM h₀
    fun m hw => Flat.memIn_of_accIn ((hR m).2 hw)
  refine ⟨fun j v im args d hv hw hx => ?_, hrun⟩
  -- a Lin call of an import is a Flat one of the same state
  obtain ⟨i, hi, hrel⟩ := hcall j v (im, args, d) hv hw hx
  have hwi : (onextN costModel imps oracle i ((Flat.lowerProg q).init start)).world.halted = false := by
    rw [← hrel.world]; exact hw
  have hc' := hookAt_hooks oracle imps (onextN costModel imps oracle i ((Flat.lowerProg q).init start))
  rw [hi] at hc'
  have := (hR i).1 hwi _ _ _ hc'
  rw [hrel.frame, hrel.mem, hrel.world]
  exact this

end Millipede.Comp.X64
