module

public import Millipede.Backend.Pipeline.StrengthCheck

/-!
# The soundness of the checker of strength reduction

The meaning of a `Fact` and the lemmas the soundness of `Strength.check` rests on: a fact's word
depends only on the slots it reads (`Fact.value_congr`), a step changes only what it writes
(`step_other`), and the arithmetic of a step of a fact's slot or index. The soundness theorem
itself, which joins `padded_keeps` with a lockstep simulation under the analysis's states, is not
yet proved, so the pass is not among `Backend.passes`.
-/

@[expose] public section

namespace Millipede.Backend.Strength

open Millipede.Lin
open Millipede.Flat (BinOp)

/-! ## What the facts mean -/

section Sound

variable {width : Nat}

/-- The word a fact's right side denotes. -/
def Fact.value (fact : Fact) (vals : Nat → Word width) : Word width :=
  (match fact.base with | some base => vals base | none => 0) +
    (vals fact.idx + BitVec.ofNat width fact.add) * BitVec.ofNat width fact.scale

/-- A fact holds of a valuation. -/
def Fact.Holds (vals : Nat → Word width) (fact : Fact) : Prop := vals fact.dst = fact.value vals

/-- A fact's right side depends only on the slots it reads. -/
theorem Fact.value_congr {fact : Fact} {vals vals' : Nat → Word width}
    (same : ∀ x ∈ fact.reads, vals' x = vals x) : fact.value vals' = fact.value vals := by
  obtain ⟨dst, base, idx, scale, add⟩ := fact
  cases base <;> simp_all [Fact.value, Fact.reads]

/-- A fact still holds where no slot it names changed. -/
theorem Fact.holds_keep {fact : Fact} {vals vals' : Nat → Word width}
    (same : ∀ x, fact.mentions x → vals' x = vals x) (holds : fact.Holds vals) :
    fact.Holds vals' := by
  unfold Fact.Holds at *
  rw [same fact.dst (by simp [Fact.mentions]), holds]
  exact (Fact.value_congr fun x hx => same x (by simp [Fact.mentions, hx])).symm

/-- A step of an instruction that is not a call changes only the slots it writes. -/
theorem step_other (setting : Setting Nat width) {code : List (Instr Nat)}
    {state next : State Nat width} {instr : Instr Nat} (hc : code[state.pc]? = some instr)
    (notCall : ∀ sym args dsts, instr ≠ .call sym args dsts)
    (h : step setting code state = some (.running next)) :
    ∀ x, x ∉ defsOf instr → next.vals x = state.vals x := by
  intro x hx
  have next1 : ∀ vals : Nat → Word width, some (state.next vals) = some (.running next) →
      next.vals = vals := by
    intro vals h; simp only [State.next, Option.some.injEq, Config.running.injEq] at h; rw [← h]
  have jump1 : ∀ l, state.jump code l = some (.running next) → next.vals = state.vals := by
    intro l h
    obtain ⟨p, -, h⟩ := Option.map_eq_some_iff.mp h
    simp only [Config.running.injEq] at h; rw [← h]
  cases instr with
  | call => exact absurd rfl (notCall _ _ _)
  | mov dst src =>
    rw [next1 _ ((step_mov setting hc).symm.trans h)]; simp_all [setVal, defsOf]
  | bin dst op lhs rhs =>
    rw [next1 _ ((step_bin setting hc).symm.trans h)]; simp_all [setVal, defsOf]
  | frameAddr dst offset =>
    rw [next1 _ ((step_frameAddr setting hc).symm.trans h)]; simp_all [setVal, defsOf]
  | load dst w addr offset =>
    rw [step_load setting hc] at h
    obtain ⟨v, -, h⟩ := Option.map_eq_some_iff.mp h
    rw [next1 _ (congrArg some h)]; simp_all [setVal, defsOf]
  | store w addr offset src =>
    rw [step_store setting hc] at h
    obtain ⟨m, -, h⟩ := Option.map_eq_some_iff.mp h
    simp only [Config.running.injEq] at h; rw [← h]
  | syscall args dst =>
    rw [step_syscall setting hc] at h
    obtain ⟨o, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨vals, hv, h⟩ := Option.map_eq_some_iff.mp h
    simp only [Config.running.injEq] at h; rw [← h]
    exact setVals_other hv (by simpa [defsOf] using hx)
  | label l => rw [next1 _ ((step_label setting hc).symm.trans h)]
  | jmp l => rw [jump1 l ((step_jmp setting hc).symm.trans h)]
  | jnz cond l =>
    rw [step_jnz setting hc] at h
    split at h
    · rw [jump1 l h]
    · rw [next1 _ h]
  | jcmp cmp lhs rhs l =>
    rw [step_jcmp setting hc] at h
    split at h
    · rw [jump1 l h]
    · rw [next1 _ h]
  | ret vals => rw [step_ret setting hc] at h; cases h
  | tick n =>
    rw [step_tick setting hc] at h
    simp only [Option.some.injEq, Config.running.injEq] at h; rw [← h]

/-- A step of `bin` sets its destination. -/
theorem step_bin_vals (setting : Setting Nat width) {code : List (Instr Nat)}
    {state next : State Nat width} {dst : Nat} {op : BinOp} {lhs rhs : Operand Nat}
    (hc : code[state.pc]? = some (.bin dst op lhs rhs))
    (h : step setting code state = some (.running next)) :
    next.vals = setVal state.vals dst
      (op.eval (Operand.eval state.vals lhs) (Operand.eval state.vals rhs)) := by
  rw [step_bin setting hc] at h
  simp only [State.next, Option.some.injEq, Config.running.injEq] at h
  rw [← h]

/-- What `slotStep` finds. -/
theorem slotStep_some {instr : Instr Nat} {step : SlotStep} (h : slotStep instr = some step) :
    instr = .bin step.slot .add (.loc step.slot) (.imm step.amount) := by
  unfold slotStep at h
  split at h
  · split at h
    · simp only [Option.some.injEq] at h
      subst h; subst_vars; rfl
    · simp at h
  · simp at h

/-- The arithmetic of a fact whose slot steps: `(i + (a + e / k)) * k = (i + a) * k + e`. -/
theorem step_slot_arith (a e k : Nat) (x base : Word width) (dvd : e % k = 0) :
    base + (x + BitVec.ofNat width (a + e / k)) * BitVec.ofNat width k =
      base + (x + BitVec.ofNat width a) * BitVec.ofNat width k + BitVec.ofNat width e := by
  have he : e = e / k * k := (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero dvd)).symm
  conv => rhs; rw [he]
  simp only [BitVec.ofNat_add, BitVec.ofNat_mul]
  grind

/-- The arithmetic of a fact whose index steps: `((i + e) + (a - e)) * k = (i + a) * k`. -/
theorem step_idx_arith (a e k : Nat) (x base : Word width) (le : e ≤ a) :
    base + ((x + BitVec.ofNat width e) + BitVec.ofNat width (a - e)) * BitVec.ofNat width k =
      base + (x + BitVec.ofNat width a) * BitVec.ofNat width k := by
  have ha : a = e + (a - e) := by omega
  conv => rhs; rw [ha]
  simp only [BitVec.ofNat_add]
  grind


end Sound

end Millipede.Backend.Strength
