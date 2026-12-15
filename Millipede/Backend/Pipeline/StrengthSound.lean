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


/- Draft, not yet elaborated: the rest of the soundness proof.

/-- **A fact that holds before an instruction holds after it, as `Fact.after` moves it.** -/
theorem after_holds (setting : Setting Nat width) {code : List (Instr Nat)}
    {state next : State Nat width} {instr : Instr Nat} (hc : code[state.pc]? = some instr)
    (h : step setting code state = some (.running next)) {fact fact' : Fact}
    (holds : fact.Holds state.vals) (after : fact.after instr = some fact') :
    fact'.Holds next.vals := by
  unfold Fact.after at after
  split at after
  · simp at after
  rename_i notCall
  have other := step_other setting hc (fun sym args dsts eq => notCall sym args dsts eq) h
  split at after
  · rename_i step hstep
    have eq := slotStep_some hstep
    subst eq
    have vals := step_bin_vals setting hc h
    simp only [Operand.eval, BinOp.eval] at vals
    obtain ⟨dst, base, idx, scale, add⟩ := fact
    obtain ⟨slot, amount⟩ := step
    simp only [Fact.Holds, Fact.value, Fact.reads, Fact.mentions] at holds ⊢ after
    by_cases c1 : dst = slot ∧ ¬slot ∈ idx :: base.toList ∧ 0 < scale ∧ amount % scale = 0
    · -- the fact's slot steps: its word grows by the step, and its index is ahead by more
      rw [ite_cond_eq_true _ _ (eq_true c1), Option.some.injEq] at after
      obtain ⟨rfl, notRead, -, dvd⟩ := c1
      subst after
      cases base <;> simp_all [setVal, step_slot_arith, eq_comm]
    rw [ite_cond_eq_false _ _ (eq_false c1)] at after
    by_cases c2 : idx = slot ∧ dst ≠ slot ∧ base ≠ some slot ∧ amount ≤ add
    · -- the fact's index steps: it is ahead by less
      rw [ite_cond_eq_true _ _ (eq_true c2), Option.some.injEq] at after
      obtain ⟨rfl, ne, nb, le⟩ := c2
      subst after
      cases base with
      | none =>
        simp only [vals, setVal, ne, ↓reduceIte, holds]
        exact (step_idx_arith add amount scale (state.vals idx) 0 le).symm
      | some b =>
        have hb : b ≠ idx := fun e => nb (by rw [e])
        simp only [vals, setVal, ne, hb, ↓reduceIte, holds]
        exact (step_idx_arith add amount scale (state.vals idx) (state.vals b) le).symm
    rw [ite_cond_eq_false _ _ (eq_false c2)] at after
    -- the fact names nothing the step writes
    by_cases c3 : (dst == slot || (idx :: base.toList).contains slot) = true
    · simp [c3] at after
    rw [ite_cond_eq_false _ _ (eq_false c3), Option.some.injEq] at after
    subst after
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem, not_or] at c3
    cases base <;> simp_all [setVal, eq_comm]
  · split at after
    · simp at after
    · rename_i free
      cases after
      exact Fact.holds_keep (fun x hx => other x fun mem => by
        simp only [List.any_eq_false] at free
        exact free x mem hx) holds

/-- **The facts an instruction establishes hold after it.** -/
theorem gen_holds (setting : Setting Nat width) {code : List (Instr Nat)}
    {state next : State Nat width} {instr : Instr Nat} (hc : code[state.pc]? = some instr)
    (h : step setting code state = some (.running next)) {facts : List Fact}
    (holds : ∀ fact ∈ facts, fact.Holds state.vals) (track : Nat → Bool) :
    ∀ fact ∈ gen track facts instr, fact.Holds next.vals := by
  intro fact mem
  unfold gen at mem
  split at mem
  · rename_i dst op lhs rhs
    split at mem
    · have vals := step_bin_vals setting hc h
      unfold genBin at mem
      split at mem
      · -- a product of a slot and a constant
        split at mem
        · rename_i ne
          simp only [List.mem_singleton] at mem
          subst mem
          simp [Fact.Holds, Fact.value, vals, setVal, Operand.eval, BinOp.eval, Ne.symm ne]
        · simp at mem
      · -- a sum of a base and a slot, and the facts about the slot it carries
        rename_i idx
        split at mem
        · rename_i ne
          simp only [List.mem_append, List.mem_filterMap] at mem
          rcases mem with plain | ⟨fact₀, mem₀, carried⟩
          · split at plain
            · rename_i ne'
              simp only [List.mem_singleton] at plain
              subst plain
              simp [Fact.Holds, Fact.value, vals, setVal, Operand.eval, BinOp.eval, Ne.symm ne,
                Ne.symm ne']
            · simp at plain
          · split at carried
            · rename_i cond
              obtain ⟨hdst, hbase, hidx⟩ := cond
              simp only [Option.some.injEq] at carried
              subst carried
              have h₀ := holds fact₀ mem₀
              simp only [Fact.Holds, Fact.value, hbase, hdst] at h₀
              simp [Fact.Holds, Fact.value, vals, setVal, Operand.eval, BinOp.eval, Ne.symm ne,
                Ne.symm hidx, h₀]
            · simp at carried
        · simp at mem
      · simp at mem
    · simp at mem
  · simp at mem

/-- **The facts `transfer` gives hold after the instruction**, when the facts before it held. -/
theorem transfer_holds (setting : Setting Nat width) {code : List (Instr Nat)}
    {state next : State Nat width} {instr : Instr Nat} (hc : code[state.pc]? = some instr)
    (h : step setting code state = some (.running next)) {facts : List Fact}
    (holds : ∀ fact ∈ facts, fact.Holds state.vals) (track : Nat → Bool) :
    ∀ fact ∈ transfer track facts instr, fact.Holds next.vals := by
  intro fact mem
  simp only [transfer, List.mem_append, List.mem_filterMap] at mem
  rcases mem with ⟨fact₀, mem₀, after⟩ | mem
  · exact after_holds setting hc h (holds fact₀ mem₀) after
  · exact gen_holds setting hc h holds track fact mem

-/

end Sound

end Millipede.Backend.Strength
