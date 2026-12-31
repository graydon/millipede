module

public import Millipede.Compile.LowerSimValueProofs

/-!
# The simulation of checked arithmetic

Checked arithmetic computes a result value together with an overflow flag and stores the resulting
`Result` enum into memory. On 32-bit targets, 64-bit checked operations compute two 32-bit limbs
plus an overflow flag.

`CheckedSlots`, `ComputedOk`, and `Computed` unify the post-states of narrow and 64-bit checked
computations. `CheckedTail` and `CheckedTail.reaches` unify narrow and 64-bit `Result` memory
tails via aligned store overlays (`tailStores_reaches`), and `checked_sim` composes operand
evaluation, arithmetic, and `EvalCommit.Ready.toMem` or `EvalCommit.Ready.toNone` into `ExpSim`.
-/

namespace Millipede.Lower.Sim

open Millipede.Core

/-- Evaluates a `freshSlot` bind directly into the continuation from the bumped allocator. -/
private theorem freshSlot_bind_eq {α : Type} {f : Nat → M α} {alloc : Alloc} :
    (freshSlot >>= f) alloc = f alloc.nextSlot { alloc with nextSlot := alloc.nextSlot + 1 } :=
  rfl

/-- Evaluates a `pure` bind directly into its continuation. -/
private theorem pure_bind_eq {α β : Type} {x : α} {f : α → M β} {alloc : Alloc} :
    (pure x >>= f) alloc = f x alloc :=
  rfl

/-! ## Unified checked computation outcome -/

/-- Where a checked arithmetic computation leaves its value before storing the `Result` enum. This
is data. -/
private inductive CheckedSlots where
  /-- single machine-word result slot -/
  | narrow (val : Nat)
  /-- low and high 32-bit limb slots on 32-bit targets -/
  | wide (lo hi : Nat)

/-- Whether frame `f` holds the numeric value `n` in `slots`. -/
private def CheckedSlots.holds {width : Width} (f : Flat.Frame width.bits) (n : Nat) :
    CheckedSlots → Prop
  | .narrow r => f.slots r = BitVec.ofNat width.bits n
  | .wide rlo rhi =>
    f.slots rlo = BitVec.ofNat width.bits (n % 2 ^ 32) ∧
      f.slots rhi = BitVec.ofNat width.bits (n / 2 ^ 32)

/-- Non-overflow post-state of a narrow or 64-bit checked operation. This is proof-only evidence. -/
private structure ComputedOk (width : Width) (slots : CheckedSlots) (bad : Nat)
    (fst' : Flat.State width.bits) (res : Val) (ty : Scalar) (n : Nat) : Prop where
  /-- Core result is `.ok (.scalar ty n)` -/
  resEq : res = .ok (.scalar ty n)
  /-- result number fits in `ty` -/
  lt : n < ty.size width
  /-- overflow flag slot is zero -/
  badZero : fst'.frame.slots bad = 0
  /-- result slot(s) hold `n` -/
  valEq : slots.holds fst'.frame n

/-- Post-state of a narrow or 64-bit checked computation preserving slots below `baseSlot` and all
memory. This is proof-only evidence. -/
private structure Computed (width : Width) (baseSlot bad : Nat) (slots : CheckedSlots)
    (fst fst' : Flat.State width.bits) (res : Val) (ty : Scalar) : Prop where
  /-- computation preserves every slot below `baseSlot` and all memory -/
  frame : FramePreserved (Footprint.fresh baseSlot) 0 fst fst'
  /-- either no overflow (`ComputedOk`) or overflow (`err ()` with nonzero `bad`) -/
  outcome :
    (∃ n, ComputedOk width slots bad fst' res ty n) ∨ (res = .err .unit ∧ fst'.frame.slots bad ≠ 0)

/-! ## Narrow checked arithmetic -/

/-- Context for narrow checked arithmetic computation lemmas. This is data. -/
private structure ComputeCtx (width : Width) where
  /-- Flat execution context -/
  ctx : Flat.Ctx width.bits
  /-- starting Flat state -/
  fst : Flat.State width.bits
  /-- left operand -/
  a : Flat.Operand
  /-- right operand -/
  b : Flat.Operand
  /-- left numeric value -/
  x : Nat
  /-- right numeric value -/
  y : Nat
  /-- destination slot for the result value -/
  r : Nat
  /-- operand scalar type -/
  ty : Scalar
  /-- expected Core `Result` value -/
  res : Val

/-- What a narrow checked operation's code needs of its operands and slots. This is proof-only
evidence. -/
private structure ComputeReady {width : Width} (c : ComputeCtx width) : Prop where
  /-- the first operand's word -/
  lhsEval : c.a.eval c.fst.frame = BitVec.ofNat width.bits c.x
  /-- the second operand's word -/
  rhsEval : c.b.eval c.fst.frame = BitVec.ofNat width.bits c.y
  /-- the first operand's slots lie below `c.r` -/
  aBelow : ∀ m ∈ operandSlots c.a, m < c.r
  /-- the second operand's slots lie below `c.r` -/
  bBelow : ∀ m ∈ operandSlots c.b, m < c.r
  /-- the first number is of the type -/
  lhsLt : c.x < c.ty.size width
  /-- the second number is of the type -/
  rhsLt : c.y < c.ty.size width
  /-- the type is a whole word or at most a byte -/
  size : c.ty.size width = 2 ^ width.bits ∨ c.ty.size width ≤ 256

/-- Unpacks `CheckedOp.apply` for addition into overflow and non-overflow cases. -/
private theorem checked_add_apply {width : Width} {ty : Scalar} {x y : Nat} {res : Val}
    (h : CheckedOp.apply width .add ty x y = some res) :
    (x + y < ty.size width ∧ res = .ok (.scalar ty (x + y))) ∨
      (ty.size width ≤ x + y ∧ res = .err .unit) := by
  simp only [CheckedOp.apply] at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    split
    · exact .inl ⟨‹_›, rfl⟩
    · exact .inr ⟨Nat.le_of_not_lt ‹_›, rfl⟩
  · cases h

/-- Unpacks `CheckedOp.apply` for multiplication into overflow and non-overflow cases. -/
private theorem checked_mul_apply {width : Width} {ty : Scalar} {x y : Nat} {res : Val}
    (h : CheckedOp.apply width .mul ty x y = some res) :
    (x * y < ty.size width ∧ res = .ok (.scalar ty (x * y))) ∨
      (ty.size width ≤ x * y ∧ res = .err .unit) := by
  simp only [CheckedOp.apply] at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    split
    · exact .inl ⟨‹_›, rfl⟩
    · exact .inr ⟨Nat.le_of_not_lt ‹_›, rfl⟩
  · cases h

/-- Unpacks `CheckedOp.apply` for subtraction into non-underflow and underflow cases. -/
private theorem checked_sub_apply {width : Width} {ty : Scalar} {x y : Nat} {res : Val}
    (h : CheckedOp.apply width .sub ty x y = some res) (hx : x < ty.size width) :
    (y ≤ x ∧ x - y < ty.size width ∧ res = .ok (.scalar ty (x - y))) ∨
      (x < y ∧ res = .err .unit) := by
  simp only [CheckedOp.apply] at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    by_cases le : y ≤ x
    · exact .inl ⟨le, by omega, by simp [le]⟩
    · exact .inr ⟨by omega, by simp [le]⟩
  · cases h

/-- A pure narrow checked statement writing only slots `≥ c.r` establishes `Reaches` and
`Computed`. -/
private theorem ComputeCtx.ofPure {width : Width} {c : ComputeCtx width} {code : Flat.Stmt}
    (hPure : isPure code = true) (hWrites : ∀ d ∈ pureWrites code, c.r ≤ d)
    (hPost :
      (∃ n,
          ComputedOk width (.narrow c.r) (c.r + 1) { c.fst with frame := runPure c.fst.frame code }
            c.res c.ty n) ∨
        (c.res = .err .unit ∧ (runPure c.fst.frame code).slots (c.r + 1) ≠ 0)) :
    ∃ fst',
      Reaches c.ctx code c.fst fst' ∧
        Computed width c.r (c.r + 1) (.narrow c.r) c.fst fst' c.res c.ty :=
  ⟨{ c.fst with frame := runPure c.fst.frame code }, Reaches.of_isPure hPure,
    ⟨FramePreserved.of_isPure hPure fun d hd => by simpa only [Footprint.fresh] using hWrites d hd,
      hPost⟩⟩

/-- Word-width bounds for valid target widths: nonzero bits and `2 ^ bits > 65536`. -/
private theorem width_word_bounds (width : Width) : width.bits ≠ 0 ∧ 65536 < 2 ^ width.bits := by
  rcases width.valid with h | h <;> rw [h] <;> decide

/-- Both narrow checked operands fit inside a machine word. -/
private theorem ComputeReady.operandsInWord {width : Width} {c : ComputeCtx width}
    (ready : ComputeReady c) : c.x < 2 ^ width.bits ∧ c.y < 2 ^ width.bits := by
  have := width_word_bounds width
  have := ready.lhsLt
  have := ready.rhsLt
  have := ready.size
  exact ⟨by omega, by omega⟩

/-- The code of a narrow checked addition leaves the sum and overflow flag in `(c.r, c.r + 1)`. -/
private theorem compute_add {width : Width} {c : ComputeCtx width} (ready : ComputeReady c)
    (h : CheckedOp.apply width .add c.ty c.x c.y = some c.res) :
    ∃ fst',
      Reaches c.ctx
          (seqs
            [.bin c.r .add c.a c.b,
              if c.ty.size width - 1 + 1 = 2 ^ width.bits then .bin (c.r + 1) .ult (.slot c.r) c.a
              else .bin (c.r + 1) .ult (.imm (c.ty.size width - 1)) (.slot c.r)])
          c.fst fst' ∧
        Computed width c.r (c.r + 1) (.narrow c.r) c.fst fst' c.res c.ty := by
  have hW := width_word_bounds width
  obtain ⟨hxw, hyw⟩ := ready.operandsInWord
  have hx := ready.lhsLt
  have hy := ready.rhsLt
  have size := ready.size
  have hMaxLt : c.ty.size width - 1 < 2 ^ width.bits := by omega
  have hCases := checked_add_apply h
  have hWr :
    ∀ s, pureWrites s = [c.r + 1] → ∀ d ∈ pureWrites (seqs [.bin c.r .add c.a c.b, s]), c.r ≤ d :=
    fun s hs d hd => by
    simp only [pureWrites, seqs, hs, List.mem_append, List.mem_singleton] at hd
    omega
  split
  · refine c.ofPure rfl (hWr _ rfl) ?_
    rcases hCases with ⟨lt, hRes⟩ | ⟨ge, hRes⟩
    · refine .inl ⟨c.x + c.y, hRes, lt, ?_, ?_⟩
      · dsimp only [runPure, seqs]
        simp (disch := omega) only [Frame.set_slots, ↓reduceIte, Operand.eval_slot,
          operand_eval_set_ge ready.aBelow, ready.lhsEval, ready.rhsEval, Flat.BinOp.eval,
          BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hxw, Nat.mod_eq_of_lt hyw]
        rw [Nat.mod_eq_of_lt (show c.x + c.y < 2 ^ width.bits by omega)]
        exact ite_eq_right (by omega)
      · dsimp only [CheckedSlots.holds, runPure, seqs]
        simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte, ready.lhsEval,
          ready.rhsEval, Flat.BinOp.eval]
        exact BitVec.ofNat_add_ofNat _ _
    · refine .inr ⟨hRes, ?_⟩
      dsimp only [runPure, seqs]
      simp (disch := omega) only [Frame.set_slots, ↓reduceIte, Operand.eval_slot,
        operand_eval_set_ge ready.aBelow, ready.lhsEval, ready.rhsEval, Flat.BinOp.eval,
        BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hxw, Nat.mod_eq_of_lt hyw]
      have hlt_lt : (c.x + c.y) % 2 ^ width.bits < c.x := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      simp [hlt_lt, hW.1]
  · refine c.ofPure rfl (hWr _ rfl) ?_
    rcases hCases with ⟨lt, hRes⟩ | ⟨ge, hRes⟩
    · refine .inl ⟨c.x + c.y, hRes, lt, ?_, ?_⟩
      · dsimp only [runPure, seqs]
        simp (disch := omega) only [Frame.set_slots, ↓reduceIte, Operand.eval_slot,
          Operand.eval_imm, ready.lhsEval, ready.rhsEval, Flat.BinOp.eval, BitVec.toNat_add,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt hxw, Nat.mod_eq_of_lt hyw, Nat.mod_eq_of_lt hMaxLt]
        rw [Nat.mod_eq_of_lt (show c.x + c.y < 2 ^ width.bits by omega)]
        exact ite_eq_right (by omega)
      · dsimp only [CheckedSlots.holds, runPure, seqs]
        simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte, ready.lhsEval,
          ready.rhsEval, Flat.BinOp.eval]
        exact BitVec.ofNat_add_ofNat _ _
    · refine .inr ⟨hRes, ?_⟩
      dsimp only [runPure, seqs]
      simp (disch := omega) only [Frame.set_slots, ↓reduceIte, Operand.eval_slot, Operand.eval_imm,
        ready.lhsEval, ready.rhsEval, Flat.BinOp.eval, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hxw, Nat.mod_eq_of_lt hyw]
      simp [Nat.mod_eq_of_lt (show c.x + c.y < 2 ^ width.bits by omega), Nat.mod_eq_of_lt hMaxLt,
        hW.1]
      omega

/-- The code of a narrow checked subtraction leaves the difference and borrow flag in
`(c.r, c.r + 1)`. -/
private theorem compute_sub {width : Width} {c : ComputeCtx width} (ready : ComputeReady c)
    (h : CheckedOp.apply width .sub c.ty c.x c.y = some c.res) :
    ∃ fst',
      Reaches c.ctx (seqs [.bin c.r .sub c.a c.b, .bin (c.r + 1) .ult c.a c.b]) c.fst fst' ∧
        Computed width c.r (c.r + 1) (.narrow c.r) c.fst fst' c.res c.ty := by
  have hW := width_word_bounds width
  obtain ⟨hxw, hyw⟩ := ready.operandsInWord
  have hx := ready.lhsLt
  refine
    c.ofPure rfl
      (fun d hd => by
        simp only [pureWrites, seqs, List.mem_append, List.mem_singleton] at hd
        omega)
      ?_
  rcases checked_sub_apply h hx with ⟨le, lt, hRes⟩ | ⟨lt, hRes⟩
  · refine .inl ⟨c.x - c.y, hRes, lt, ?_, ?_⟩
    · dsimp only [runPure, seqs]
      simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte,
        operand_eval_set_ge ready.aBelow, operand_eval_set_ge ready.bBelow, ready.lhsEval,
        ready.rhsEval, Flat.BinOp.eval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hxw,
        Nat.mod_eq_of_lt hyw]
    · dsimp only [CheckedSlots.holds, runPure, seqs]
      simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte, ready.lhsEval,
        ready.rhsEval, Flat.BinOp.eval]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hxw, Nat.mod_eq_of_lt hyw,
        Nat.mod_eq_of_lt (show c.x - c.y < 2 ^ width.bits by omega)]
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  · refine .inr ⟨hRes, ?_⟩
    dsimp only [runPure, seqs]
    simp (disch := omega) only [Frame.set_slots, ↓reduceIte, operand_eval_set_ge ready.aBelow,
      operand_eval_set_ge ready.bBelow, ready.lhsEval, ready.rhsEval, Flat.BinOp.eval,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hxw, Nat.mod_eq_of_lt hyw]
    simp [hW.1, lt]

/-- Full-word branch of `compute_mul` when `c.ty` occupies a whole machine word. -/
private theorem compute_mul_full {width : Width} {c : ComputeCtx width} (ready : ComputeReady c)
    (hFull : c.ty.size width - 1 + 1 = 2 ^ width.bits)
    (cases :
      (c.x * c.y < c.ty.size width ∧ c.res = .ok (.scalar c.ty (c.x * c.y))) ∨
        (c.ty.size width ≤ c.x * c.y ∧ c.res = .err .unit)) :
    ∃ fst',
      Reaches c.ctx
          (seqs
            [.bin c.r .mul c.a c.b, .bin (c.r + 2) .udiv (.slot c.r) c.a,
              .bin (c.r + 1) .ne (.slot (c.r + 2)) c.b, .bin (c.r + 3) .ne c.a (.imm 0),
              .bin (c.r + 1) .band (.slot (c.r + 1)) (.slot (c.r + 3))])
          c.fst fst' ∧
        Computed width c.r (c.r + 1) (.narrow c.r) c.fst fst' c.res c.ty := by
  have hW := width_word_bounds width
  obtain ⟨hxw, hyw⟩ := ready.operandsInWord
  refine
    c.ofPure rfl
      (fun d hd => by
        simp only [pureWrites, seqs, List.mem_append, List.mem_singleton] at hd
        omega)
      ?_
  by_cases zero : c.x = 0
  · rcases cases with ⟨lt, hRes⟩ | ⟨ge, -⟩
    · refine .inl ⟨0, by simpa [zero] using hRes, by simpa [zero] using lt, ?_, ?_⟩
      · dsimp only [runPure, seqs]
        simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte, Operand.eval_slot,
          Operand.eval_imm, operand_eval_set_ge ready.aBelow, operand_eval_set_ge ready.bBelow,
          ready.lhsEval, ready.rhsEval, zero, Flat.BinOp.eval, BitVec.ofNat_mul_ofNat, Nat.zero_mul]
        simp
      · dsimp only [CheckedSlots.holds, runPure, seqs]
        simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte, ready.lhsEval,
          ready.rhsEval, zero, Flat.BinOp.eval, BitVec.ofNat_mul_ofNat, Nat.zero_mul]
    · have := ready.lhsLt
      rw [zero, Nat.zero_mul] at ge
      omega
  · have hpos : 0 < 2 ^ width.bits := Nat.two_pow_pos width.bits
    have small : c.x * c.y % 2 ^ width.bits / c.x < 2 ^ width.bits :=
      Nat.lt_of_le_of_lt (Nat.div_le_self _ c.x) (Nat.mod_lt _ hpos)
    have q :
      BitVec.ofNat width.bits (c.x * c.y) / BitVec.ofNat width.bits c.x =
        BitVec.ofNat width.bits (c.x * c.y % 2 ^ width.bits / c.x) :=
      BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt hxw, Nat.mod_eq_of_lt small])
    have hxNe0 : BitVec.ofNat width.bits c.x ≠ 0 := by
      simpa using mt (ofNat_eq_iff c.x 0 hxw hpos).1 zero
    rcases cases with ⟨lt, hRes⟩ | ⟨ge, hRes⟩
    · refine .inl ⟨c.x * c.y, hRes, lt, ?_, ?_⟩
      · dsimp only [runPure, seqs]
        simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte, Operand.eval_slot,
          Operand.eval_imm, operand_eval_set_ge ready.aBelow, operand_eval_set_ge ready.bBelow,
          ready.lhsEval, ready.rhsEval, Flat.BinOp.eval, BitVec.ofNat_mul_ofNat, hxNe0,
          mt (ofNat_eq_iff c.x 0 hxw hpos).1 zero, q, ofNat_eq_iff _ _ small hyw]
        rw [Nat.mod_eq_of_lt (by omega), Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero zero)]
        simp
      · dsimp only [CheckedSlots.holds, runPure, seqs]
        simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte, ready.lhsEval,
          ready.rhsEval, Flat.BinOp.eval, BitVec.ofNat_mul_ofNat]
    · refine .inr ⟨hRes, ?_⟩
      dsimp only [runPure, seqs]
      simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte, Operand.eval_slot,
        Operand.eval_imm, operand_eval_set_ge ready.aBelow, operand_eval_set_ge ready.bBelow,
        ready.lhsEval, ready.rhsEval, Flat.BinOp.eval, BitVec.ofNat_mul_ofNat, hxNe0,
        mt (ofNat_eq_iff c.x 0 hxw hpos).1 zero, q, ofNat_eq_iff _ _ small hyw]
      have le := Nat.div_mul_le_self (c.x * c.y % 2 ^ width.bits) c.x
      have hNe : c.x * c.y % 2 ^ width.bits / c.x ≠ c.y := fun eq => by
        have := Nat.mod_lt (c.x * c.y) hpos
        rw [eq, Nat.mul_comm c.y c.x] at le
        omega
      simp [hW.1, hNe]

/-- The code of a narrow checked multiplication leaves the product and overflow flag in
`(c.r, c.r + 1)`. -/
private theorem compute_mul {width : Width} {c : ComputeCtx width} (ready : ComputeReady c)
    (h : CheckedOp.apply width .mul c.ty c.x c.y = some c.res) :
    ∃ fst',
      Reaches c.ctx
          (if c.ty.size width - 1 + 1 = 2 ^ width.bits then
            seqs
              [.bin c.r .mul c.a c.b, .bin (c.r + 2) .udiv (.slot c.r) c.a,
                .bin (c.r + 1) .ne (.slot (c.r + 2)) c.b, .bin (c.r + 3) .ne c.a (.imm 0),
                .bin (c.r + 1) .band (.slot (c.r + 1)) (.slot (c.r + 3))]
          else
            seqs
              [.bin c.r .mul c.a c.b, .bin (c.r + 1) .ult (.imm (c.ty.size width - 1)) (.slot c.r)])
          c.fst fst' ∧
        Computed width c.r (c.r + 1) (.narrow c.r) c.fst fst' c.res c.ty := by
  have hW := width_word_bounds width
  have hx := ready.lhsLt
  have hy := ready.rhsLt
  have size := ready.size
  have hCases := checked_mul_apply h
  split
  · exact compute_mul_full ready ‹_› hCases
  · have hProdLe := Nat.mul_le_mul (show c.x ≤ 255 by omega) (show c.y ≤ 255 by omega)
    refine
      c.ofPure rfl
        (fun d hd => by
          simp only [pureWrites, seqs, List.mem_append, List.mem_singleton] at hd
          omega)
        ?_
    rcases hCases with ⟨lt, hRes⟩ | ⟨ge, hRes⟩
    · refine .inl ⟨c.x * c.y, hRes, lt, ?_, ?_⟩
      · dsimp only [runPure, seqs]
        simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte, Operand.eval_slot,
          Operand.eval_imm, ready.lhsEval, ready.rhsEval, Flat.BinOp.eval, BitVec.ofNat_mul_ofNat,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show c.x * c.y < 2 ^ width.bits by omega),
          Nat.mod_eq_of_lt (show c.ty.size width - 1 < 2 ^ width.bits by omega)]
      · dsimp only [CheckedSlots.holds, runPure, seqs]
        simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte, ready.lhsEval,
          ready.rhsEval, Flat.BinOp.eval, BitVec.ofNat_mul_ofNat]
    · refine .inr ⟨hRes, ?_⟩
      dsimp only [runPure, seqs]
      simp (disch := omega) only [Frame.set_slots, ↓reduceIte, Operand.eval_slot, Operand.eval_imm,
        ready.lhsEval, ready.rhsEval, Flat.BinOp.eval, BitVec.ofNat_mul_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show c.x * c.y < 2 ^ width.bits by omega),
        Nat.mod_eq_of_lt (show c.ty.size width - 1 < 2 ^ width.bits by omega)]
      simp [hW.1]
      omega

/-! ## Unified `Result` memory tail (`CheckedTail`) -/

/-- A `Result` of a narrow scalar takes `2 * width.bytes` bytes. -/
private theorem result_size (width : Width) (ty : Scalar) (ht : ¬(width.bytes < ty.bytes width)) :
    Ty.size width (.result .unit (.scalar ty)) = 2 * width.bytes := by
  rcases width.valid with hw | hw <;> cases width <;> simp at hw <;> subst hw <;> cases ty <;>
    simp_all [Ty.size, Ty.shape, TyList.shapes, Layout.enumShape, Layout.payloadOffset,
      Layout.maxAlign, Layout.maxSize, Layout.roundUp, Scalar.bytes, Width.bytes]

/-- The payload of a `Result` of a narrow scalar starts at offset `width.bytes`. -/
private theorem result_payload (width : Width) (ty : Scalar)
    (ht : ¬(width.bytes < ty.bytes width)) :
    Layout.payloadOffset width (TyList.shapes width (.cons (.scalar ty) (.cons .unit .nil))) =
      width.bytes := by
  rcases width.valid with hw | hw <;> cases width <;> simp at hw <;> subst hw <;> cases ty <;>
    simp_all [Layout.payloadOffset, TyList.shapes, Ty.shape, Layout.maxAlign, Scalar.bytes,
      Width.bytes, Layout.roundUp]

/-- On a 32-bit target, `Result () u64` occupies 16 bytes. -/
private theorem result_size_wide : Ty.size .w32 (.result .unit .u64) = 16 := by decide

/-- On a 32-bit target, the `u64` payload of `Result () u64` begins at byte offset 8. -/
private theorem result_payload_wide :
    Layout.payloadOffset .w32 (TyList.shapes .w32 (.cons .u64 (.cons .unit .nil))) = 8 := by decide

/-- Single aligned store descriptor within a `Result` tail. This is data. -/
private structure TailStore where
  /-- store access width -/
  wAcc : Flat.Width
  /-- byte offset inside the `Result` span -/
  offset : Nat
  /-- source operand being stored -/
  src : Flat.Operand

/-- Lowers a `TailStore` against destination base slot `addr` and offset `off`. -/
private def TailStore.stmt (addr off : Nat) (s : TailStore) : Flat.Stmt :=
  .store s.wAcc (.slot addr) (off + s.offset) s.src

/-- Applies a list of `TailStore` overlays sequentially to a destination byte buffer. -/
private def applyTailStores {w : Nat} (frame : Flat.Frame w) (buf : List UInt8) :
    List TailStore → List UInt8
  | [] => buf
  | s :: rest =>
    applyTailStores frame
      (Bytes.overlay buf s.offset (Memory.natBytes (s.src.eval frame).toNat s.wAcc.bytes)) rest

/-- `Bytes.overlay` preserves buffer length when the overlaid slice stays in bounds. -/
private theorem overlay_length_eq (buf patch : List UInt8) (offset : Nat)
    (h : offset + patch.length ≤ buf.length) :
    (Bytes.overlay buf offset patch).length = buf.length := by
  simp only [Bytes.overlay, List.length_append, List.length_take, List.length_drop]
  omega

/-- Unified descriptor for narrow and 64-bit `Result` memory tails. This is data. -/
private structure CheckedTail (width : Width) where
  /-- Flat execution context -/
  ctx : Flat.Ctx width.bits
  /-- starting Flat state after checked computation -/
  fst : Flat.State width.bits
  /-- path-home map for encoding -/
  homeOf : Path → Option PathHome
  /-- payload scalar type -/
  ty : Scalar
  /-- expected Core `Result` value -/
  res : Val
  /-- overflow flag slot -/
  badSlot : Nat
  /-- destination base slot -/
  addr : Nat
  /-- destination offset -/
  off : Nat
  /-- tag store width -/
  tagW : Flat.Width
  /-- number of zero-init tag-sized words (`2` for narrow, `4` for wide) -/
  zeroWords : Nat
  /-- payload store instructions in the non-overflow branch -/
  okStores : List TailStore

/-- Executing one `TailStore` overlays its bytes onto a destination buffer `buf`. -/
private theorem CheckedTail.store_overlay {width : Width} {t : CheckedTail width} {s : TailStore}
    {buf : List UInt8} (hSpan : DestSpan t.fst t.addr t.off buf.length)
    (inBounds : s.offset + s.wAcc.bytes ≤ buf.length) :
    Reaches t.ctx (s.stmt t.addr t.off)
      { t.fst with mem := t.fst.mem.writeBytes ((t.fst.frame.slots t.addr).toNat + t.off) buf }
      { t.fst with
        mem :=
          t.fst.mem.writeBytes ((t.fst.frame.slots t.addr).toNat + t.off)
            (Bytes.overlay buf s.offset
              (Memory.natBytes (s.src.eval t.fst.frame).toNat s.wAcc.bytes)) } := by
  have hFits := hSpan.fits
  have hPos : 0 < s.wAcc.bytes := by cases s.wAcc <;> decide
  have hStore :=
    Reaches.store (ctx := t.ctx) (st :=
      { t.fst with mem := t.fst.mem.writeBytes ((t.fst.frame.slots t.addr).toNat + t.off) buf })
      (base := .slot t.addr) (offset := t.off + s.offset) (src := s.src) (width := s.wAcc)
      (effectiveAddr_ofNat (base := (t.fst.frame.slots t.addr).toNat) (by omega) rfl)
      (by
        simpa [Memory.writable, Memory.writeBytes, Nat.add_assoc] using
          writable_within hSpan.writable (start := s.offset) (len := s.wAcc.bytes) inBounds)
  simp only [Memory.writeNat, ← Nat.add_assoc] at hStore
  simpa only [TailStore.stmt,
    Bytes.writeBytes_overlay t.fst.mem ((t.fst.frame.slots t.addr).toNat + t.off) s.offset buf
        (Memory.natBytes (s.src.eval t.fst.frame).toNat s.wAcc.bytes)
        (by simpa [Memory.natBytes_length] using inBounds)] using
    hStore

/-- Executing a list of in-bounds `TailStore`s overlays them sequentially onto `buf`. -/
private theorem CheckedTail.stores_overlay {width : Width} {t : CheckedTail width} :
    ∀ (ss : List TailStore) (buf : List UInt8),
      DestSpan t.fst t.addr t.off buf.length →
        (∀ s ∈ ss, s.offset + s.wAcc.bytes ≤ buf.length) →
        Reaches t.ctx (seqs (ss.map (TailStore.stmt t.addr t.off)))
          { t.fst with mem := t.fst.mem.writeBytes ((t.fst.frame.slots t.addr).toNat + t.off) buf }
          { t.fst with
            mem :=
              t.fst.mem.writeBytes ((t.fst.frame.slots t.addr).toNat + t.off)
                (applyTailStores t.fst.frame buf ss) }
  | [], _, _, _ => Reaches.skip _
  | s :: rest, buf, hSpan, hIn => by
    have hs := hIn s (by simp)
    have hFirst := t.store_overlay hSpan hs
    have hBufLen :
      (Bytes.overlay buf s.offset
            (Memory.natBytes (s.src.eval t.fst.frame).toNat s.wAcc.bytes)).length =
        buf.length :=
      overlay_length_eq _ _ _ (by simpa [Memory.natBytes_length] using hs)
    exact
      Reaches.seqs_cons hFirst
        (t.stores_overlay rest _ (by rwa [hBufLen]) fun s' hs' => by
          rw [hBufLen]
          exact hIn s' (by simp [hs']))

/-- Writing `k` consecutive zero words of width `t.tagW` starting at `t.off + pre.length` writes
`k * t.tagW.bytes` zero bytes. -/
private theorem CheckedTail.zero_words_reaches {width : Width} {t : CheckedTail width} :
    ∀ (k : Nat) (pre : List UInt8),
      DestSpan t.fst t.addr t.off (pre.length + k * t.tagW.bytes) →
        Reaches t.ctx
          (seqs
            ((List.range k).map fun i =>
              Flat.Stmt.store t.tagW (.slot t.addr) (t.off + (pre.length + i * t.tagW.bytes))
                (.imm 0)))
          { t.fst with mem := t.fst.mem.writeBytes ((t.fst.frame.slots t.addr).toNat + t.off) pre }
          { t.fst with
            mem :=
              t.fst.mem.writeBytes ((t.fst.frame.slots t.addr).toNat + t.off)
                (pre ++ Layout.zeros (k * t.tagW.bytes)) }
  | 0, pre, _ => by
    simp only [List.range_zero, List.map_nil, seqs, Nat.zero_mul, Layout.zeros, List.replicate_zero,
      List.append_nil]
    exact Reaches.skip _
  | k + 1, pre, hSpan => by
    have hFits := hSpan.fits
    have hZeroBytes : Memory.natBytes 0 t.tagW.bytes = Layout.zeros t.tagW.bytes := by
      cases t.tagW <;> decide
    have hPos : 0 < t.tagW.bytes := by cases t.tagW <;> decide
    have hStep :=
      Reaches.store (ctx := t.ctx) (st :=
        { t.fst with mem := t.fst.mem.writeBytes ((t.fst.frame.slots t.addr).toNat + t.off) pre })
        (base := .slot t.addr) (offset := t.off + pre.length) (src := .imm 0) (width := t.tagW)
        (effectiveAddr_ofNat (base := (t.fst.frame.slots t.addr).toNat)
          (by
            rw [Nat.succ_mul] at hFits
            omega)
          rfl)
        (by
          simpa [Memory.writable, Memory.writeBytes, Nat.add_assoc] using
            writable_within hSpan.writable (start := pre.length) (len := t.tagW.bytes)
              (by
                rw [Nat.succ_mul]
                omega))
    have hApp :=
      writeBytes_append t.fst.mem ((t.fst.frame.slots t.addr).toNat + t.off) pre
        (Layout.zeros t.tagW.bytes)
    simp only [Operand.eval_imm, BitVec.toNat_ofNat, Nat.zero_mod, Memory.writeNat,
      hZeroBytes] at hStep
    rw [← Nat.add_assoc, hApp] at hStep
    have hNextLen :
      (pre ++ Layout.zeros t.tagW.bytes).length + k * t.tagW.bytes =
        pre.length + (k + 1) * t.tagW.bytes := by
      simp [Layout.zeros, Nat.succ_mul, Nat.add_assoc, Nat.add_comm]
    have hRest := t.zero_words_reaches k (pre ++ Layout.zeros t.tagW.bytes) (by rwa [hNextLen])
    have hRange :
      ((List.range (k + 1)).map fun i =>
          Flat.Stmt.store t.tagW (.slot t.addr) (t.off + (pre.length + i * t.tagW.bytes))
            (.imm 0)) =
        Flat.Stmt.store t.tagW (.slot t.addr) (t.off + pre.length) (.imm 0) ::
          ((List.range k).map fun i =>
            Flat.Stmt.store t.tagW (.slot t.addr)
              (t.off + ((pre ++ Layout.zeros t.tagW.bytes).length + i * t.tagW.bytes))
              (.imm 0)) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [Nat.zero_mul, Nat.add_zero, Function.comp_def, Nat.succ_mul, List.length_append,
        Layout.zeros, List.length_replicate]
      congr 1
      apply List.map_congr_left
      intro i _
      congr 1
      omega
    rw [hRange]
    have hRep :
      Layout.zeros t.tagW.bytes ++ Layout.zeros (k * t.tagW.bytes) =
        Layout.zeros ((k + 1) * t.tagW.bytes) := by
      apply List.ext_getElem <;> simp [Layout.zeros, Nat.succ_mul, Nat.add_comm]
    refine Reaches.seqs_cons hStep ?_
    simpa [List.append_assoc, hRep] using hRest

/-- Statement emitted for a `CheckedTail`: zero-fill `zeroWords` words, then branch on `badSlot`. -/
private def tailCode (zeroWords : Nat) (tagW : Flat.Width) (badSlot addr off : Nat)
    (okStores : List TailStore) : Flat.Stmt :=
  seqs
    [seqs
        ((List.range zeroWords).map fun i =>
          Flat.Stmt.store tagW (.slot addr) (off + (0 + i * tagW.bytes)) (.imm 0)),
      .ite (.slot badSlot) (.store tagW (.slot addr) off (.imm 1))
        (seqs (.store tagW (.slot addr) off (.imm 0) :: okStores.map (TailStore.stmt addr off)))]

/-- Statement emitted for a `CheckedTail`. -/
private def CheckedTail.code {width : Width} (t : CheckedTail width) : Flat.Stmt :=
  tailCode t.zeroWords t.tagW t.badSlot t.addr t.off t.okStores

/-- Zero-filling `t.zeroWords` tag words from `t.fst` writes `t.zeroWords * t.tagW.bytes` zero
bytes. -/
private theorem CheckedTail.zero_reaches {width : Width} {t : CheckedTail width}
    (hSpan : DestSpan t.fst t.addr t.off (t.zeroWords * t.tagW.bytes)) :
    Reaches t.ctx
      (seqs
        ((List.range t.zeroWords).map fun i =>
          Flat.Stmt.store t.tagW (.slot t.addr) (t.off + (0 + i * t.tagW.bytes)) (.imm 0)))
      t.fst
      { t.fst with
        mem :=
          t.fst.mem.writeBytes ((t.fst.frame.slots t.addr).toNat + t.off)
            (Layout.zeros (t.zeroWords * t.tagW.bytes)) } := by
  simpa [writeBytes_nil] using t.zero_words_reaches t.zeroWords [] (by simpa using hSpan)

/-- Runs `t.code` in the overflow branch (`badSlot ≠ 0`), overlaying tag `1` at offset 0. -/
private theorem CheckedTail.err_reaches {width : Width} {t : CheckedTail width}
    (hSpan : DestSpan t.fst t.addr t.off (t.zeroWords * t.tagW.bytes)) (hZeroPos : 0 < t.zeroWords)
    (badNe : t.fst.frame.slots t.badSlot ≠ 0) :
    Reaches t.ctx t.code t.fst
      { t.fst with
        mem :=
          t.fst.mem.writeBytes ((t.fst.frame.slots t.addr).toNat + t.off)
            (Memory.natBytes 1 t.tagW.bytes ++
              Layout.zeros (t.zeroWords * t.tagW.bytes - t.tagW.bytes)) } := by
  have hOneMod : 1 % 2 ^ width.bits = 1 := by rcases width.valid with hw | hw <;> rw [hw] <;> decide
  have hTagLe : t.tagW.bytes ≤ t.zeroWords * t.tagW.bytes := Nat.le_mul_of_pos_left _ hZeroPos
  have hStore :=
    t.store_overlay (s := ⟨t.tagW, 0, .imm 1⟩) (buf := Layout.zeros (t.zeroWords * t.tagW.bytes))
      (by simpa [Layout.zeros] using hSpan) (by simpa [Layout.zeros] using hTagLe)
  have hOverlay :
    Bytes.overlay (Layout.zeros (t.zeroWords * t.tagW.bytes)) 0
        (Memory.natBytes ((Flat.Operand.imm 1).eval t.fst.frame).toNat t.tagW.bytes) =
      Memory.natBytes 1 t.tagW.bytes ++
        Layout.zeros (t.zeroWords * t.tagW.bytes - t.tagW.bytes) := by
    simp [Bytes.overlay, Flat.Operand.eval, BitVec.toNat_ofNat, hOneMod, Memory.natBytes_length,
      Layout.zeros, List.drop_replicate]
  rw [hOverlay] at hStore
  exact
    Reaches.seqs_cons (ss := [_]) (t.zero_reaches hSpan)
      (Reaches.ite_true (cond := .slot t.badSlot) (by simpa using badNe)
        (by simpa [TailStore.stmt] using hStore))

/-- Runs `t.code` in the non-overflow branch (`badSlot = 0`), overlaying tag `0` and `t.okStores`. -/
private theorem CheckedTail.ok_reaches {width : Width} {t : CheckedTail width}
    (hSpan : DestSpan t.fst t.addr t.off (t.zeroWords * t.tagW.bytes)) (hZeroPos : 0 < t.zeroWords)
    (badZero : t.fst.frame.slots t.badSlot = 0)
    (hIn : ∀ s ∈ t.okStores, s.offset + s.wAcc.bytes ≤ t.zeroWords * t.tagW.bytes) :
    Reaches t.ctx t.code t.fst
      { t.fst with
        mem :=
          t.fst.mem.writeBytes ((t.fst.frame.slots t.addr).toNat + t.off)
            (applyTailStores t.fst.frame (Layout.zeros (t.zeroWords * t.tagW.bytes))
              (⟨t.tagW, 0, .imm 0⟩ :: t.okStores)) } := by
  have hTagLe : t.tagW.bytes ≤ t.zeroWords * t.tagW.bytes := Nat.le_mul_of_pos_left _ hZeroPos
  have hAll :=
    t.stores_overlay (⟨t.tagW, 0, .imm 0⟩ :: t.okStores) (Layout.zeros (t.zeroWords * t.tagW.bytes))
      (by simpa [Layout.zeros] using hSpan)
      (fun s hs => by
        rcases List.mem_cons.1 hs with rfl | hs'
        · simpa [Layout.zeros] using hTagLe
        · simpa [Layout.zeros] using hIn s hs')
  exact
    Reaches.seqs_cons (ss := [_]) (t.zero_reaches hSpan)
      (Reaches.ite_false (cond := .slot t.badSlot) (by simpa using badZero)
        (by simpa [List.map_cons, TailStore.stmt] using hAll))

/-- Side conditions for a narrow `CheckedTail` writing `Result () t.ty`. This is proof-only
evidence. -/
private structure NarrowTailOk {width : Width} (t : CheckedTail width) (valSlot : Nat)
    (acc : Flat.Width) : Prop where
  /-- two zero-init tag words -/
  zeroWords : t.zeroWords = 2
  /-- single payload store of width `acc` at `width.bytes` -/
  okStores : t.okStores = [⟨acc, width.bytes, .slot valSlot⟩]
  /-- tag width matches target word size -/
  tagBytes : t.tagW.bytes = width.bytes
  /-- payload store width matches `t.ty` -/
  accBytes : acc.bytes = t.ty.bytes width
  /-- `t.ty` supports checked arithmetic -/
  hasChecked : t.ty.hasChecked = true
  /-- `t.ty` is not wider than a machine word -/
  notWide : ¬(width.bytes < t.ty.bytes width)
  /-- destination span of `2 * width.bytes` is writable and fits -/
  span : DestSpan t.fst t.addr t.off (2 * width.bytes)

/-- Narrow `CheckedTail` writes the `Result () ty` encoding in both overflow and non-overflow
branches. -/
private theorem checked_tail_narrow {width : Width} {t : CheckedTail width} {valSlot : Nat}
    {acc : Flat.Width} (hOk : NarrowTailOk t valSlot acc)
    (hResult :
      (∃ n, ComputedOk width (.narrow valSlot) t.badSlot t.fst t.res t.ty n) ∨
        (t.res = .err .unit ∧ t.fst.frame.slots t.badSlot ≠ 0)) :
    ∃ enc,
      Ty.encodeIn width t.homeOf (.result .unit (.scalar t.ty)) t.res = some enc ∧
        Reaches t.ctx t.code t.fst
          { t.fst with
            mem := t.fst.mem.writeBytes ((t.fst.frame.slots t.addr).toNat + t.off) enc } := by
  have hZw := hOk.zeroWords
  have hOkS := hOk.okStores
  have hTagB := hOk.tagBytes
  have hAccB := hOk.accBytes
  have hChecked := hOk.hasChecked
  have hNotWide := hOk.notWide
  have hSpan' : DestSpan t.fst t.addr t.off (t.zeroWords * t.tagW.bytes) := by
    simpa [hZw, hTagB] using hOk.span
  have hSize := result_size width t.ty hNotWide
  have hPay := result_payload width t.ty hNotWide
  rcases hResult with ⟨n, hResOk⟩ | ⟨hRes, badNe⟩
  · have word : t.ty.bytes width = width.bytes ∨ t.ty.bytes width = 1 := by
      rcases width.valid with hw | hw <;> cases width <;> simp at hw <;> subst hw <;>
        cases hTy : t.ty <;>
        simp_all [Scalar.hasChecked, Scalar.bytes, Width.bytes]
    have nSmall : n < 2 ^ width.bits := by
      have nlt := hResOk.lt
      rcases width.valid with hw | hw <;> cases hTy : t.ty <;>
        simp_all [Scalar.size, Scalar.hasChecked, Scalar.bytes, Width.bytes] <;>
        omega
    have hEnc :
      Ty.encodeIn width t.homeOf (.result .unit (.scalar t.ty)) t.res =
        some
          (Memory.natBytes 0 width.bytes ++ Memory.natBytes n (t.ty.bytes width) ++
            Layout.zeros (width.bytes - t.ty.bytes width)) := by
      rw [hResOk.resEq]
      rcases width.valid with hw | hw <;>
        simp [Ty.encodeIn, Ty.encode, TyList.encodeAtIn, Layout.enumBytes, hResOk.lt, hPay,
          show (Layout.enumShape width _).size = 2 * width.bytes from hSize, Memory.natBytes_length,
          Layout.zeros, Width.bytes, hw]
    refine ⟨_, hEnc, ?_⟩
    have hRun :=
      t.ok_reaches hSpan' (by omega) hResOk.badZero fun s hs => by
        rw [hOkS, List.mem_singleton] at hs
        subst hs
        rcases width.valid with hw | hw <;> rcases word with h | h <;>
          simp [hZw, hTagB, hAccB, h, Width.bytes, hw]
    have hVal := hResOk.valEq
    dsimp only [CheckedSlots.holds] at hVal
    have hZeroW : Memory.natBytes 0 width.bytes = Layout.zeros width.bytes := by
      rcases width.valid with hw | hw <;> simp [Width.bytes, hw] <;> decide
    rw [hZw, hTagB, hOkS] at hRun
    simp only [applyTailStores, Flat.Operand.eval, hVal, BitVec.toNat_ofNat, Nat.zero_mod,
      Nat.mod_eq_of_lt nSmall, hTagB, hAccB] at hRun
    rcases width.valid with hw | hw <;> rcases word with h | h <;>
      simp only [h, Width.bytes, hw] at hRun hZeroW ⊢ <;>
      simpa [Bytes.overlay, hZeroW, Layout.zeros, Width.bytes, hw, Memory.natBytes_length,
        List.take_replicate, List.drop_replicate] using hRun
  · refine ⟨Memory.natBytes 1 width.bytes ++ Layout.zeros width.bytes, ?_, ?_⟩
    · rw [hRes]
      rcases width.valid with hw | hw <;>
        simp [Ty.encodeIn, TyList.encodeAtIn, Layout.enumBytes, hPay,
          show (Layout.enumShape width _).size = 2 * width.bytes from hSize, Memory.natBytes,
          Layout.zeros, Width.bytes, hw]
    · have hRun := t.err_reaches hSpan' (by omega) badNe
      simpa [hZw, hTagB, Nat.two_mul] using hRun

/-- Splits `Memory.natBytes n 8` into its low and high 4-byte halves via `natBytes8_eq_lo_hi`. -/
private theorem natBytes_8_split {n : Nat} (hn : n < 2 ^ 64) :
    Memory.natBytes n 8 = Memory.natBytes (n % 2 ^ 32) 4 ++ Memory.natBytes (n / 2 ^ 32) 4 := by
  simpa [lo32_ofNat, hi32_ofNat hn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt (Nat.mod_lt n (by decide : 0 < 2 ^ 32)),
    Nat.mod_eq_of_lt (show n / 2 ^ 32 < 2 ^ 32 by omega)] using
    natBytes8_eq_lo_hi (BitVec.ofNat 64 n)

/-- Wide 64-bit `CheckedTail` on a 32-bit target writes the 16-byte `Result () u64` encoding. -/
private theorem checked_tail_wide {t : CheckedTail .w32} {rlo rhi : Nat}
    (hShape :
      t =
        { t with
          ty := .u64
          tagW := .w4
          zeroWords := 4
          okStores := [⟨.w4, 8, .slot rlo⟩, ⟨.w4, 12, .slot rhi⟩] })
    (hSpan : DestSpan t.fst t.addr t.off 16)
    (hResult :
      (∃ n, ComputedOk .w32 (.wide rlo rhi) t.badSlot t.fst t.res .u64 n) ∨
        (t.res = .err .unit ∧ t.fst.frame.slots t.badSlot ≠ 0)) :
    ∃ enc,
      Ty.encodeIn .w32 t.homeOf (.result .unit (.scalar .u64)) t.res = some enc ∧
        Reaches t.ctx t.code t.fst
          { t.fst with
            mem := t.fst.mem.writeBytes ((t.fst.frame.slots t.addr).toNat + t.off) enc } := by
  have hTy : t.ty = .u64 := by rw [hShape]
  have hTag : t.tagW = .w4 := by rw [hShape]
  have hZw : t.zeroWords = 4 := by rw [hShape]
  have hOkS : t.okStores = [⟨.w4, 8, .slot rlo⟩, ⟨.w4, 12, .slot rhi⟩] := by rw [hShape]
  have hSpan' : DestSpan t.fst t.addr t.off (t.zeroWords * t.tagW.bytes) := by
    simpa [hZw, hTag, Flat.Width.bytes] using hSpan
  rcases hResult with ⟨n, hOk⟩ | ⟨hRes, badNe⟩
  · have nlt : n < 2 ^ 64 := by simpa [Scalar.size] using hOk.lt
    have hEnc :
      Ty.encodeIn .w32 t.homeOf (.result .unit .u64) t.res =
        some (Memory.natBytes 0 4 ++ Layout.zeros 4 ++ Memory.natBytes n 8) := by
      rw [hOk.resEq]
      simp [Ty.encodeIn, Ty.encode, nlt, Scalar.size, TyList.encodeAtIn, Layout.enumBytes,
        Memory.natBytes_length, Layout.zeros, Width.bytes, Width.w32, Scalar.bytes]
      rfl
    refine ⟨_, hEnc, ?_⟩
    have hRun :=
      t.ok_reaches hSpan' (by omega) hOk.badZero fun s hs => by
        rw [hOkS] at hs
        rcases List.mem_cons.1 hs with rfl | hs'
        · simp [hZw, hTag, Flat.Width.bytes]
        · rw [List.mem_singleton] at hs'
          subst hs'
          simp [hZw, hTag, Flat.Width.bytes]
    obtain ⟨hLo, hHi⟩ := hOk.valEq
    have hZero4 : Memory.natBytes 0 4 = Layout.zeros 4 := by decide
    rw [natBytes_8_split nlt]
    rw [hZw, hTag, hOkS] at hRun
    simp only [applyTailStores, Flat.Operand.eval, hLo, hHi, BitVec.toNat_ofNat, Nat.zero_mod,
      Flat.Width.bytes] at hRun
    simpa [Bytes.overlay, hZero4, Layout.zeros, Memory.natBytes_length, List.take_replicate,
      List.drop_replicate, List.take_append, List.drop_append,
      List.drop_of_length_le
          (by simp [Memory.natBytes_length] : 8 ≥ (Memory.natBytes (n % 2 ^ 32) 4).length),
      List.append_assoc, Width.w32, Nat.mod_eq_of_lt (show n / 2 ^ 32 < 2 ^ 32 by omega)] using hRun
  · refine ⟨Memory.natBytes 1 4 ++ Layout.zeros 12, ?_, ?_⟩
    · rw [hRes]
      simp [Ty.encodeIn, TyList.encodeAtIn, Layout.enumBytes, Memory.natBytes, Layout.zeros,
        Width.bytes, Width.w32]
      rfl
    · have hRun := t.err_reaches hSpan' (by omega) badNe
      simpa [hZw, hTag, Flat.Width.bytes] using hRun

/-! ## Wide (`u64`) checked operations on 32-bit targets -/

/-- Context for 64-bit checked arithmetic computation lemmas on 32-bit targets. This is data. -/
private structure ComputeWideCtx where
  /-- Flat execution context -/
  ctx : Flat.Ctx 32
  /-- starting Flat state -/
  fst : Flat.State 32
  /-- low limb of left operand -/
  alo : Flat.Operand
  /-- high limb of left operand -/
  ahi : Flat.Operand
  /-- low limb of right operand -/
  blo : Flat.Operand
  /-- high limb of right operand -/
  bhi : Flat.Operand
  /-- left numeric value -/
  x : Nat
  /-- right numeric value -/
  y : Nat
  /-- base destination slot `r` (`r`, `r + 1`, `r + 2` hold lo, hi, bad) -/
  r : Nat
  /-- expected Core `Result` value -/
  res : Val

/-- Input operands and bounds for a 64-bit checked operation on a 32-bit target. This is
proof-only evidence. -/
private structure ComputeReadyWide (c : ComputeWideCtx) : Prop where
  /-- low operand of `c.x` holds `c.x % 2 ^ 32` -/
  halo : c.alo.eval c.fst.frame = BitVec.ofNat 32 (c.x % 2 ^ 32)
  /-- high operand of `c.x` holds `c.x / 2 ^ 32` -/
  hahi : c.ahi.eval c.fst.frame = BitVec.ofNat 32 (c.x / 2 ^ 32)
  /-- low operand of `c.y` holds `c.y % 2 ^ 32` -/
  hblo : c.blo.eval c.fst.frame = BitVec.ofNat 32 (c.y % 2 ^ 32)
  /-- high operand of `c.y` holds `c.y / 2 ^ 32` -/
  hbhi : c.bhi.eval c.fst.frame = BitVec.ofNat 32 (c.y / 2 ^ 32)
  /-- `c.alo` reads only slots below `c.r` -/
  aloB : ∀ m ∈ operandSlots c.alo, m < c.r
  /-- `c.ahi` reads only slots below `c.r` -/
  ahiB : ∀ m ∈ operandSlots c.ahi, m < c.r
  /-- `c.blo` reads only slots below `c.r` -/
  bloB : ∀ m ∈ operandSlots c.blo, m < c.r
  /-- `c.bhi` reads only slots below `c.r` -/
  bhiB : ∀ m ∈ operandSlots c.bhi, m < c.r
  /-- `c.x` fits in `u64` -/
  lhsLt : c.x < 2 ^ 64
  /-- `c.y` fits in `u64` -/
  rhsLt : c.y < 2 ^ 64

/-- A pure wide checked statement writing only slots `≥ c.r` establishes `Reaches` and `Computed`. -/
private theorem ComputeWideCtx.ofPure {c : ComputeWideCtx} {code : Flat.Stmt}
    (hPure : isPure code = true) (hWrites : ∀ d ∈ pureWrites code, c.r ≤ d)
    (hPost :
      (∃ n,
          ComputedOk .w32 (.wide c.r (c.r + 1)) (c.r + 2)
            { c.fst with frame := runPure c.fst.frame code } c.res .u64 n) ∨
        (c.res = .err .unit ∧ (runPure c.fst.frame code).slots (c.r + 2) ≠ 0)) :
    ∃ fst',
      Reaches c.ctx code c.fst fst' ∧
        Computed .w32 c.r (c.r + 2) (.wide c.r (c.r + 1)) c.fst fst' c.res .u64 :=
  ⟨{ c.fst with frame := runPure c.fst.frame code }, Reaches.of_isPure hPure,
    ⟨FramePreserved.of_isPure hPure fun d hd => by simpa only [Footprint.fresh] using hWrites d hd,
      hPost⟩⟩

/-- Evaluates checked 64-bit addition on a 32-bit target into slots `c.r`, `c.r + 1`, and
`c.r + 2`. -/
private theorem compute_add_wide {c : ComputeWideCtx} (ready : ComputeReadyWide c)
    (h : CheckedOp.apply .w32 .add .u64 c.x c.y = some c.res) :
    ∃ fst',
      Reaches c.ctx
          (seqs
            [.bin c.r .add c.alo c.blo, .bin (c.r + 3) .ult (.slot c.r) c.alo,
              .bin (c.r + 4) .add c.ahi c.bhi, .bin (c.r + 5) .ult (.slot (c.r + 4)) c.ahi,
              .bin (c.r + 1) .add (.slot (c.r + 4)) (.slot (c.r + 3)),
              .bin (c.r + 6) .ult (.slot (c.r + 1)) (.slot (c.r + 4)),
              .bin (c.r + 2) .bor (.slot (c.r + 5)) (.slot (c.r + 6))])
          c.fst fst' ∧
        Computed .w32 c.r (c.r + 2) (.wide c.r (c.r + 1)) c.fst fst' c.res .u64 := by
  have hx := ready.lhsLt
  have hy := ready.rhsLt
  let a := BitVec.ofNat 64 c.x
  let b := BitVec.ofNat 64 c.y
  have hAlo : c.alo.eval c.fst.frame = lo32 a := ready.halo.trans (lo32_ofNat _).symm
  have hAhi : c.ahi.eval c.fst.frame = hi32 a := ready.hahi.trans (hi32_ofNat hx).symm
  have hBlo : c.blo.eval c.fst.frame = lo32 b := ready.hblo.trans (lo32_ofNat _).symm
  have hBhi : c.bhi.eval c.fst.frame = hi32 b := ready.hbhi.trans (hi32_ofNat hy).symm
  have hOv := add_overflow_iff a b
  simp only [a, b, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hOv
  refine
    c.ofPure rfl
      (fun d hd => by
        simp only [pureWrites, seqs, List.mem_append, List.mem_singleton] at hd
        omega)
      ?_
  dsimp only [Width.w32]
  have hCases := checked_add_apply h
  rcases hCases with ⟨lt, hRes⟩ | ⟨ge, hRes⟩
  · have lt64 : c.x + c.y < 2 ^ 64 := by simpa [Scalar.size] using lt
    have hLimbs := limbs_of_pair64 (pair64_add_carry a b) (BitVec.ofNat_add_ofNat c.x c.y).symm lt64
    refine .inl ⟨c.x + c.y, hRes, lt, ?_, ?_, ?_⟩
    · dsimp only [runPure, seqs]
      simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte, Operand.eval_slot,
        operand_eval_set_ge ready.aloB, operand_eval_set_ge ready.ahiB,
        operand_eval_set_ge ready.bhiB, hAlo, hAhi, hBlo, hBhi]
      exact hOv.2 lt64
    · dsimp only [CheckedSlots.holds, runPure, seqs]
      simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte, hAlo, hBlo]
      exact hLimbs.1
    · dsimp only [CheckedSlots.holds, runPure, seqs]
      simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte, Operand.eval_slot,
        operand_eval_set_ge ready.aloB, operand_eval_set_ge ready.ahiB,
        operand_eval_set_ge ready.bhiB, hAlo, hAhi, hBlo, hBhi]
      exact hLimbs.2
  · simp only [Scalar.size] at ge
    refine .inr ⟨hRes, ?_⟩
    dsimp only [runPure, seqs]
    simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte, Operand.eval_slot,
      operand_eval_set_ge ready.aloB, operand_eval_set_ge ready.ahiB,
      operand_eval_set_ge ready.bhiB, hAlo, hAhi, hBlo, hBhi]
    exact mt hOv.1 (by omega)

/-- Evaluates checked 64-bit subtraction on a 32-bit target into slots `c.r`, `c.r + 1`, and
`c.r + 2`. -/
private theorem compute_sub_wide {c : ComputeWideCtx} (ready : ComputeReadyWide c)
    (h : CheckedOp.apply .w32 .sub .u64 c.x c.y = some c.res) :
    ∃ fst',
      Reaches c.ctx
          (seqs
            [.bin (c.r + 3) .ult c.alo c.blo, .bin c.r .sub c.alo c.blo,
              .bin (c.r + 1) .sub c.ahi c.bhi,
              .bin (c.r + 1) .sub (.slot (c.r + 1)) (.slot (c.r + 3)),
              .bin (c.r + 4) .ult c.ahi c.bhi, .bin (c.r + 5) .eq c.ahi c.bhi,
              .bin (c.r + 6) .band (.slot (c.r + 5)) (.slot (c.r + 3)),
              .bin (c.r + 2) .bor (.slot (c.r + 4)) (.slot (c.r + 6))])
          c.fst fst' ∧
        Computed .w32 c.r (c.r + 2) (.wide c.r (c.r + 1)) c.fst fst' c.res .u64 := by
  have hx := ready.lhsLt
  have hy := ready.rhsLt
  let a := BitVec.ofNat 64 c.x
  let b := BitVec.ofNat 64 c.y
  have hAlo : c.alo.eval c.fst.frame = lo32 a := ready.halo.trans (lo32_ofNat _).symm
  have hAhi : c.ahi.eval c.fst.frame = hi32 a := ready.hahi.trans (hi32_ofNat hx).symm
  have hBlo : c.blo.eval c.fst.frame = lo32 b := ready.hblo.trans (lo32_ofNat _).symm
  have hBhi : c.bhi.eval c.fst.frame = hi32 b := ready.hbhi.trans (hi32_ofNat hy).symm
  have hUn := sub_underflow_iff a b
  simp only [a, b, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hUn
  refine
    c.ofPure rfl
      (fun d hd => by
        simp only [pureWrites, seqs, List.mem_append, List.mem_singleton] at hd
        omega)
      ?_
  dsimp only [Width.w32]
  rcases checked_sub_apply h (by simpa [Scalar.size] using hx) with ⟨le, lt, hRes⟩ | ⟨lt, hRes⟩
  · have lt64 : c.x - c.y < 2 ^ 64 := by simpa [Scalar.size] using lt
    have hSubEq : BitVec.ofNat 64 (c.x - c.y) = a - b := by
      apply BitVec.eq_of_toNat_eq
      simp [a, b, BitVec.toNat_sub, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt lt64]
      omega
    have hLimbs := limbs_of_pair64 (pair64_sub_borrow a b) hSubEq lt64
    refine .inl ⟨c.x - c.y, hRes, lt, ?_, ?_, ?_⟩
    · dsimp only [runPure, seqs]
      simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte, Operand.eval_slot,
        operand_eval_set_ge ready.aloB, operand_eval_set_ge ready.ahiB,
        operand_eval_set_ge ready.bloB, operand_eval_set_ge ready.bhiB, hAlo, hAhi, hBlo, hBhi]
      exact hUn.2 le
    · dsimp only [CheckedSlots.holds, runPure, seqs]
      simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte,
        operand_eval_set_ge ready.aloB, operand_eval_set_ge ready.bloB, hAlo, hBlo]
      exact hLimbs.1
    · dsimp only [CheckedSlots.holds, runPure, seqs]
      simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte, Operand.eval_slot,
        operand_eval_set_ge ready.ahiB, operand_eval_set_ge ready.bhiB, hAlo, hAhi, hBlo, hBhi]
      exact hLimbs.2
  · refine .inr ⟨hRes, ?_⟩
    dsimp only [runPure, seqs]
    simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte, Operand.eval_slot,
      operand_eval_set_ge ready.aloB, operand_eval_set_ge ready.ahiB,
      operand_eval_set_ge ready.bloB, operand_eval_set_ge ready.bhiB, hAlo, hAhi, hBlo, hBhi]
    exact mt hUn.1 (by omega)

/-- Partial-product and middle-limb prefix of 64-bit checked multiplication (10 instructions). -/
private def mulWideArith (r : Nat) (alo ahi blo bhi : Flat.Operand) : List Flat.Stmt :=
  [.bin r .mul alo blo, .bin (r + 3) .mulhu alo blo, .bin (r + 4) .mul alo bhi,
    .bin (r + 5) .mulhu alo bhi, .bin (r + 6) .mul ahi blo, .bin (r + 7) .mulhu ahi blo,
    .bin (r + 8) .add (.slot (r + 3)) (.slot (r + 4)),
    .bin (r + 9) .ult (.slot (r + 8)) (.slot (r + 3)),
    .bin (r + 1) .add (.slot (r + 8)) (.slot (r + 6)),
    .bin (r + 10) .ult (.slot (r + 1)) (.slot (r + 8))]

/-- Overflow-flag suffix of 64-bit checked multiplication (9 instructions). -/
private def mulWideFlag (r : Nat) (ahi bhi : Flat.Operand) : List Flat.Stmt :=
  [.bin (r + 11) .ne ahi (.imm 0), .bin (r + 12) .ne bhi (.imm 0),
    .bin (r + 13) .band (.slot (r + 11)) (.slot (r + 12)),
    .bin (r + 14) .ne (.slot (r + 5)) (.imm 0), .bin (r + 15) .ne (.slot (r + 7)) (.imm 0),
    .bin (r + 2) .bor (.slot (r + 13)) (.slot (r + 14)),
    .bin (r + 2) .bor (.slot (r + 2)) (.slot (r + 15)),
    .bin (r + 2) .bor (.slot (r + 2)) (.slot (r + 9)),
    .bin (r + 2) .bor (.slot (r + 2)) (.slot (r + 10))]

/-- Runs two concatenated `seqs` lists in sequence under `runPure`. -/
private theorem runPure_seqs_append {w : Nat} (fr : Flat.Frame w) :
    ∀ (xs ys : List Flat.Stmt),
      xs ≠ [] → ys ≠ [] → runPure fr (seqs (xs ++ ys)) = runPure (runPure fr (seqs xs)) (seqs ys)
  | [], _, h, _ => absurd rfl h
  | [_], _ :: _, _, _ => rfl
  | x :: x' :: xs, y :: ys, _, _ => by
    show runPure (runPure fr x) (seqs ((x' :: xs) ++ y :: ys)) = _
    exact runPure_seqs_append (runPure fr x) (x' :: xs) (y :: ys) (by simp) (by simp)

/-- Intermediate slot values after running `mulWideArith` on `c.fst.frame`. -/
private theorem mulWideArith_mid {c : ComputeWideCtx} (ready : ComputeReadyWide c) :
    let a := BitVec.ofNat 64 c.x
    let b := BitVec.ofNat 64 c.y
    let fr₁ := runPure c.fst.frame (seqs (mulWideArith c.r c.alo c.ahi c.blo c.bhi))
    c.ahi.eval fr₁ = hi32 a ∧
      c.bhi.eval fr₁ = hi32 b ∧
      fr₁.slots c.r = lo32 a * lo32 b ∧
      fr₁.slots (c.r + 1) =
        Flat.BinOp.mulhu.eval (lo32 a) (lo32 b) + lo32 a * hi32 b + hi32 a * lo32 b ∧
      fr₁.slots (c.r + 5) = Flat.BinOp.mulhu.eval (lo32 a) (hi32 b) ∧
      fr₁.slots (c.r + 7) = Flat.BinOp.mulhu.eval (hi32 a) (lo32 b) ∧
      fr₁.slots (c.r + 9) = carry32 (Flat.BinOp.mulhu.eval (lo32 a) (lo32 b)) (lo32 a * hi32 b) ∧
      fr₁.slots (c.r + 10) =
        carry32 (Flat.BinOp.mulhu.eval (lo32 a) (lo32 b) + lo32 a * hi32 b) (hi32 a * lo32 b) := by
  let a := BitVec.ofNat 64 c.x
  let b := BitVec.ofNat 64 c.y
  have hAlo : c.alo.eval c.fst.frame = lo32 a := ready.halo.trans (lo32_ofNat _).symm
  have hAhi : c.ahi.eval c.fst.frame = hi32 a := ready.hahi.trans (hi32_ofNat ready.lhsLt).symm
  have hBlo : c.blo.eval c.fst.frame = lo32 b := ready.hblo.trans (lo32_ofNat _).symm
  have hBhi : c.bhi.eval c.fst.frame = hi32 b := ready.hbhi.trans (hi32_ofNat ready.rhsLt).symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    dsimp only [mulWideArith, runPure, seqs]
    simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte, Operand.eval_slot,
      operand_eval_set_ge ready.aloB, operand_eval_set_ge ready.ahiB,
      operand_eval_set_ge ready.bloB, operand_eval_set_ge ready.bhiB, hAlo, hAhi, hBlo, hBhi]
    try rfl

/-- Evaluates checked 64-bit multiplication on a 32-bit target into slots `c.r`, `c.r + 1`, and
`c.r + 2`. -/
private theorem compute_mul_wide {c : ComputeWideCtx} (ready : ComputeReadyWide c)
    (h : CheckedOp.apply .w32 .mul .u64 c.x c.y = some c.res) :
    ∃ fst',
      Reaches c.ctx (seqs (mulWideArith c.r c.alo c.ahi c.blo c.bhi ++ mulWideFlag c.r c.ahi c.bhi))
          c.fst fst' ∧
        Computed .w32 c.r (c.r + 2) (.wide c.r (c.r + 1)) c.fst fst' c.res .u64 := by
  let a := BitVec.ofNat 64 c.x
  let b := BitVec.ofNat 64 c.y
  have hOv := mul_overflow_iff a b
  simp only [a, b, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ready.lhsLt,
    Nat.mod_eq_of_lt ready.rhsLt] at hOv
  refine
    c.ofPure rfl
      (fun d hd => by
        simp only [mulWideArith, mulWideFlag, List.cons_append, List.nil_append, seqs, pureWrites,
          List.mem_cons, List.not_mem_nil, or_false] at hd
        omega)
      ?_
  dsimp only [Width.w32]
  rw [runPure_seqs_append c.fst.frame (mulWideArith c.r c.alo c.ahi c.blo c.bhi)
      (mulWideFlag c.r c.ahi c.bhi) (by simp [mulWideArith]) (by simp [mulWideFlag])]
  have hMid := mulWideArith_mid ready
  generalize runPure c.fst.frame (seqs (mulWideArith c.r c.alo c.ahi c.blo c.bhi)) = fr₁ at hMid ⊢
  obtain ⟨hAhi₁, hBhi₁, hMidR⟩ := hMid
  obtain ⟨hR0, hR1, hMidR2⟩ := hMidR
  obtain ⟨hR5, hR7, hMidC⟩ := hMidR2
  obtain ⟨hR9, hR10⟩ := hMidC
  rcases checked_mul_apply h with ⟨lt, hRes⟩ | ⟨ge, hRes⟩
  · have lt64 : c.x * c.y < 2 ^ 64 := by simpa [Scalar.size] using lt
    have hLimbs := limbs_of_pair64 (pair64_mul a b) (BitVec.ofNat_mul_ofNat c.x c.y).symm lt64
    refine .inl ⟨c.x * c.y, hRes, lt, ?_, ?_, ?_⟩
    · dsimp only [mulWideFlag, runPure, seqs]
      simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte, Operand.eval_slot,
        Operand.eval_imm, operand_eval_set_ge ready.bhiB, hAhi₁, hBhi₁, hR5, hR7, hR9, hR10]
      exact hOv.2 lt64
    · dsimp only [CheckedSlots.holds, mulWideFlag, runPure, seqs]
      simp (disch := omega) only [Frame.set_slots, ite_eq_right, hR0]
      exact hLimbs.1
    · dsimp only [CheckedSlots.holds, mulWideFlag, runPure, seqs]
      simp (disch := omega) only [Frame.set_slots, ite_eq_right, hR1]
      exact hLimbs.2
  · simp only [Scalar.size] at ge
    refine .inr ⟨hRes, ?_⟩
    dsimp only [mulWideFlag, runPure, seqs]
    simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte, Operand.eval_slot,
      Operand.eval_imm, operand_eval_set_ge ready.bhiB, hAhi₁, hBhi₁, hR5, hR7, hR9, hR10]
    exact mt hOv.1 (by omega)

/-! ## Shared lowering helpers and `checked_sim` -/

/-- A successful 4-byte `accessOf` returns `.w4` without modifying the allocator. -/
private theorem accessOf_four_ok {alloc after : Alloc} {w : Flat.Width}
    (h : accessOf 4 alloc = .ok (w, after)) : w = .w4 ∧ after = alloc := by
  obtain ⟨bytes, hA⟩ := accessOf_ok h
  exact ⟨by cases hW : w <;> simp [Flat.Width.bytes, hW] at bytes <;> rfl, hA⟩

/-- A successful word-byte `accessOf` returns a width of `width.bytes` without modifying the
allocator. -/
private theorem accessOf_word_ok {width : Width} {alloc after : Alloc} {w : Flat.Width}
    (h : accessOf width.bytes alloc = .ok (w, after)) : w.bytes = width.bytes ∧ after = alloc := by
  obtain ⟨bytes, hA⟩ := accessOf_ok h
  exact
    ⟨by
      rcases width.valid with hw | hw <;> cases hT : w <;>
        simp [Width.bytes, hw, Flat.Width.bytes, hT] at bytes ⊢,
      hA⟩

/-- Two-word `pieces` decomposition equals two word-sized stores. -/
private theorem pieces_two_words {width : Width} {tagW : Flat.Width}
    (tagBytes : tagW.bytes = width.bytes) :
    pieces width.bytes (2 * width.bytes) = [(0, tagW), (width.bytes, tagW)] := by
  rcases width.valid with hw | hw <;> cases tagW <;>
    simp [Width.bytes, hw, Flat.Width.bytes] at tagBytes ⊢ <;>
    decide

/-- Purely slot-bumping allocator growth helper. -/
private theorem checked_slot_grow {m₂ : Alloc} {d : Nat} :
    Alloc.Grows m₂ { m₂ with nextSlot := m₂.nextSlot + d } :=
  ⟨Nat.le_add_right _ _, Nat.le_refl _, Nat.le_refl _, id, Nat.le_refl _, Nat.le_refl _⟩

/-- Shared data for simulating `.checked op ty lhs rhs`. This is data. -/
private structure CheckedSimCtx (width : Width) where
  /-- shared expression simulation context -/
  base : ExpSimCtx width
  /-- checked arithmetic operator -/
  op : CheckedOp
  /-- operand scalar type -/
  ty : Scalar
  /-- left operand atom -/
  lhs : Atom
  /-- right operand atom -/
  rhs : Atom
  /-- left numeric value -/
  lhsVal : Nat
  /-- right numeric value -/
  rhsVal : Nat
  /-- expected Core `Result` value -/
  res : Val

/-- Shared proof obligations for simulating `.checked op ty lhs rhs`. This is proof-only
evidence. -/
private structure CheckedSimOk {width : Width} (c : CheckedSimCtx width) : Prop where
  /-- pre-state invariant for the checked expression -/
  before :
    Before c.base.run c.base.low c.base.chk (.checked c.op c.ty c.lhs c.rhs) c.base.state
      c.base.flatState
  /-- checked type is `Result () c.ty` -/
  chkTy : c.base.chk.ty = some (.result .unit (.scalar c.ty))
  /-- left atom evaluates to `c.lhsVal` -/
  lhsEval : c.lhs.evalScalar width c.base.state.cells c.ty = some c.lhsVal
  /-- right atom evaluates to `c.rhsVal` -/
  rhsEval : c.rhs.evalScalar width c.base.state.cells c.ty = some c.rhsVal
  /-- Core checked operator yields `c.res` -/
  applied : c.op.apply width c.ty c.lhsVal c.rhsVal = some c.res

/-- Statement computing a wide 64-bit checked arithmetic operation into `(r, r + 1, r + 2)`. -/
private def wideCompStmt (op : CheckedOp) (r : Nat) (alo ahi blo bhi : Flat.Operand) : Flat.Stmt :=
  match op with
  | .add =>
    seqs
      [.bin r .add alo blo, .bin (r + 3) .ult (.slot r) alo, .bin (r + 4) .add ahi bhi,
        .bin (r + 5) .ult (.slot (r + 4)) ahi, .bin (r + 1) .add (.slot (r + 4)) (.slot (r + 3)),
        .bin (r + 6) .ult (.slot (r + 1)) (.slot (r + 4)),
        .bin (r + 2) .bor (.slot (r + 5)) (.slot (r + 6))]
  | .sub =>
    seqs
      [.bin (r + 3) .ult alo blo, .bin r .sub alo blo, .bin (r + 1) .sub ahi bhi,
        .bin (r + 1) .sub (.slot (r + 1)) (.slot (r + 3)), .bin (r + 4) .ult ahi bhi,
        .bin (r + 5) .eq ahi bhi, .bin (r + 6) .band (.slot (r + 5)) (.slot (r + 3)),
        .bin (r + 2) .bor (.slot (r + 4)) (.slot (r + 6))]
  | .mul => seqs (mulWideArith r alo ahi blo bhi ++ mulWideFlag r ahi bhi)

/-- Dispatches a wide checked arithmetic operator into `Reaches` and `Computed`. -/
private theorem compute_checked_wide {c : ComputeWideCtx} {op : CheckedOp}
    (ready : ComputeReadyWide c) (h : CheckedOp.apply .w32 op .u64 c.x c.y = some c.res) :
    ∃ fst',
      Reaches c.ctx (wideCompStmt op c.r c.alo c.ahi c.blo c.bhi) c.fst fst' ∧
        Computed .w32 c.r (c.r + 2) (.wide c.r (c.r + 1)) c.fst fst' c.res .u64 := by
  cases op with
  | add => exact compute_add_wide ready h
  | sub => exact compute_sub_wide ready h
  | mul => exact compute_mul_wide ready h

/-- Canonical `Flat.Width` determined by a scalar or word byte count. -/
private def flatWidthOfBytes : Nat → Flat.Width
  | 1 => .w1
  | 2 => .w2
  | 4 => .w4
  | _ => .w8

/-- Any `Flat.Width` whose byte size is `n` equals `flatWidthOfBytes n`. -/
private theorem flatWidth_eq_of_bytes {w : Flat.Width} {n : Nat} (h : w.bytes = n) :
    w = flatWidthOfBytes n := by cases w <;> simp [Flat.Width.bytes] at h <;> subst h <;> rfl

/-- Advances the pre-state invariant past the expression's entry tick. -/
private theorem CheckedSimOk.start {width : Width} {c : CheckedSimCtx width} (h : CheckedSimOk c) :
    TermStart c.base.run c.base.low.scope c.base.low.before c.base.low.after c.base.state.tick
      { c.base.flatState with cost := c.base.flatState.cost + 1 } (.result .unit (.scalar c.ty))
      c.base.low.dest :=
  Before.start (c :=
    ⟨c.base.run, c.base.low, c.base.chk, .checked c.op c.ty c.lhs c.rhs, c.base.state,
      c.base.flatState⟩)
    h.before h.chkTy

/-- Unpacks the wide `lowerChecked` memory continuation into the emitted code and allocator
growth. -/
private theorem lowerChecked_wide_mem_ok {c : CheckedSimCtx .w32} {p : WideAtomPair}
    (h : CheckedSimOk c) (hTy : c.ty = .u64)
    (hLhs :
      atomWide c.base.low.scope c.lhs c.base.low.before =
        .ok ((p.lhsCode, p.alo, p.ahi), p.afterLhs))
    (hRhs :
      atomWide c.base.low.scope c.rhs p.afterLhs = .ok ((p.rhsCode, p.blo, p.bhi), p.afterRhs)) :
    match c.base.low.dest with
    | .mem addr off =>
      c.base.low.code =
          .seq (.tick 1)
            (.seq p.lhsCode
              (.seq p.rhsCode
                (.seq (wideCompStmt c.op p.afterRhs.nextSlot p.alo p.ahi p.blo p.bhi)
                  (tailCode 4 .w4 (p.afterRhs.nextSlot + 2) addr off
                    [⟨.w4, 8, .slot p.afterRhs.nextSlot⟩,
                      ⟨.w4, 12, .slot (p.afterRhs.nextSlot + 1)⟩])))) ∧
        p.afterRhs.Grows c.base.low.after
    | _ => True := by
  cases hDest : c.base.low.dest with
  | none
  | slot _
  | pair _
  | wide _ _ => trivial
  | mem addr off =>
    have lowered := h.before.lowered
    simp only [lowerExp_checked, lowerChecked, h.before.inv.scopeWidth, hTy,
      show Width.w32.bytes < Scalar.bytes .w32 .u64 by decide, ↓reduceIte, hDest] at lowered
    obtain ⟨r1, step1⟩ := BindStep.of_bind lowered
    have h1 := Except.ok.inj (step1.first.symm.trans hLhs)
    have hM1 : r1.mid = p.afterLhs := congrArg Prod.snd h1
    have hV1 : r1.val = (p.lhsCode, p.alo, p.ahi) := congrArg Prod.fst h1
    obtain ⟨r2, step2⟩ := BindStep.of_bind step1.next
    rw [hM1] at step2
    have h2 := Except.ok.inj (step2.first.symm.trans hRhs)
    have hM2 : r2.mid = p.afterRhs := congrArg Prod.snd h2
    have hV2 : r2.val = (p.rhsCode, p.blo, p.bhi) := congrArg Prod.fst h2
    have hRest := step2.next
    rw [hV1, hV2, hM2] at hRest
    simp only [memDest, freshSlot_bind_eq, pure_bind_eq, result_size_wide, result_payload_wide,
      zeroBytes, show Width.w32.bytes = 4 by decide, show 16 ≤ unrollLimit by decide, ↓reduceIte,
      show pieces 4 16 = [(0, .w4), (4, .w4), (8, .w4), (12, .w4)] by decide, copy] at hRest
    cases hOp : c.op <;> simp only [hOp, freshSlot_bind_eq, pure_bind_eq] at hRest
    all_goals
      obtain ⟨rTag, sTag⟩ := BindStep.of_bind hRest
      obtain ⟨hTagEq, hTagA⟩ := accessOf_four_ok sTag.first
      obtain ⟨rCp, sCp⟩ := BindStep.of_bind sTag.next
      obtain ⟨rAcc, sAcc⟩ := BindStep.of_bind sCp.first
      obtain ⟨hAccEq, hAccA⟩ := accessOf_four_ok sAcc.first
      obtain ⟨hCpCode, hCpAfter⟩ := M.pure_ok.1 sAcc.next
      obtain ⟨hFullCode, hFullAfter⟩ := M.pure_ok.1 sCp.next
      exact
        ⟨by
          simpa [← hCpCode, hTagEq, hAccEq, hOp, wideCompStmt, mulWideArith, mulWideFlag, tailCode,
            TailStore.stmt, List.range_succ, Flat.Width.bytes, seqs, Nat.add_assoc] using
            hFullCode.symm,
          by
          simpa [← hFullAfter, ← hCpAfter, hAccA, hTagA, Nat.add_assoc] using
            checked_slot_grow (m₂ := p.afterRhs)⟩

/-- Unpacks the wide `lowerChecked` memory branch and finishes via `EvalCommit.Ready.toMem`. -/
private theorem checked_sim_wide_mem {c : CheckedSimCtx .w32} {addr off : Nat} (h : CheckedSimOk c)
    (hTy : c.ty = .u64) (hDest : c.base.low.dest = .mem addr off) :
    ∃ fuel,
      Finish c.base.run c.base.low.scope c.base.low.before c.base.chk.ty c.base.low.dest
        c.base.flatState ⟨.normal c.res, c.base.state.tick⟩
        (Flat.exec c.base.run.flat fuel c.base.low.code c.base.flatState) := by
  have lowered := h.before.lowered
  simp only [lowerExp_checked, lowerChecked, h.before.inv.scopeWidth, hTy,
    show Width.w32.bytes < Scalar.bytes .w32 .u64 by decide, ↓reduceIte, hDest] at lowered
  obtain ⟨r1, step1⟩ := BindStep.of_bind lowered
  obtain ⟨r2, step2⟩ := BindStep.of_bind step1.next
  let p : WideAtomPair :=
    ⟨c.lhs, c.rhs, .u64, c.lhsVal, c.rhsVal, r1.val.1, r1.val.2.1, r1.val.2.2, r1.mid, r2.val.1,
      r2.val.2.1, r2.val.2.2, r2.mid⟩
  obtain ⟨fst₂, ops⟩ :=
    evalWidePair (c :=
      ⟨c.base.run, c.base.low.scope, c.base.low.before, c.base.state.tick,
        { c.base.flatState with cost := c.base.flatState.cost + 1 }⟩)
      (p := p) h.start.inv
      ⟨step1.first, step2.first, by simpa [p, hTy, State.tick] using h.lhsEval, by
        simpa [p, hTy, State.tick] using h.rhsEval, .inl rfl⟩
  have hMem := lowerChecked_wide_mem_ok (p := p) h hTy step1.first step2.first
  rw [hDest] at hMem
  obtain ⟨hCodeEq, hGrowsAfter⟩ := hMem
  obtain ⟨fst₃, compReach, computed⟩ :=
    compute_checked_wide (c :=
      ⟨c.base.run.flat, fst₂, p.alo, p.ahi, p.blo, p.bhi, c.lhsVal, c.rhsVal, p.afterRhs.nextSlot,
        c.res⟩)
      ⟨ops.lhsLo, ops.lhsHi, ops.rhsLo, ops.rhsHi, ops.aloBelow, ops.ahiBelow, ops.bloBelow,
        ops.bhiBelow, ops.lhsLt64, ops.rhsLt64⟩
      (by simpa [hTy] using h.applied)
  let compStmt := wideCompStmt c.op p.afterRhs.nextSlot p.alo p.ahi p.blo p.bhi
  let tail : CheckedTail .w32 :=
    ⟨c.base.run.flat, fst₃, homeIn c.base.run c.base.low.scope, .u64, c.res,
      p.afterRhs.nextSlot + 2, addr, off, .w4, 4,
      [⟨.w4, 8, .slot p.afterRhs.nextSlot⟩, ⟨.w4, 12, .slot (p.afterRhs.nextSlot + 1)⟩]⟩
  rw [hCodeEq]
  exact
    EvalCommit.Ready.toMem (c :=
      ⟨c.base, .checked c.op c.ty c.lhs c.rhs, fst₂, p.afterRhs, .result .unit .u64, c.res,
        .seq compStmt tail.code, .seq p.lhsCode (.seq p.rhsCode (.seq compStmt tail.code))⟩)
      (m := ⟨fst₃, addr, off, compStmt, tail.code⟩)
      ⟨h.before, by simpa [hTy] using h.chkTy, ops.fresh, ops.growsLhs.trans ops.growsRhs,
        hGrowsAfter, fun _ hr => ops.reach _ _ hr⟩
      ⟨hDest, rfl, by simp [result_size_wide], by simpa [compStmt, Width.w32] using compReach,
        computed.frame, fun hSpan =>
        checked_tail_wide (t := tail) rfl (by simpa [result_size_wide] using hSpan)
          computed.outcome⟩

/-- Handles the 64-bit on 32-bit target branch of `checked_sim`. -/
private theorem checked_sim_wide {c : CheckedSimCtx .w32} (h : CheckedSimOk c) (hTy : c.ty = .u64) :
    ∃ fuel,
      Finish c.base.run c.base.low.scope c.base.low.before c.base.chk.ty c.base.low.dest
        c.base.flatState ⟨.normal c.res, c.base.state.tick⟩
        (Flat.exec c.base.run.flat fuel c.base.low.code c.base.flatState) := by
  cases hd : c.base.low.dest with
  | mem addr off =>
    rw [← hd]
    exact checked_sim_wide_mem h hTy hd
  | none =>
    have lowered := h.before.lowered
    simp only [lowerExp_checked, lowerChecked, h.before.inv.scopeWidth, hTy,
      show Width.w32.bytes < Scalar.bytes .w32 .u64 by decide, ↓reduceIte, hd] at lowered
    obtain ⟨r1, step1⟩ := BindStep.of_bind lowered
    obtain ⟨r2, step2⟩ := BindStep.of_bind step1.next
    let p : WideAtomPair :=
      ⟨c.lhs, c.rhs, .u64, c.lhsVal, c.rhsVal, r1.val.1, r1.val.2.1, r1.val.2.2, r1.mid, r2.val.1,
        r2.val.2.1, r2.val.2.2, r2.mid⟩
    have hStart :=
      Before.start (c :=
        ⟨c.base.run, c.base.low, c.base.chk, .checked c.op c.ty c.lhs c.rhs, c.base.state,
          c.base.flatState⟩)
        h.before h.chkTy
    obtain ⟨fst₂, ops⟩ :=
      evalWidePair (c :=
        ⟨c.base.run, c.base.low.scope, c.base.low.before, c.base.state.tick,
          { c.base.flatState with cost := c.base.flatState.cost + 1 }⟩)
        (p := p) hStart.inv
        ⟨step1.first, step2.first, by simpa [p, hTy, State.tick] using h.lhsEval, by
          simpa [p, hTy, State.tick] using h.rhsEval, .inl rfl⟩
    obtain ⟨hCode, hAfter⟩ := M.pure_ok.1 step2.next
    rw [← hd, ← hCode]
    exact
      EvalCommit.Ready.toNone (c :=
        ⟨c.base, .checked c.op c.ty c.lhs c.rhs, fst₂, p.afterRhs, .result .unit .u64, c.res, .skip,
          .seq p.lhsCode p.rhsCode⟩)
        ⟨h.before, by simpa [hTy] using h.chkTy, ops.fresh, ops.growsLhs.trans ops.growsRhs, by
          rw [← hAfter]
          exact .refl _, fun _ hr => by
          rw [hr.skip_inv]
          exact ops.reachPair⟩
        hd (by simp) ops.reachPair
  | slot _
  | pair _
  | wide _ _ =>
    have lowered := h.before.lowered
    simp only [lowerExp_checked, lowerChecked, h.before.inv.scopeWidth, hTy,
      show Width.w32.bytes < Scalar.bytes .w32 .u64 by decide, ↓reduceIte, hd] at lowered
    obtain ⟨_, step1⟩ := BindStep.of_bind lowered
    obtain ⟨_, step2⟩ := BindStep.of_bind step1.next
    have hRest := step2.next
    simp [memDest, M.bind_ok] at hRest

/-- Any slot referenced by an operand lowered via `atomOperand` lies below its post-allocator. -/
private theorem opSlot_below {width : Width} {q : AtomWordQuery width}
    (inv : Inv q.invCtx.run q.invCtx.scope q.invCtx.alloc q.invCtx.state q.invCtx.flatState)
    (hLow : atomOperand q.invCtx.scope q.atom q.invCtx.alloc = .ok ((q.code, q.operand), q.after)) :
    ∀ m ∈ operandSlots q.operand, m < q.after.nextSlot := fun m hm => by
  cases hOp : q.operand with
  | imm _ => simp [hOp, operandSlots] at hm
  | slot j =>
    simp only [hOp, operandSlots, List.mem_singleton] at hm
    subst hm
    exact atomOperand_below inv ⟨q.atom, q.code, m, q.after⟩ (by simpa [hOp] using hLow)

/-- Unpacks `copy width (.scalar ty) (.word (.slot valSlot)) (.mem addr off)` into allocator
preservation, store width, and statement. -/
private theorem copy_scalar_word_mem_ok {width : Width} {ty : Scalar} {valSlot addr off : Nat}
    {alloc after : Alloc} {code : Flat.Stmt}
    (h :
      copy width (.scalar ty) (.word (.slot valSlot)) (.mem addr off) alloc = .ok (code, after)) :
    after = alloc ∧
      ∃ acc : Flat.Width,
        acc.bytes = ty.bytes width ∧ code = .store acc (.slot addr) off (.slot valSlot) := by
  simp only [copy] at h
  obtain ⟨rK, sK⟩ := BindStep.of_bind h
  obtain ⟨hK, hKA⟩ := wordBytes_ok sK.first
  obtain ⟨rAcc, sAcc⟩ := BindStep.of_bind sK.next
  obtain ⟨accBytes, hAccA⟩ := accessOf_ok sAcc.first
  obtain ⟨hCode, hAfter⟩ := M.pure_ok.1 sAcc.next
  exact
    ⟨by rw [← hAfter, hAccA, hKA], rAcc.val, by simpa [hK, Ty.size, Ty.shape] using accBytes,
      hCode.symm⟩

/-- Builds `ComputeReady` for the narrow memory-destination branch of `checked_sim`. -/
private theorem narrow_computeReady {width : Width} {c : CheckedSimCtx width} {q : OperandsQuery}
    {fst₂ : Flat.State width.bits} (h : CheckedSimOk c)
    (hOps :
      OperandsQueryOk
          ⟨c.base.run, c.base.low.scope, c.base.low.before, c.base.state.tick,
            { c.base.flatState with cost := c.base.flatState.cost + 1 }⟩
          q ∧
        Operands c.base.low.before { c.base.flatState with cost := c.base.flatState.cost + 1 } fst₂
          q.op₁ q.op₂ c.ty c.lhsVal c.rhsVal ∧
        ¬(width.bytes < c.ty.bytes width)) :
    ComputeReady
      ⟨c.base.run.flat, fst₂, q.op₁, q.op₂, c.lhsVal, c.rhsVal, q.after.nextSlot, c.ty, c.res⟩ := by
  have hStart :=
    Before.start (c :=
      ⟨c.base.run, c.base.low, c.base.chk, .checked c.op c.ty c.lhs c.rhs, c.base.state,
        c.base.flatState⟩)
      h.before h.chkTy
  have inv := hStart.inv
  have g₁ :=
    grows_atomOperand c.base.low.scope q.lhs c.base.low.before (q.code₁, q.op₁) q.mid
      hOps.1.lowered₁
  have g₂ := grows_atomOperand c.base.low.scope q.rhs q.mid (q.code₂, q.op₂) q.after hOps.1.lowered₂
  have hc := CheckedOp.hasChecked_of_apply h.applied
  have notI32 : c.ty ≠ .i32 := fun hEq => by simp [hEq, Scalar.hasChecked] at hc
  have hNotWide := hOps.2.2
  have hSize : c.ty.size width = 2 ^ width.bits ∨ c.ty.size width ≤ 256 := by
    rcases width.valid with hw | hw <;> cases width <;> simp at hw <;> subst hw <;>
      cases hTy : c.ty <;>
      simp_all [Scalar.hasChecked, Scalar.size, Scalar.bytes, Width.bytes]
  exact
    ⟨by simpa [Scalar.word_of_ne width notI32] using hOps.2.1.first, by
      simpa [Scalar.word_of_ne width notI32] using hOps.2.1.second, fun m hm =>
      Nat.lt_of_lt_of_le
        (opSlot_below (q :=
          ⟨⟨c.base.run, c.base.low.scope, c.base.low.before, c.base.state.tick,
              { c.base.flatState with cost := c.base.flatState.cost + 1 }⟩,
            q.mid, q.lhs, q.code₁, q.op₁, q.scalar, q.val₁⟩)
          inv hOps.1.lowered₁ m hm)
        g₂.slots,
      opSlot_below (q :=
        ⟨⟨c.base.run, c.base.low.scope, q.mid, c.base.state.tick,
            { c.base.flatState with cost := c.base.flatState.cost + 1 }⟩,
          q.after, q.rhs, q.code₂, q.op₂, q.scalar, q.val₂⟩)
        (inv.realloc (inv.allocated.grow g₁)) hOps.1.lowered₂,
      Inv.atom_lt (c :=
        ⟨c.base.run, c.base.low.scope, c.base.low.before, c.base.state.tick,
          { c.base.flatState with cost := c.base.flatState.cost + 1 }⟩)
        (q := ⟨c.lhs, c.ty, c.lhsVal⟩) inv (Atom.evalScalar_eval h.lhsEval),
      Inv.atom_lt (c :=
        ⟨c.base.run, c.base.low.scope, c.base.low.before, c.base.state.tick,
          { c.base.flatState with cost := c.base.flatState.cost + 1 }⟩)
        (q := ⟨c.rhs, c.ty, c.rhsVal⟩) inv (Atom.evalScalar_eval h.rhsEval),
      hSize⟩

/-- Statement computing a narrow checked arithmetic operation into `(r, r + 1)`. -/
private def narrowCompStmt (width : Width) (op : CheckedOp) (ty : Scalar) (r : Nat)
    (a b : Flat.Operand) : Flat.Stmt :=
  match op with
  | .add =>
    seqs
      [.bin r .add a b,
        if ty.size width - 1 + 1 = 2 ^ width.bits then .bin (r + 1) .ult (.slot r) a
        else .bin (r + 1) .ult (.imm (ty.size width - 1)) (.slot r)]
  | .sub => seqs [.bin r .sub a b, .bin (r + 1) .ult a b]
  | .mul =>
    if ty.size width - 1 + 1 = 2 ^ width.bits then
      seqs
        [.bin r .mul a b, .bin (r + 2) .udiv (.slot r) a, .bin (r + 1) .ne (.slot (r + 2)) b,
          .bin (r + 3) .ne a (.imm 0), .bin (r + 1) .band (.slot (r + 1)) (.slot (r + 3))]
    else seqs [.bin r .mul a b, .bin (r + 1) .ult (.imm (ty.size width - 1)) (.slot r)]

/-- Dispatches a narrow checked arithmetic operator into `Reaches` and `Computed`. -/
private theorem compute_checked_narrow {width : Width} {c : ComputeCtx width} {op : CheckedOp}
    (ready : ComputeReady c) (h : CheckedOp.apply width op c.ty c.x c.y = some c.res) :
    ∃ fst',
      Reaches c.ctx (narrowCompStmt width op c.ty c.r c.a c.b) c.fst fst' ∧
        Computed width c.r (c.r + 1) (.narrow c.r) c.fst fst' c.res c.ty := by
  cases op with
  | add => exact compute_add ready h
  | sub => exact compute_sub ready h
  | mul => exact compute_mul ready h

/-- Byte width of `flatWidthOfBytes width.bytes` matches `width.bytes`. -/
private theorem flatWidthOfBytes_word_bytes (width : Width) :
    (flatWidthOfBytes width.bytes).bytes = width.bytes := by
  rcases width.valid with hw | hw <;> simp [Width.bytes, hw, flatWidthOfBytes, Flat.Width.bytes]

/-- Byte width of `flatWidthOfBytes (ty.bytes width)` matches `ty.bytes width` for narrow
checked scalars. -/
private theorem flatWidthOfBytes_scalar_bytes (width : Width) (ty : Scalar)
    (hNotWide : ¬(width.bytes < ty.bytes width)) :
    (flatWidthOfBytes (ty.bytes width)).bytes = ty.bytes width := by
  rcases width.valid with hw | hw <;> cases width <;> simp at hw <;> subst hw <;> cases ty <;>
    simp_all [Scalar.bytes, Width.bytes, flatWidthOfBytes, Flat.Width.bytes]

/-- Unpacks the narrow `lowerChecked` memory continuation into the emitted code and allocator
growth. -/
private theorem lowerChecked_narrow_mem_ok {width : Width} {c : CheckedSimCtx width}
    {q : OperandsQuery} (h : CheckedSimOk c) (hNotWide : ¬(width.bytes < c.ty.bytes width))
    (hOps :
      OperandsQueryOk
        ⟨c.base.run, c.base.low.scope, c.base.low.before, c.base.state.tick,
          { c.base.flatState with cost := c.base.flatState.cost + 1 }⟩
        { q with
          lhs := c.lhs, rhs := c.rhs }) :
    match c.base.low.dest with
    | .mem addr off =>
      c.base.low.code =
          .seq (.tick 1)
            (.seq q.code₁
              (.seq q.code₂
                (.seq (narrowCompStmt width c.op c.ty q.after.nextSlot q.op₁ q.op₂)
                  (tailCode 2 (flatWidthOfBytes width.bytes) (q.after.nextSlot + 1) addr off
                    [⟨flatWidthOfBytes (c.ty.bytes width), width.bytes,
                        .slot q.after.nextSlot⟩])))) ∧
        q.after.Grows c.base.low.after
    | _ => True := by
  cases hDest : c.base.low.dest with
  | none
  | slot _
  | pair _
  | wide _ _ => trivial
  | mem addr off =>
    have lowered := h.before.lowered
    simp only [lowerExp_checked, lowerChecked, h.before.inv.scopeWidth, hNotWide, ↓reduceIte,
      hDest] at lowered
    obtain ⟨r1, step1⟩ := BindStep.of_bind lowered
    have h1 := Except.ok.inj (step1.first.symm.trans hOps.lowered₁)
    have hM1 : r1.mid = q.mid := congrArg Prod.snd h1
    have hV1 : r1.val = (q.code₁, q.op₁) := congrArg Prod.fst h1
    obtain ⟨r2, step2⟩ := BindStep.of_bind step1.next
    rw [hM1] at step2
    have h2 := Except.ok.inj (step2.first.symm.trans hOps.lowered₂)
    have hM2 : r2.mid = q.after := congrArg Prod.snd h2
    have hV2 : r2.val = (q.code₂, q.op₂) := congrArg Prod.fst h2
    have hRest := step2.next
    rw [hV1, hV2, hM2] at hRest
    simp only [memDest, freshSlot_bind_eq, pure_bind_eq, result_size width c.ty hNotWide,
      result_payload width c.ty hNotWide, zeroBytes,
      show 2 * width.bytes ≤ unrollLimit by
          rcases width.valid with hw | hw <;> simp [Width.bytes, hw, unrollLimit],
      ↓reduceIte] at hRest
    cases hOp : c.op <;> simp only [hOp] at hRest
    case' mul => split at hRest
    all_goals
      simp only [freshSlot_bind_eq, pure_bind_eq] at hRest
      obtain ⟨rTag, sTag⟩ := BindStep.of_bind hRest
      obtain ⟨hTagB, hTagA⟩ := accessOf_word_ok sTag.first
      obtain ⟨rCp, sCp⟩ := BindStep.of_bind sTag.next
      obtain ⟨hCpAfter, hCp⟩ := copy_scalar_word_mem_ok sCp.first
      obtain ⟨acc, hAccB, hCpCode⟩ := hCp
      obtain ⟨hFullCode, hFullAfter⟩ := M.pure_ok.1 sCp.next
      have hTagEq := flatWidth_eq_of_bytes hTagB
      have hAccEq := flatWidth_eq_of_bytes hAccB
      exact
        ⟨by
          try
            rename_i hfull
            simp only [narrowCompStmt, hfull, ↓reduceIte]
          simpa [hCpCode, pieces_two_words hTagB, hTagEq, hAccEq, hOp, narrowCompStmt, tailCode,
            TailStore.stmt, List.range_succ, flatWidthOfBytes_word_bytes width, seqs] using
            hFullCode.symm,
          by
          simpa [← hFullAfter, hCpAfter, hTagA, Nat.add_assoc] using
            checked_slot_grow (m₂ := q.after)⟩

/-- Unpacks the narrow `lowerChecked` memory branch and finishes via `EvalCommit.Ready.toMem`. -/
private theorem checked_sim_narrow_mem {width : Width} {c : CheckedSimCtx width} {addr off : Nat}
    (h : CheckedSimOk c) (hNotWide : ¬(width.bytes < c.ty.bytes width))
    (hDest : c.base.low.dest = .mem addr off) :
    ∃ fuel,
      Finish c.base.run c.base.low.scope c.base.low.before c.base.chk.ty c.base.low.dest
        c.base.flatState ⟨.normal c.res, c.base.state.tick⟩
        (Flat.exec c.base.run.flat fuel c.base.low.code c.base.flatState) := by
  have lowered := h.before.lowered
  simp only [lowerExp_checked, lowerChecked, h.before.inv.scopeWidth, hNotWide, ↓reduceIte,
    hDest] at lowered
  obtain ⟨r1, step1⟩ := BindStep.of_bind lowered
  obtain ⟨r2, step2⟩ := BindStep.of_bind step1.next
  let q : OperandsQuery :=
    ⟨r1.mid, r2.mid, c.ty, c.lhs, c.rhs, r1.val.1, r2.val.1, r1.val.2, r2.val.2, c.lhsVal, c.rhsVal⟩
  have hQOk :
    OperandsQueryOk
      ⟨c.base.run, c.base.low.scope, c.base.low.before, c.base.state.tick,
        { c.base.flatState with cost := c.base.flatState.cost + 1 }⟩
      q :=
    ⟨step1.first, step2.first, h.lhsEval, h.rhsEval⟩
  obtain ⟨fst₂, hOps⟩ :=
    operands_reach (c :=
      ⟨c.base.run, c.base.low.scope, c.base.low.before, c.base.state.tick,
        { c.base.flatState with cost := c.base.flatState.cost + 1 }⟩)
      h.start.inv (q := q) hQOk
  have hMem := lowerChecked_narrow_mem_ok (q := q) h hNotWide hQOk
  rw [hDest] at hMem
  obtain ⟨hCodeEq, hGrowsAfter⟩ := hMem
  obtain ⟨fst₃, compReach, computed⟩ :=
    compute_checked_narrow (narrow_computeReady (q := q) h ⟨hQOk, hOps.operands, hNotWide⟩)
      h.applied
  let compStmt := narrowCompStmt width c.op c.ty r2.mid.nextSlot r1.val.2 r2.val.2
  let tail : CheckedTail width :=
    ⟨c.base.run.flat, fst₃, homeIn c.base.run c.base.low.scope, c.ty, c.res, r2.mid.nextSlot + 1,
      addr, off, flatWidthOfBytes width.bytes, 2,
      [⟨flatWidthOfBytes (c.ty.bytes width), width.bytes, .slot r2.mid.nextSlot⟩]⟩
  rw [hCodeEq]
  exact
    EvalCommit.Ready.toMem (c :=
      ⟨c.base, .checked c.op c.ty c.lhs c.rhs, fst₂, r2.mid, .result .unit (.scalar c.ty), c.res,
        .seq compStmt tail.code, .seq r1.val.1 (.seq r2.val.1 (.seq compStmt tail.code))⟩)
      (m := ⟨fst₃, addr, off, compStmt, tail.code⟩)
      ⟨h.before, h.chkTy, hOps.operands.fresh,
        (grows_atomOperand c.base.low.scope c.lhs c.base.low.before r1.val r1.mid step1.first).trans
          (grows_atomOperand c.base.low.scope c.rhs r1.mid r2.val r2.mid step2.first),
        hGrowsAfter, fun _ hr => hOps.seqCont _ _ hr⟩
      ⟨hDest, rfl, by
        rw [result_size width c.ty hNotWide]
        rcases width.valid with hw | hw <;> simp [Width.bytes, hw], by
        simpa [compStmt] using compReach, computed.frame, fun hSpan =>
        checked_tail_narrow (t := tail)
          ⟨rfl, rfl, flatWidthOfBytes_word_bytes width,
            flatWidthOfBytes_scalar_bytes width c.ty hNotWide,
            CheckedOp.hasChecked_of_apply h.applied, hNotWide, by
            simpa [result_size width c.ty hNotWide] using hSpan⟩
          computed.outcome⟩

/-- Handles the word-or-smaller branch of `checked_sim`. -/
private theorem checked_sim_narrow {width : Width} {c : CheckedSimCtx width} (h : CheckedSimOk c)
    (hNotWide : ¬(width.bytes < c.ty.bytes width)) :
    ∃ fuel,
      Finish c.base.run c.base.low.scope c.base.low.before c.base.chk.ty c.base.low.dest
        c.base.flatState ⟨.normal c.res, c.base.state.tick⟩
        (Flat.exec c.base.run.flat fuel c.base.low.code c.base.flatState) := by
  cases hd : c.base.low.dest with
  | mem addr off =>
    rw [← hd]
    exact checked_sim_narrow_mem h hNotWide hd
  | none =>
    have lowered := h.before.lowered
    simp only [lowerExp_checked, lowerChecked, h.before.inv.scopeWidth, hNotWide, ↓reduceIte,
      hd] at lowered
    obtain ⟨r1, step1⟩ := BindStep.of_bind lowered
    obtain ⟨r2, step2⟩ := BindStep.of_bind step1.next
    have hStart :=
      Before.start (c :=
        ⟨c.base.run, c.base.low, c.base.chk, .checked c.op c.ty c.lhs c.rhs, c.base.state,
          c.base.flatState⟩)
        h.before h.chkTy
    obtain ⟨fst₂, hOps⟩ :=
      operands_reach (c :=
        ⟨c.base.run, c.base.low.scope, c.base.low.before, c.base.state.tick,
          { c.base.flatState with cost := c.base.flatState.cost + 1 }⟩)
        hStart.inv (q :=
        ⟨r1.mid, r2.mid, c.ty, c.lhs, c.rhs, r1.val.1, r2.val.1, r1.val.2, r2.val.2, c.lhsVal,
          c.rhsVal⟩)
        ⟨step1.first, step2.first, h.lhsEval, h.rhsEval⟩
    obtain ⟨hCode, hAfter⟩ := M.pure_ok.1 step2.next
    rw [← hd, ← hCode]
    exact
      EvalCommit.Ready.toNone (c :=
        ⟨c.base, .checked c.op c.ty c.lhs c.rhs, fst₂, r2.mid, .result .unit (.scalar c.ty), c.res,
          .skip, .seq r1.val.1 r2.val.1⟩)
        ⟨h.before, h.chkTy, hOps.operands.fresh,
          (grows_atomOperand c.base.low.scope c.lhs c.base.low.before r1.val r1.mid
                step1.first).trans
            (grows_atomOperand c.base.low.scope c.rhs r1.mid r2.val r2.mid step2.first),
          by
          rw [← hAfter]
          exact .refl _, fun _ hr => by
          rw [hr.skip_inv]
          exact hOps.reach⟩
        hd (by simp) hOps.reach
  | slot _
  | pair _
  | wide _ _ =>
    have lowered := h.before.lowered
    simp only [lowerExp_checked, lowerChecked, h.before.inv.scopeWidth, hNotWide, ↓reduceIte,
      hd] at lowered
    obtain ⟨_, step1⟩ := BindStep.of_bind lowered
    obtain ⟨_, step2⟩ := BindStep.of_bind step1.next
    have hRest := step2.next
    simp [memDest, M.bind_ok] at hRest

/-- A checked operation simulates, by the unified `Computed`, `CheckedTail`, and `EvalCommit`
lemmas across narrow and 64-bit targets. -/
public theorem checked_sim (width : Width) (op : CheckedOp) (ty : Scalar) (lhs rhs : Atom) :
    ExpSim width (.checked op ty lhs rhs) := by
  intro run low chk st fst out before eval
  have chkTy : chk.ty = some (.result .unit (.scalar ty)) := by
    have h := before.typed
    simp only [Check.typeOf, except_bind_ok] at h
    obtain ⟨_, -, hTyped2⟩ := h
    obtain ⟨_, -, eq⟩ := hTyped2
    split at eq <;>
      simp_all [pure, Except.pure, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
  simp only [Exp.eval, before.inv.runOk.coreWidth] at eval
  obtain ⟨x, y, hScalar⟩ := evalScalar_both ⟨width, ty, st.cells, lhs, rhs⟩ eval
  obtain ⟨res, applied, rfl⟩ := Option.map_eq_some_iff.1 hScalar.applied
  have hc := CheckedOp.hasChecked_of_apply applied
  let c : CheckedSimCtx width := ⟨⟨run, low, chk, st, fst⟩, op, ty, lhs, rhs, x, y, res⟩
  have hOk : CheckedSimOk c := ⟨before, chkTy, hScalar.lhs, hScalar.rhs, applied⟩
  by_cases hWide : width.bytes < ty.bytes width
  · rcases width with ⟨wb, hw⟩
    rcases hw with rfl | rfl
    · have hTy64 : ty = .u64 := by
        cases ty <;> simp_all [Scalar.hasChecked, Scalar.bytes, Width.bytes]
      exact checked_sim_wide (c := c) hOk hTy64
    · cases ty <;> simp [Scalar.bytes, Width.bytes] at hWide
  · exact checked_sim_narrow hOk hWide

end Millipede.Lower.Sim
