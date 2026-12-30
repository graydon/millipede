module

public import Millipede.Compile.LowerSimValueProofs

/-!
# The simulation of checked arithmetic

Checked arithmetic computes a result value together with an overflow flag and stores the resulting
`Result` enum into memory. On 32-bit targets, 64-bit checked operations compute two 32-bit limbs
plus an overflow flag.

`checked_tail` and `checked_tail_wide` zero-fill and populate a narrow or 64-bit `Result` in
destination memory using shared aligned-store and `Bytes.writeBytes_overlay` lemmas. `compute_add`,
`compute_sub`, and `compute_mul` simulate narrow checked arithmetic, while `compute_add_wide`,
`compute_sub_wide`, and `compute_mul_wide` simulate 64-bit checked arithmetic on 32-bit targets via
pure-block Hoare helpers. `checked_sim` composes operand evaluation, arithmetic, and
`CheckedMemPlan.finish` into `ExpSim`.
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

/-- Non-overflow post-state of a narrow checked operation: result is `.ok (.scalar ty n)`, `n`
fits in `ty`, `bad` is zero, and `r` holds `n`. This is proof-only evidence. -/
private structure ComputedOk (width : Width) (r bad : Nat) (fst' : Flat.State width.bits)
    (res : Val) (ty : Scalar) (n : Nat) : Prop where
  /-- Core result is `.ok (.scalar ty n)` -/
  resEq : res = .ok (.scalar ty n)
  /-- result number fits in `ty` -/
  lt : n < ty.size width
  /-- overflow flag slot is zero -/
  badZero : fst'.frame.slots bad = 0
  /-- result value slot holds `n` -/
  valEq : fst'.frame.slots r = BitVec.ofNat width.bits n

/-- What a checked operation's computation leaves in `r` and `bad`. This is proof-only evidence. -/
private structure Computed (width : Width) (r bad : Nat) (fst fst' : Flat.State width.bits)
    (res : Val) (ty : Scalar) : Prop where
  /-- computation preserves every slot below `r` and all memory -/
  frame : FramePreserved (Footprint.fresh r) 0 fst fst'
  /-- either no overflow (`ComputedOk`) or overflow (`err ()` with nonzero `bad`) -/
  outcome :
    (∃ n, ComputedOk width r bad fst' res ty n) ∨ (res = .err .unit ∧ fst'.frame.slots bad ≠ 0)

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

/-- What a checked operation's code needs of its operands and slots. Proof-only evidence. -/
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

/-- Word-width validity and operand word bounds derived from `ComputeReady`. This is proof-only
evidence. -/
private structure ComputeBounds (width : Width) (x y : Nat) : Prop where
  /-- target bit width is nonzero -/
  bitsNe0 : width.bits ≠ 0
  /-- `2 ^ width.bits` exceeds `65536` -/
  powGt : 65536 < 2 ^ width.bits
  /-- first operand fits in a machine word -/
  xLt : x < 2 ^ width.bits
  /-- second operand fits in a machine word -/
  yLt : y < 2 ^ width.bits

/-- Word-width validity and operand word bounds derived from `ComputeReady`. -/
private theorem ComputeReady.bounds {width : Width} {c : ComputeCtx width}
    (ready : ComputeReady c) : ComputeBounds width c.x c.y := by
  have hW : width.bits ≠ 0 ∧ 65536 < 2 ^ width.bits := by
    rcases width.valid with h | h <;> rw [h] <;> decide
  have := ready.lhsLt
  have := ready.rhsLt
  have := ready.size
  exact ⟨hW.1, hW.2, by omega, by omega⟩

/-- A pure statement writing only slots `≥ c.r` establishes `Reaches` and `Computed` into
`(c.r, c.r + 1)`. -/
private theorem computed_of_pure {width : Width} {c : ComputeCtx width} {code : Flat.Stmt}
    (hPure : isPure code = true) (hWrites : ∀ d ∈ pureWrites code, c.r ≤ d)
    (hPost :
      (∃ n,
          ComputedOk width c.r (c.r + 1) { c.fst with frame := runPure c.fst.frame code } c.res c.ty
            n) ∨
        (c.res = .err .unit ∧ (runPure c.fst.frame code).slots (c.r + 1) ≠ 0)) :
    ∃ fst', Reaches c.ctx code c.fst fst' ∧ Computed width c.r (c.r + 1) c.fst fst' c.res c.ty :=
  ⟨{ c.fst with frame := runPure c.fst.frame code }, Reaches.of_isPure hPure,
    ⟨FramePreserved.of_isPure hPure fun d hd => by simpa only [Footprint.fresh] using hWrites d hd,
      hPost⟩⟩

/-- The code of a checked addition leaves the sum and whether it does not fit. -/
private theorem compute_add {width : Width} {c : ComputeCtx width} (ready : ComputeReady c)
    (h : CheckedOp.apply width .add c.ty c.x c.y = some c.res) :
    ∃ fst',
      Reaches c.ctx
          (seqs
            [.bin c.r .add c.a c.b,
              if c.ty.size width - 1 + 1 = 2 ^ width.bits then .bin (c.r + 1) .ult (.slot c.r) c.a
              else .bin (c.r + 1) .ult (.imm (c.ty.size width - 1)) (.slot c.r)])
          c.fst fst' ∧
        Computed width c.r (c.r + 1) c.fst fst' c.res c.ty := by
  have hb := ready.bounds
  have hbits := hb.bitsNe0
  have hgt := hb.powGt
  have hxw := hb.xLt
  have hyw := hb.yLt
  have hx := ready.lhsLt
  have hy := ready.rhsLt
  have size := ready.size
  have hMaxLt : c.ty.size width - 1 < 2 ^ width.bits := by omega
  split <;>
    · rename_i hBranch
      refine
        computed_of_pure rfl
          (fun d hd => by
            simp only [pureWrites, seqs, List.mem_append, List.mem_singleton] at hd
            omega)
          ?_
      rcases checked_add_apply h with ⟨lt, hRes⟩ | ⟨ge, hRes⟩
      · refine .inl ⟨c.x + c.y, hRes, lt, ?_, ?_⟩
        · dsimp only [runPure, seqs]
          simp (disch := omega) only [Frame.set_slots, ↓reduceIte, Operand.eval_slot,
            Operand.eval_imm, operand_eval_set_ge ready.aBelow, ready.lhsEval, ready.rhsEval,
            Flat.BinOp.eval, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hxw,
            Nat.mod_eq_of_lt hyw]
          rw [Nat.mod_eq_of_lt (show c.x + c.y < 2 ^ width.bits by omega)]
          try rw [Nat.mod_eq_of_lt hMaxLt]
          exact ite_eq_right (by omega)
        · dsimp only [runPure, seqs]
          simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte, ready.lhsEval,
            ready.rhsEval, Flat.BinOp.eval]
          exact BitVec.ofNat_add_ofNat _ _
      · refine .inr ⟨hRes, ?_⟩
        dsimp only [runPure, seqs]
        simp (disch := omega) only [Frame.set_slots, ↓reduceIte, Operand.eval_slot,
          Operand.eval_imm, operand_eval_set_ge ready.aBelow, ready.lhsEval, ready.rhsEval,
          Flat.BinOp.eval, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hxw,
          Nat.mod_eq_of_lt hyw]
        first
        | ( have hlt_lt : (c.x + c.y) % 2 ^ width.bits < c.x := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              omega
            simp [hlt_lt, hbits])
        | ( simp [Nat.mod_eq_of_lt (show c.x + c.y < 2 ^ width.bits by omega),
              Nat.mod_eq_of_lt (show c.ty.size width - 1 < 2 ^ width.bits by omega), hbits]
            omega)

/-- The code of a checked subtraction leaves the difference and whether it does not fit. -/
private theorem compute_sub {width : Width} {c : ComputeCtx width} (ready : ComputeReady c)
    (h : CheckedOp.apply width .sub c.ty c.x c.y = some c.res) :
    ∃ fst',
      Reaches c.ctx (seqs [.bin c.r .sub c.a c.b, .bin (c.r + 1) .ult c.a c.b]) c.fst fst' ∧
        Computed width c.r (c.r + 1) c.fst fst' c.res c.ty := by
  have hb := ready.bounds
  have hbits := hb.bitsNe0
  have hxw := hb.xLt
  have hyw := hb.yLt
  have hx := ready.lhsLt
  have hy := ready.rhsLt
  refine
    computed_of_pure rfl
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
    · dsimp only [runPure, seqs]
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
    simp [hbits, lt]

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
        Computed width c.r (c.r + 1) c.fst fst' c.res c.ty := by
  have hb := ready.bounds
  have hbits := hb.bitsNe0
  have hxw := hb.xLt
  have hyw := hb.yLt
  have hx := ready.lhsLt
  have hy := ready.rhsLt
  refine
    computed_of_pure rfl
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
      · dsimp only [runPure, seqs]
        simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte, ready.lhsEval,
          ready.rhsEval, zero, Flat.BinOp.eval, BitVec.ofNat_mul_ofNat, Nat.zero_mul]
    · rw [zero, Nat.zero_mul] at ge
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
      · dsimp only [runPure, seqs]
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
      simp [hbits, hNe]

/-- The code of a checked multiplication leaves the product and whether it does not fit. -/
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
        Computed width c.r (c.r + 1) c.fst fst' c.res c.ty := by
  have hb := ready.bounds
  have hbits := hb.bitsNe0
  have hgt := hb.powGt
  have hx := ready.lhsLt
  have hy := ready.rhsLt
  have size := ready.size
  split
  · exact compute_mul_full ready ‹_› (checked_mul_apply h)
  · have hProdLe := Nat.mul_le_mul (show c.x ≤ 255 by omega) (show c.y ≤ 255 by omega)
    refine
      computed_of_pure rfl
        (fun d hd => by
          simp only [pureWrites, seqs, List.mem_append, List.mem_singleton] at hd
          omega)
        ?_
    rcases checked_mul_apply h with ⟨lt, hRes⟩ | ⟨ge, hRes⟩
    · refine .inl ⟨c.x * c.y, hRes, lt, ?_, ?_⟩
      · dsimp only [runPure, seqs]
        simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte, Operand.eval_slot,
          Operand.eval_imm, ready.lhsEval, ready.rhsEval, Flat.BinOp.eval, BitVec.ofNat_mul_ofNat,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show c.x * c.y < 2 ^ width.bits by omega),
          Nat.mod_eq_of_lt (show c.ty.size width - 1 < 2 ^ width.bits by omega)]
      · dsimp only [runPure, seqs]
        simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte, ready.lhsEval,
          ready.rhsEval, Flat.BinOp.eval, BitVec.ofNat_mul_ofNat]
    · refine .inr ⟨hRes, ?_⟩
      dsimp only [runPure, seqs]
      simp (disch := omega) only [Frame.set_slots, ↓reduceIte, Operand.eval_slot, Operand.eval_imm,
        ready.lhsEval, ready.rhsEval, Flat.BinOp.eval, BitVec.ofNat_mul_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show c.x * c.y < 2 ^ width.bits by omega),
        Nat.mod_eq_of_lt (show c.ty.size width - 1 < 2 ^ width.bits by omega)]
      simp [hbits]
      omega

/-! ## Shared aligned store and `Result` tails -/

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

/-- Writable destination byte span `[slots addr + off, +span)` fitting in the address space. This
is proof-only evidence. -/
private structure DestSpan {w : Nat} (fst : Flat.State w) (addr off span : Nat) : Prop where
  /-- destination span does not wrap the address space -/
  fits : (fst.frame.slots addr).toNat + off + span ≤ 2 ^ w
  /-- destination span is writable in memory -/
  writable : fst.mem.writable ((fst.frame.slots addr).toNat + off) span = true

/-- Destination memory-span context for aligned stores inside `Result` tails. This is data. -/
private structure MemStoreCtx where
  /-- machine word bit width -/
  w : Nat
  /-- Flat execution context -/
  ctx : Flat.Ctx w
  /-- baseline Flat state defining the destination address and regions -/
  fst : Flat.State w
  /-- slot holding the base address -/
  addr : Nat
  /-- byte offset from the base address -/
  off : Nat
  /-- total byte span of the `Result` destination -/
  span : Nat

/-- Single aligned store descriptor within a `Result` tail. This is data. -/
private structure AlignedStore where
  /-- store access width -/
  wAcc : Flat.Width
  /-- byte offset inside the `Result` span -/
  offset : Nat
  /-- source operand being stored -/
  src : Flat.Operand

/-- Agreement of frame and memory regions between two Flat states. This is proof-only evidence. -/
private structure SameFrameRegions {w : Nat} (fst st : Flat.State w) : Prop where
  /-- frames are identical -/
  frameEq : st.frame = fst.frame
  /-- memory regions are identical -/
  regionsEq : st.mem.regions = fst.mem.regions

/-- One aligned store inside a `Result` tail preserving frame and memory regions. -/
private theorem checked_mem_store {m : MemStoreCtx} {st : Flat.State m.w} {s : AlignedStore}
    (hSpan : DestSpan m.fst m.addr m.off m.span) (hSame : SameFrameRegions m.fst st)
    (inBounds : s.offset + s.wAcc.bytes ≤ m.span) :
    Reaches m.ctx (.store s.wAcc (.slot m.addr) (m.off + s.offset) s.src) st
      { st with
        mem :=
          st.mem.writeNat ((m.fst.frame.slots m.addr).toNat + m.off + s.offset) s.wAcc.bytes
            (s.src.eval st.frame).toNat } := by
  have hFits := hSpan.fits
  have hPos : 0 < s.wAcc.bytes := by cases s.wAcc <;> decide
  simpa [Nat.add_assoc] using
    Reaches.store (ctx := m.ctx) (st := st) (base := .slot m.addr) (offset := m.off + s.offset)
      (src := s.src) (width := s.wAcc)
      (effectiveAddr_ofNat (base := (m.fst.frame.slots m.addr).toNat) (by omega)
        (by simp [hSame.frameEq]))
      (by
        simpa [Memory.writable, hSame.regionsEq, Nat.add_assoc] using
          writable_within hSpan.writable (start := s.offset) (len := s.wAcc.bytes) inBounds)

/-- One aligned store overlaying bytes inside an already-written destination buffer of length
`m.span`. -/
private theorem checked_overlay_store {m : MemStoreCtx} {s : AlignedStore} {buf : List UInt8}
    (hSpan : DestSpan m.fst m.addr m.off m.span) (hLen : buf.length = m.span)
    (inBounds : s.offset + s.wAcc.bytes ≤ m.span) :
    Reaches m.ctx (.store s.wAcc (.slot m.addr) (m.off + s.offset) s.src)
      { m.fst with mem := m.fst.mem.writeBytes ((m.fst.frame.slots m.addr).toNat + m.off) buf }
      { m.fst with
        mem :=
          m.fst.mem.writeBytes ((m.fst.frame.slots m.addr).toNat + m.off)
            (Bytes.overlay buf s.offset
              (Memory.natBytes (s.src.eval m.fst.frame).toNat s.wAcc.bytes)) } := by
  have hStore :=
    checked_mem_store (m := m) (s := s) (st :=
      { m.fst with mem := m.fst.mem.writeBytes ((m.fst.frame.slots m.addr).toNat + m.off) buf })
      hSpan ⟨rfl, by simp [Memory.writeBytes]⟩ inBounds
  simpa only [Memory.writeNat,
    Bytes.writeBytes_overlay m.fst.mem ((m.fst.frame.slots m.addr).toNat + m.off) s.offset buf
        (Memory.natBytes (s.src.eval m.fst.frame).toNat s.wAcc.bytes)
        (by simpa [Memory.natBytes_length, hLen] using inBounds)] using
    hStore

/-- Overlaying a list's own prefix at offset 0 leaves it unchanged. -/
private theorem overlay_self_prefix {a b : List UInt8} : Bytes.overlay (a ++ b) 0 a = a ++ b := by
  simp [Bytes.overlay]

/-- Parameters for the taken overflow branch of a `Result` tail. This is data. -/
private structure ErrTailCtx where
  /-- destination memory-span context -/
  m : MemStoreCtx
  /-- overflow flag slot -/
  badSlot : Nat
  /-- tag store width -/
  wAcc : Flat.Width
  /-- zero-fill prefix statement -/
  zeroCode : Flat.Stmt
  /-- non-overflow branch statement -/
  okCode : Flat.Stmt
  /-- zero buffer written by `zeroCode` -/
  zBuf : List UInt8

/-- Length bounds for `checked_tail_err`. This is proof-only evidence. -/
private structure ErrTailBounds (e : ErrTailCtx) : Prop where
  /-- zero buffer covers the destination span -/
  bufLen : e.zBuf.length = e.m.span
  /-- tag store fits inside the destination span -/
  tagLe : e.wAcc.bytes ≤ e.m.span

/-- Zero-filling followed by the taken overflow branch overlays the tag word `1` at offset 0. -/
private theorem checked_tail_err {e : ErrTailCtx}
    (hSpan : DestSpan e.m.fst e.m.addr e.m.off e.m.span)
    (hZero :
      Reaches e.m.ctx e.zeroCode e.m.fst
        { e.m.fst with
          mem := e.m.fst.mem.writeBytes ((e.m.fst.frame.slots e.m.addr).toNat + e.m.off) e.zBuf })
    (hBounds : ErrTailBounds e) (badNe : e.m.fst.frame.slots e.badSlot ≠ 0) :
    Reaches e.m.ctx
      (seqs
        [e.zeroCode,
          .ite (.slot e.badSlot) (.store e.wAcc (.slot e.m.addr) e.m.off (.imm 1)) e.okCode])
      e.m.fst
      { e.m.fst with
        mem :=
          e.m.fst.mem.writeBytes ((e.m.fst.frame.slots e.m.addr).toNat + e.m.off)
            (Bytes.overlay e.zBuf 0
              (Memory.natBytes ((Flat.Operand.imm 1).eval e.m.fst.frame).toNat e.wAcc.bytes)) } :=
  Reaches.seqs_cons (ss := [_]) hZero
    (Reaches.ite_true (cond := .slot e.badSlot) (b := e.okCode) (by simpa using badNe)
      (by
        have hTagLe := hBounds.tagLe
        simpa only [Nat.add_zero] using
          checked_overlay_store (m := e.m) (s := ⟨e.wAcc, 0, .imm 1⟩) (buf := e.zBuf) hSpan
            hBounds.bufLen
            (by
              dsimp only
              omega)))

/-- Statement emitted after a narrow checked computation to store its `Result` in memory. -/
private def narrowTailCode (width : Width) (tagW acc : Flat.Width)
    (addr off valSlot badSlot : Nat) : Flat.Stmt :=
  seqs
    [seqs
        [.store tagW (.slot addr) (off + 0) (.imm 0),
          .store tagW (.slot addr) (off + width.bytes) (.imm 0)],
      .ite (.slot badSlot) (.store tagW (.slot addr) off (.imm 1))
        (seqs
          [.store tagW (.slot addr) off (.imm 0),
            .store acc (.slot addr) (off + width.bytes) (.slot valSlot)])]

/-- Context for storing a narrow checked `Result` into destination memory. This is data. -/
private structure NarrowTailCtx (width : Width) where
  /-- Flat execution context -/
  ctx : Flat.Ctx width.bits
  /-- starting Flat state -/
  fst : Flat.State width.bits
  /-- path-home map for encoding -/
  homeOf : Path → Option PathHome
  /-- narrow scalar payload type -/
  ty : Scalar
  /-- expected Core `Result` value -/
  res : Val
  /-- slot holding the computed value -/
  valSlot : Nat
  /-- slot holding the overflow flag -/
  badSlot : Nat
  /-- destination base slot -/
  addr : Nat
  /-- destination offset -/
  off : Nat
  /-- payload store width -/
  acc : Flat.Width
  /-- tag store width -/
  tagW : Flat.Width

/-- Scalar and access-width witnesses for a narrow checked `Result` tail. This is proof-only
evidence. -/
private structure NarrowCheckedMeta (width : Width) (ty : Scalar) (tagW acc : Flat.Width) :
    Prop where
  /-- scalar supports checked arithmetic -/
  hasChecked : ty.hasChecked = true
  /-- scalar fits in a single machine word -/
  notWide : ¬(width.bytes < ty.bytes width)
  /-- tag store width equals machine word bytes -/
  tagBytes : tagW.bytes = width.bytes
  /-- payload store width equals `ty.bytes width` -/
  accBytes : acc.bytes = ty.bytes width

/-- Zero-initializing the two tag-sized words of a narrow `Result` writes two zero words. -/
private theorem checked_tail_zero {width : Width} {t : NarrowTailCtx width}
    (hTag : t.tagW.bytes = width.bytes) (hSpan : DestSpan t.fst t.addr t.off (2 * width.bytes)) :
    Reaches t.ctx
      (seqs
        [.store t.tagW (.slot t.addr) (t.off + 0) (.imm 0),
          .store t.tagW (.slot t.addr) (t.off + width.bytes) (.imm 0)])
      t.fst
      { t.fst with
        mem :=
          t.fst.mem.writeBytes ((t.fst.frame.slots t.addr).toNat + t.off)
            (Memory.natBytes 0 width.bytes ++ Memory.natBytes 0 width.bytes) } := by
  let m : MemStoreCtx := ⟨width.bits, t.ctx, t.fst, t.addr, t.off, 2 * width.bytes⟩
  have z :=
    Reaches.seqs_cons (ss := [_])
      (checked_mem_store (m := m) (s := ⟨t.tagW, 0, .imm 0⟩) hSpan ⟨rfl, rfl⟩
        (show 0 + t.tagW.bytes ≤ 2 * width.bytes by omega))
      (checked_mem_store (m := m) (s := ⟨t.tagW, width.bytes, .imm 0⟩) hSpan
        ⟨rfl, by simp [m, Memory.writeNat, Memory.writeBytes]⟩
        (show width.bytes + t.tagW.bytes ≤ 2 * width.bytes by omega))
  dsimp only [m] at z
  have app :=
    writeBytes_append t.fst.mem ((t.fst.frame.slots t.addr).toNat + t.off)
      (Memory.natBytes 0 width.bytes) (Memory.natBytes 0 width.bytes)
  simp only [Memory.natBytes_length] at app
  simpa only [Operand.eval_imm, BitVec.toNat_ofNat, Nat.zero_mod, hTag, Nat.add_zero,
    Memory.writeNat, app] using z

/-- Encodes an `ok` narrow scalar `Result` as a tag word followed by the scalar bytes and padding. -/
private theorem checked_tail_ok_encode {width : Width} {t : NarrowTailCtx width} {n : Nat}
    (hMeta : NarrowCheckedMeta width t.ty t.tagW t.acc)
    (hOk : ComputedOk width t.valSlot t.badSlot t.fst t.res t.ty n) :
    Ty.encodeIn width t.homeOf (.result .unit (.scalar t.ty)) t.res =
      some
        (Memory.natBytes 0 width.bytes ++ Memory.natBytes n (t.ty.bytes width) ++
          Layout.zeros (width.bytes - t.ty.bytes width)) := by
  rw [hOk.resEq]
  rcases width.valid with hw | hw <;>
    simp [Ty.encodeIn, Ty.encode, TyList.encodeAtIn, Layout.enumBytes, hOk.lt,
      result_payload width t.ty hMeta.notWide,
      show (Layout.enumShape width _).size = 2 * width.bytes from
          result_size width t.ty hMeta.notWide,
      Memory.natBytes_length, Layout.zeros, Width.bytes, hw]

/-- Completes `checked_tail` in the non-overflow (`ok`) branch. -/
private theorem checked_tail_ok {width : Width} {t : NarrowTailCtx width} {n : Nat}
    (hMeta : NarrowCheckedMeta width t.ty t.tagW t.acc)
    (hSpan : DestSpan t.fst t.addr t.off (2 * width.bytes))
    (hOk : ComputedOk width t.valSlot t.badSlot t.fst t.res t.ty n) :
    ∃ enc,
      Ty.encodeIn width t.homeOf (.result .unit (.scalar t.ty)) t.res = some enc ∧
        Reaches t.ctx (narrowTailCode width t.tagW t.acc t.addr t.off t.valSlot t.badSlot) t.fst
          { t.fst with
            mem := t.fst.mem.writeBytes ((t.fst.frame.slots t.addr).toNat + t.off) enc } := by
  have word : t.ty.bytes width = width.bytes ∨ t.ty.bytes width = 1 := by
    have hC := hMeta.hasChecked
    have hNw := hMeta.notWide
    rcases width.valid with hw | hw <;> cases width <;> simp at hw <;> subst hw <;>
      cases hTy : t.ty <;>
      simp_all [Scalar.hasChecked, Scalar.bytes, Width.bytes]
  have nSmall : n < 2 ^ width.bits := by
    have nlt := hOk.lt
    have hC := hMeta.hasChecked
    have hNw := hMeta.notWide
    rcases width.valid with hw | hw <;> cases hTy : t.ty <;>
      simp_all [Scalar.size, Scalar.hasChecked, Scalar.bytes, Width.bytes] <;>
      omega
  have zeroW : Memory.natBytes 0 width.bytes = Layout.zeros width.bytes := by
    rcases width.valid with hw | hw <;> simp [Width.bytes, hw] <;> decide
  refine ⟨_, checked_tail_ok_encode hMeta hOk, ?_⟩
  let m : MemStoreCtx := ⟨width.bits, t.ctx, t.fst, t.addr, t.off, 2 * width.bytes⟩
  let z2w := Memory.natBytes 0 width.bytes ++ Memory.natBytes 0 width.bytes
  have hLenZ : z2w.length = 2 * width.bytes := by
    simp [z2w, Memory.natBytes_length]
    omega
  have t0 :=
    checked_overlay_store (m := m) (s := ⟨t.tagW, 0, .imm 0⟩) (buf := z2w) hSpan hLenZ
      (show 0 + t.tagW.bytes ≤ 2 * width.bytes
        by
        have := hMeta.tagBytes
        omega)
  have hZ0 :
    Bytes.overlay z2w 0
        (Memory.natBytes ((Flat.Operand.imm 0).eval t.fst.frame).toNat t.tagW.bytes) =
      z2w := by
    simpa [z2w, Flat.Operand.eval, hMeta.tagBytes] using
      overlay_self_prefix (a := Memory.natBytes 0 width.bytes) (b := Memory.natBytes 0 width.bytes)
  have t1 :=
    checked_overlay_store (m := m) (s := ⟨t.acc, width.bytes, .slot t.valSlot⟩) (buf := z2w) hSpan
      hLenZ
      (by
        rcases width.valid with hw | hw <;> rcases word with h | h <;>
          simp [m, Width.bytes, hw, hMeta.accBytes, h])
  have tRun :=
    Reaches.seqs_cons (ss := [_]) (checked_tail_zero hMeta.tagBytes hSpan)
      (Reaches.ite_false (cond := .slot t.badSlot) (a :=
        .store t.tagW (.slot t.addr) t.off (.imm 1)) (by simpa using hOk.badZero)
        (Reaches.seqs_cons (ss := [_]) (by simpa only [m, hZ0, Nat.add_zero] using t0)
          (by simpa only [m, seqs] using t1)))
  simp only [Flat.Operand.eval, hOk.valEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt nSmall,
    hMeta.accBytes] at tRun
  rcases width.valid with hw | hw <;> rcases word with h | h <;>
    simp only [h, Width.bytes, hw] at tRun zeroW ⊢ <;>
    simpa [narrowTailCode, seqs, Bytes.overlay, z2w, zeroW, Layout.zeros, Width.bytes, hw,
      Memory.natBytes_length, List.drop_append] using tRun

/-- The code after a narrow checked operation's computation writes the `Result`'s encoding. -/
private theorem checked_tail {width : Width} {t : NarrowTailCtx width}
    (hMeta : NarrowCheckedMeta width t.ty t.tagW t.acc)
    (hSpan : DestSpan t.fst t.addr t.off (2 * width.bytes))
    (hResult :
      (∃ n, ComputedOk width t.valSlot t.badSlot t.fst t.res t.ty n) ∨
        (t.res = .err .unit ∧ t.fst.frame.slots t.badSlot ≠ 0)) :
    ∃ enc,
      Ty.encodeIn width t.homeOf (.result .unit (.scalar t.ty)) t.res = some enc ∧
        Reaches t.ctx (narrowTailCode width t.tagW t.acc t.addr t.off t.valSlot t.badSlot) t.fst
          { t.fst with
            mem := t.fst.mem.writeBytes ((t.fst.frame.slots t.addr).toNat + t.off) enc } := by
  rcases hResult with ⟨n, hOk⟩ | ⟨hRes, badNe⟩
  · exact checked_tail_ok hMeta hSpan hOk
  · have pay := result_payload width t.ty hMeta.notWide
    have size := result_size width t.ty hMeta.notWide
    have hTagB := hMeta.tagBytes
    refine ⟨Memory.natBytes 1 width.bytes ++ Memory.natBytes 0 width.bytes, ?_, ?_⟩
    · rw [hRes]
      rcases width.valid with hw | hw <;>
        simp [Ty.encodeIn, TyList.encodeAtIn, Layout.enumBytes, pay,
          show (Layout.enumShape width _).size = 2 * width.bytes from size, Memory.natBytes,
          Layout.zeros, Width.bytes, hw, List.map_const']
    · have hOneMod : 1 % 2 ^ width.bits = 1 := by
        rcases width.valid with hw | hw <;> rw [hw] <;> decide
      let m : MemStoreCtx := ⟨width.bits, t.ctx, t.fst, t.addr, t.off, 2 * width.bytes⟩
      let e : ErrTailCtx :=
        ⟨m, t.badSlot, t.tagW,
          seqs
            [.store t.tagW (.slot t.addr) (t.off + 0) (.imm 0),
              .store t.tagW (.slot t.addr) (t.off + width.bytes) (.imm 0)],
          seqs
            [.store t.tagW (.slot t.addr) t.off (.imm 0),
              .store t.acc (.slot t.addr) (t.off + width.bytes) (.slot t.valSlot)],
          Memory.natBytes 0 width.bytes ++ Memory.natBytes 0 width.bytes⟩
      simpa [e, m, narrowTailCode, seqs, Bytes.overlay, Flat.Operand.eval, BitVec.toNat_ofNat,
        hOneMod, hTagB, List.drop_append] using
        checked_tail_err (e := e) hSpan (checked_tail_zero hTagB hSpan)
          ⟨by
            dsimp only [e, m]
            simp [Memory.natBytes_length]
            omega, by
            dsimp only [e, m]
            omega⟩
          badNe

/-! ## Wide (`u64`) checked operations on 32-bit targets -/

/-- Non-overflow post-state of a 64-bit checked operation on a 32-bit target. This is proof-only
evidence. -/
private structure ComputedWideOk (rlo rhi bad : Nat) (fst' : Flat.State 32) (res : Val) (n : Nat) :
    Prop where
  /-- Core result is `.ok (.u64 n)` -/
  resEq : res = .ok (.u64 n)
  /-- result number fits in 64 bits -/
  lt64 : n < 2 ^ 64
  /-- overflow flag slot is zero -/
  badZero : fst'.frame.slots bad = 0
  /-- low result slot holds `n % 2 ^ 32` -/
  loEq : fst'.frame.slots rlo = BitVec.ofNat 32 (n % 2 ^ 32)
  /-- high result slot holds `n / 2 ^ 32` -/
  hiEq : fst'.frame.slots rhi = BitVec.ofNat 32 (n / 2 ^ 32)

/-- Post-state of a 64-bit checked operation computed in 32-bit slots `rlo`, `rhi`, and `bad`. This
is proof-only evidence. -/
private structure ComputedWide (rlo rhi bad : Nat) (fst fst' : Flat.State 32) (res : Val) :
    Prop where
  /-- computation preserves every slot below `rlo` and all memory -/
  frame : FramePreserved (Footprint.fresh rlo) 0 fst fst'
  /-- either no overflow (`ComputedWideOk`) or overflow (`err ()` with nonzero `bad`) -/
  outcome :
    (∃ n, ComputedWideOk rlo rhi bad fst' res n) ∨ (res = .err .unit ∧ fst'.frame.slots bad ≠ 0)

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

/-- Input operands and bounds for a 64-bit checked operation on a 32-bit target. Proof-only
evidence. -/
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

/-- Evaluated `lo32`/`hi32` limbs of both 64-bit operands. This is proof-only evidence. -/
private structure WideInLimbs (c : ComputeWideCtx) : Prop where
  /-- low limb of `c.x` -/
  alo : c.alo.eval c.fst.frame = lo32 (BitVec.ofNat 64 c.x)
  /-- high limb of `c.x` -/
  ahi : c.ahi.eval c.fst.frame = hi32 (BitVec.ofNat 64 c.x)
  /-- low limb of `c.y` -/
  blo : c.blo.eval c.fst.frame = lo32 (BitVec.ofNat 64 c.y)
  /-- high limb of `c.y` -/
  bhi : c.bhi.eval c.fst.frame = hi32 (BitVec.ofNat 64 c.y)

/-- Input operands evaluated as `lo32` and `hi32` limbs of the two 64-bit operands. -/
private theorem ComputeReadyWide.limbs {c : ComputeWideCtx} (ready : ComputeReadyWide c) :
    WideInLimbs c :=
  ⟨ready.halo.trans (lo32_ofNat _).symm, ready.hahi.trans (hi32_ofNat ready.lhsLt).symm,
    ready.hblo.trans (lo32_ofNat _).symm, ready.hbhi.trans (hi32_ofNat ready.rhsLt).symm⟩

/-- A pure 32-bit statement writing only slots `≥ c.r` establishes `Reaches` and `ComputedWide`. -/
private theorem computedWide_of_pure {c : ComputeWideCtx} {code : Flat.Stmt}
    (hPure : isPure code = true) (hWrites : ∀ d ∈ pureWrites code, c.r ≤ d)
    (hPost :
      (∃ n,
          ComputedWideOk c.r (c.r + 1) (c.r + 2) { c.fst with frame := runPure c.fst.frame code }
            c.res n) ∨
        (c.res = .err .unit ∧ (runPure c.fst.frame code).slots (c.r + 2) ≠ 0)) :
    ∃ fst', Reaches c.ctx code c.fst fst' ∧ ComputedWide c.r (c.r + 1) (c.r + 2) c.fst fst' c.res :=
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
        ComputedWide c.r (c.r + 1) (c.r + 2) c.fst fst' c.res := by
  have hx := ready.lhsLt
  have hy := ready.rhsLt
  have hIn := ready.limbs
  let a := BitVec.ofNat 64 c.x
  let b := BitVec.ofNat 64 c.y
  have hOv := add_overflow_iff a b
  simp only [a, b, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hOv
  refine
    computedWide_of_pure rfl
      (fun d hd => by
        simp only [pureWrites, seqs, List.mem_append, List.mem_singleton] at hd
        omega)
      ?_
  rcases checked_add_apply h with ⟨lt, hRes⟩ | ⟨ge, hRes⟩
  · simp only [Scalar.size] at lt
    have hLimbs := limbs_of_pair64 (pair64_add_carry a b) (BitVec.ofNat_add_ofNat c.x c.y).symm lt
    refine .inl ⟨c.x + c.y, hRes, lt, ?_, ?_, ?_⟩
    all_goals
      dsimp only [runPure, seqs]
      simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte, Operand.eval_slot,
        operand_eval_set_ge ready.aloB, operand_eval_set_ge ready.ahiB,
        operand_eval_set_ge ready.bhiB, hIn.alo, hIn.ahi, hIn.blo, hIn.bhi]
    · exact hOv.2 lt
    · exact hLimbs.1
    · exact hLimbs.2
  · simp only [Scalar.size] at ge
    refine .inr ⟨hRes, ?_⟩
    dsimp only [runPure, seqs]
    simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte, Operand.eval_slot,
      operand_eval_set_ge ready.aloB, operand_eval_set_ge ready.ahiB,
      operand_eval_set_ge ready.bhiB, hIn.alo, hIn.ahi, hIn.blo, hIn.bhi]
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
        ComputedWide c.r (c.r + 1) (c.r + 2) c.fst fst' c.res := by
  have hx := ready.lhsLt
  have hy := ready.rhsLt
  have hIn := ready.limbs
  let a := BitVec.ofNat 64 c.x
  let b := BitVec.ofNat 64 c.y
  have hUn := sub_underflow_iff a b
  simp only [a, b, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hUn
  refine
    computedWide_of_pure rfl
      (fun d hd => by
        simp only [pureWrites, seqs, List.mem_append, List.mem_singleton] at hd
        omega)
      ?_
  rcases checked_sub_apply h (by simpa [Scalar.size] using hx) with ⟨le, lt, hRes⟩ | ⟨lt, hRes⟩
  · simp only [Scalar.size] at lt
    have hSubEq : BitVec.ofNat 64 (c.x - c.y) = a - b := by
      apply BitVec.eq_of_toNat_eq
      simp [a, b, BitVec.toNat_sub, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt lt]
      omega
    have hLimbs := limbs_of_pair64 (pair64_sub_borrow a b) hSubEq lt
    refine .inl ⟨c.x - c.y, hRes, lt, ?_, ?_, ?_⟩
    all_goals
      dsimp only [runPure, seqs]
      simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte, Operand.eval_slot,
        operand_eval_set_ge ready.aloB, operand_eval_set_ge ready.ahiB,
        operand_eval_set_ge ready.bloB, operand_eval_set_ge ready.bhiB, hIn.alo, hIn.ahi, hIn.blo,
        hIn.bhi]
    · exact hUn.2 le
    · exact hLimbs.1
    · exact hLimbs.2
  · refine .inr ⟨hRes, ?_⟩
    dsimp only [runPure, seqs]
    simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte, Operand.eval_slot,
      operand_eval_set_ge ready.aloB, operand_eval_set_ge ready.ahiB,
      operand_eval_set_ge ready.bloB, operand_eval_set_ge ready.bhiB, hIn.alo, hIn.ahi, hIn.blo,
      hIn.bhi]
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

/-- Evaluates checked 64-bit multiplication on a 32-bit target into slots `c.r`, `c.r + 1`, and
`c.r + 2`. -/
private theorem compute_mul_wide {c : ComputeWideCtx} (ready : ComputeReadyWide c)
    (h : CheckedOp.apply .w32 .mul .u64 c.x c.y = some c.res) :
    ∃ fst',
      Reaches c.ctx (seqs (mulWideArith c.r c.alo c.ahi c.blo c.bhi ++ mulWideFlag c.r c.ahi c.bhi))
          c.fst fst' ∧
        ComputedWide c.r (c.r + 1) (c.r + 2) c.fst fst' c.res := by
  have hx := ready.lhsLt
  have hy := ready.rhsLt
  have hIn := ready.limbs
  let a := BitVec.ofNat 64 c.x
  let b := BitVec.ofNat 64 c.y
  have hOv := mul_overflow_iff a b
  simp only [a, b, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hOv
  refine
    computedWide_of_pure rfl
      (fun d hd => by
        simp only [mulWideArith, mulWideFlag, List.cons_append, List.nil_append, seqs, pureWrites,
          List.mem_cons, List.not_mem_nil, or_false] at hd
        omega)
      ?_
  rw [runPure_seqs_append c.fst.frame (mulWideArith c.r c.alo c.ahi c.blo c.bhi)
      (mulWideFlag c.r c.ahi c.bhi) (by simp [mulWideArith]) (by simp [mulWideFlag])]
  generalize hFr₁ : runPure c.fst.frame (seqs (mulWideArith c.r c.alo c.ahi c.blo c.bhi)) = fr₁
  have hMid :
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
    rw [← hFr₁]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      dsimp only [mulWideArith, runPure, seqs]
      simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte, Operand.eval_slot,
        operand_eval_set_ge ready.aloB, operand_eval_set_ge ready.ahiB,
        operand_eval_set_ge ready.bloB, operand_eval_set_ge ready.bhiB, hIn.alo, hIn.ahi, hIn.blo,
        hIn.bhi]
      try rfl
  obtain ⟨hAhi, hBhi, hMidR⟩ := hMid
  obtain ⟨hR0, hR1, hMidR2⟩ := hMidR
  obtain ⟨hR5, hR7, hMidC⟩ := hMidR2
  obtain ⟨hR9, hR10⟩ := hMidC
  rcases by simpa [Scalar.size] using checked_mul_apply h with ⟨lt, hRes⟩ | ⟨ge, hRes⟩
  · have hLimbs := limbs_of_pair64 (pair64_mul a b) (BitVec.ofNat_mul_ofNat c.x c.y).symm lt
    refine .inl ⟨c.x * c.y, hRes, lt, ?_, ?_, ?_⟩
    · dsimp only [mulWideFlag, runPure, seqs]
      simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte, Operand.eval_slot,
        Operand.eval_imm, operand_eval_set_ge ready.bhiB, hAhi, hBhi, hR5, hR7, hR9, hR10]
      exact hOv.2 lt
    · dsimp only [mulWideFlag, runPure, seqs]
      simp (disch := omega) only [Frame.set_slots, ite_eq_right, hR0]
      exact hLimbs.1
    · dsimp only [mulWideFlag, runPure, seqs]
      simp (disch := omega) only [Frame.set_slots, ite_eq_right, hR1]
      exact hLimbs.2
  · refine .inr ⟨hRes, ?_⟩
    dsimp only [mulWideFlag, runPure, seqs]
    simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte, Operand.eval_slot,
      Operand.eval_imm, operand_eval_set_ge ready.bhiB, hAhi, hBhi, hR5, hR7, hR9, hR10]
    exact mt hOv.1 (by omega)

/-- Splits `Memory.natBytes n 8` into its low and high 4-byte halves via `natBytes8_eq_lo_hi`. -/
private theorem natBytes_8_split {n : Nat} (hn : n < 2 ^ 64) :
    Memory.natBytes n 8 = Memory.natBytes (n % 2 ^ 32) 4 ++ Memory.natBytes (n / 2 ^ 32) 4 := by
  simpa [lo32_ofNat, hi32_ofNat hn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt (Nat.mod_lt n (by decide : 0 < 2 ^ 32)),
    Nat.mod_eq_of_lt (show n / 2 ^ 32 < 2 ^ 32 by omega)] using
    natBytes8_eq_lo_hi (BitVec.ofNat 64 n)

/-- Statement emitted after a 64-bit checked computation on a 32-bit target to store its 16-byte
`Result` in memory. -/
private def wideTailCode (addr off rlo rhi bad : Nat) : Flat.Stmt :=
  seqs
    [seqs
        [.store .w4 (.slot addr) (off + 0) (.imm 0), .store .w4 (.slot addr) (off + 4) (.imm 0),
          .store .w4 (.slot addr) (off + 8) (.imm 0), .store .w4 (.slot addr) (off + 12) (.imm 0)],
      .ite (.slot bad) (.store .w4 (.slot addr) off (.imm 1))
        (seqs
          [.store .w4 (.slot addr) off (.imm 0),
            seqs
              [.store .w4 (.slot addr) (off + 8 + 0) (.slot rlo),
                .store .w4 (.slot addr) (off + 8 + 4) (.slot rhi)]])]

/-- Context for storing a 64-bit checked `Result` on a 32-bit target. This is data. -/
private structure WideTailCtx where
  /-- Flat execution context -/
  ctx : Flat.Ctx 32
  /-- starting Flat state -/
  fst : Flat.State 32
  /-- path-home map for encoding -/
  homeOf : Path → Option PathHome
  /-- expected Core `Result` value -/
  res : Val
  /-- low 32-bit result slot -/
  rlo : Nat
  /-- high 32-bit result slot -/
  rhi : Nat
  /-- overflow flag slot -/
  bad : Nat
  /-- destination base slot -/
  addr : Nat
  /-- destination offset -/
  off : Nat

/-- Zero-initializing the four 4-byte words of a wide `Result` writes sixteen zero bytes. -/
private theorem checked_tail_wide_zero {t : WideTailCtx} (hSpan : DestSpan t.fst t.addr t.off 16) :
    Reaches t.ctx
      (seqs
        [.store .w4 (.slot t.addr) (t.off + 0) (.imm 0),
          .store .w4 (.slot t.addr) (t.off + 4) (.imm 0),
          .store .w4 (.slot t.addr) (t.off + 8) (.imm 0),
          .store .w4 (.slot t.addr) (t.off + 12) (.imm 0)])
      t.fst
      { t.fst with
        mem :=
          t.fst.mem.writeBytes ((t.fst.frame.slots t.addr).toNat + t.off)
            (Memory.natBytes 0 4 ++ Memory.natBytes 0 4 ++ Memory.natBytes 0 4 ++
              Memory.natBytes 0 4) } := by
  let m : MemStoreCtx := ⟨32, t.ctx, t.fst, t.addr, t.off, 16⟩
  have step :=
    fun (o : Nat) {st : Flat.State 32} (hSame : SameFrameRegions t.fst st) (hb : o + 4 ≤ 16) =>
    checked_mem_store (m := m) (st := st) (s := ⟨.w4, o, .imm 0⟩) hSpan hSame hb
  have z :=
    Reaches.seqs_cons (step 0 ⟨rfl, rfl⟩ (by decide))
      (Reaches.seqs_cons (step 4 ⟨rfl, by simp [Memory.writeNat, Memory.writeBytes]⟩ (by decide))
        (Reaches.seqs_cons (ss := [_])
          (step 8 ⟨rfl, by simp [Memory.writeNat, Memory.writeBytes]⟩ (by decide))
          (step 12 ⟨rfl, by simp [Memory.writeNat, Memory.writeBytes]⟩ (by decide))))
  simp only [Operand.eval_imm, BitVec.toNat_ofNat, Nat.zero_mod, Flat.Width.bytes, Nat.add_zero,
    Memory.writeNat] at z
  simpa [← writeBytes_append, Memory.natBytes_length] using z

/-- Completes `checked_tail_wide` in the non-overflow (`ok`) branch. -/
private theorem checked_tail_wide_ok {t : WideTailCtx} {n : Nat}
    (hSpan : DestSpan t.fst t.addr t.off 16)
    (hOk : ComputedWideOk t.rlo t.rhi t.bad t.fst t.res n) :
    ∃ enc,
      Ty.encodeIn .w32 t.homeOf (.result .unit .u64) t.res = some enc ∧
        Reaches t.ctx (wideTailCode t.addr t.off t.rlo t.rhi t.bad) t.fst
          { t.fst with
            mem := t.fst.mem.writeBytes ((t.fst.frame.slots t.addr).toNat + t.off) enc } := by
  have hRes := hOk.resEq
  have nlt := hOk.lt64
  have badZero := hOk.badZero
  have loWord := hOk.loEq
  have hiWord := hOk.hiEq
  have zero4 : Memory.natBytes 0 4 = Layout.zeros 4 := by decide
  have hEnc :
    Ty.encodeIn .w32 t.homeOf (.result .unit .u64) t.res =
      some (Memory.natBytes 0 4 ++ Layout.zeros 4 ++ Memory.natBytes n 8) := by
    rw [hRes]
    simp [Ty.encodeIn, Ty.encode, nlt, Scalar.size, TyList.encodeAtIn, Layout.enumBytes,
      Memory.natBytes_length, Layout.zeros, Width.bytes, Width.w32, Scalar.bytes]
    rfl
  refine ⟨_, hEnc, ?_⟩
  let m : MemStoreCtx := ⟨32, t.ctx, t.fst, t.addr, t.off, 16⟩
  let z16 :=
    Memory.natBytes 0 4 ++ Memory.natBytes 0 4 ++ Memory.natBytes 0 4 ++ Memory.natBytes 0 4
  have t0 :=
    checked_overlay_store (m := m) (s := ⟨.w4, 0, .imm 0⟩) (buf := z16) hSpan
      (show z16.length = 16 by decide) (show 0 + Flat.Width.w4.bytes ≤ 16 by decide)
  dsimp only [m] at t0
  have hZ0 :
    Bytes.overlay z16 0
        (Memory.natBytes ((Flat.Operand.imm 0).eval t.fst.frame).toNat Flat.Width.w4.bytes) =
      z16 := by
    simp only [Operand.eval_imm, BitVec.toNat_ofNat, Nat.zero_mod, Flat.Width.bytes]
    decide
  rw [hZ0] at t0
  have t1 :=
    checked_overlay_store (m := m) (s := ⟨.w4, 8, .slot t.rlo⟩) (buf := z16) hSpan
      (show z16.length = 16 by decide) (show 8 + Flat.Width.w4.bytes ≤ 16 by decide)
  dsimp only [m] at t1
  have t2 :=
    checked_overlay_store (m := m) (s := ⟨.w4, 12, .slot t.rhi⟩) (buf :=
      Bytes.overlay z16 8
        (Memory.natBytes ((Flat.Operand.slot t.rlo).eval t.fst.frame).toNat Flat.Width.w4.bytes))
      hSpan (by simp [m, Bytes.overlay, z16, Memory.natBytes_length, Flat.Width.bytes])
      (show 12 + Flat.Width.w4.bytes ≤ 16 by decide)
  dsimp only [m] at t2
  have tRun :=
    Reaches.seqs_cons (ss := [_]) (checked_tail_wide_zero (t := t) hSpan)
      (Reaches.ite_false (cond := .slot t.bad) (a := .store .w4 (.slot t.addr) t.off (.imm 1))
        (by simpa using badZero)
        (Reaches.seqs_cons (ss := [_]) (by simpa only [Nat.add_zero] using t0)
          (Reaches.seqs_cons (ss := [_]) (by simpa only [Nat.add_zero] using t1)
            (by simpa only [seqs, Nat.add_assoc] using t2))))
  rw [natBytes_8_split nlt]
  simpa [wideTailCode, seqs, Bytes.overlay, z16, zero4, Layout.zeros, Flat.Width.bytes,
    Flat.Operand.eval, loWord, hiWord, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show n % 2 ^ 32 < 2 ^ 32 from Nat.mod_lt _ (by decide)),
    Nat.mod_eq_of_lt (show n / 2 ^ 32 < 2 ^ 32 by omega), Memory.natBytes_length, List.drop_append,
    List.take_append,
    List.drop_of_length_le
        (by simp [Memory.natBytes_length] : 8 ≥ (Memory.natBytes (n % 2 ^ 32) 4).length),
    List.append_assoc] using tRun

/-- Writes the 16-byte `Result` encoding after a 64-bit checked operation on a 32-bit target. -/
private theorem checked_tail_wide {t : WideTailCtx} (hSpan : DestSpan t.fst t.addr t.off 16)
    (hResult :
      (∃ n, ComputedWideOk t.rlo t.rhi t.bad t.fst t.res n) ∨
        (t.res = .err .unit ∧ t.fst.frame.slots t.bad ≠ 0)) :
    ∃ enc,
      Ty.encodeIn .w32 t.homeOf (.result .unit .u64) t.res = some enc ∧
        Reaches t.ctx (wideTailCode t.addr t.off t.rlo t.rhi t.bad) t.fst
          { t.fst with
            mem := t.fst.mem.writeBytes ((t.fst.frame.slots t.addr).toNat + t.off) enc } := by
  rcases hResult with ⟨n, hOk⟩ | ⟨hRes, badNe⟩
  · exact checked_tail_wide_ok hSpan hOk
  · refine ⟨Memory.natBytes 1 4 ++ Layout.zeros 12, ?_, ?_⟩
    · rw [hRes]
      simp [Ty.encodeIn, TyList.encodeAtIn, Layout.enumBytes, Memory.natBytes, Layout.zeros,
        Width.bytes, Width.w32]
      rfl
    · have hZ4 : Memory.natBytes 0 4 = [0, 0, 0, 0] := by decide
      let m : MemStoreCtx := ⟨32, t.ctx, t.fst, t.addr, t.off, 16⟩
      let e : ErrTailCtx :=
        ⟨m, t.bad, .w4,
          seqs
            [.store .w4 (.slot t.addr) (t.off + 0) (.imm 0),
              .store .w4 (.slot t.addr) (t.off + 4) (.imm 0),
              .store .w4 (.slot t.addr) (t.off + 8) (.imm 0),
              .store .w4 (.slot t.addr) (t.off + 12) (.imm 0)],
          seqs
            [.store .w4 (.slot t.addr) t.off (.imm 0),
              seqs
                [.store .w4 (.slot t.addr) (t.off + 8 + 0) (.slot t.rlo),
                  .store .w4 (.slot t.addr) (t.off + 8 + 4) (.slot t.rhi)]],
          Memory.natBytes 0 4 ++ Memory.natBytes 0 4 ++ Memory.natBytes 0 4 ++ Memory.natBytes 0 4⟩
      have hEBounds : ErrTailBounds e :=
        ⟨by
          dsimp only [e, m]
          decide, by
          dsimp only [e, m]
          decide⟩
      simpa [e, m, wideTailCode, seqs, Bytes.overlay, hZ4, Layout.zeros, Flat.Width.bytes,
        Flat.Operand.eval, List.drop_append, List.append_assoc] using
        checked_tail_err (e := e) hSpan (checked_tail_wide_zero (t := t) hSpan) hEBounds badNe

/-! ## Shared memory-store finisher and `checked_sim` -/

/-- Parameters for finishing a checked operation that writes its `Result` to destination memory.
This is data. -/
private structure CheckedMemCtx (width : Width) where
  /-- shared expression simulation context -/
  base : ExpSimCtx width
  /-- checked Core expression -/
  exp : Exp
  /-- Flat state after operand evaluation -/
  fst₂ : Flat.State width.bits
  /-- Flat state after arithmetic computation -/
  fst₃ : Flat.State width.bits
  /-- allocator state after operand evaluation -/
  mid : Alloc
  /-- operand scalar type -/
  ty : Scalar
  /-- expected Core `Result` value -/
  res : Val
  /-- destination base slot -/
  addr : Nat
  /-- destination byte offset -/
  off : Nat
  /-- total `Result` byte size -/
  size : Nat
  /-- arithmetic computation statement -/
  compCode : Flat.Stmt
  /-- `Result` memory-tail statement -/
  tailCode : Flat.Stmt
  /-- full statement after the leading `.tick 1` -/
  rest : Flat.Stmt

/-- Shared plan for finishing a checked operation that writes its `Result` to destination memory.
Proof-only evidence. -/
private structure CheckedMemPlan {width : Width} (c : CheckedMemCtx width) : Prop where
  /-- pre-state invariant for the expression -/
  before : Before c.base.run c.base.low c.base.chk c.exp c.base.state c.base.flatState
  /-- checked type is `Result () c.ty` -/
  chkTy : c.base.chk.ty = some (.result .unit (.scalar c.ty))
  /-- destination is `.mem c.addr c.off` -/
  destEq : c.base.low.dest = .mem c.addr c.off
  /-- full lowered code is `.seq (.tick 1) c.rest` -/
  codeEq : c.base.low.code = .seq (.tick 1) c.rest
  /-- `Result () c.ty` occupies `c.size` bytes -/
  sizeEq : Ty.size width (.result .unit (.scalar c.ty)) = c.size
  /-- `c.size` is positive -/
  sizePos : 0 < c.size
  /-- operand evaluation touches only temporaries above `c.base.low.before` -/
  fresh :
    OnlyFresh c.base.low.before { c.base.flatState with cost := c.base.flatState.cost + 1 } c.fst₂
  /-- allocator grew across operand evaluation -/
  grows₁ : Alloc.Grows c.base.low.before c.mid
  /-- allocator grew across computation and tail -/
  grows₂ : Alloc.Grows c.mid c.base.low.after
  /-- prepends operand evaluation to the computation and tail -/
  reachSeq :
    ∀ fst',
      Reaches c.base.run.flat (c.compCode.seq c.tailCode) c.fst₂ fst' →
        Reaches c.base.run.flat c.rest { c.base.flatState with cost := c.base.flatState.cost + 1 }
          fst'
  /-- computation statement reaches `c.fst₃` -/
  compReach : Reaches c.base.run.flat c.compCode c.fst₂ c.fst₃
  /-- computation preserves everything outside `Footprint.fresh c.mid.nextSlot` -/
  compFrame : FramePreserved (Footprint.fresh c.mid.nextSlot) 0 c.fst₂ c.fst₃
  /-- tail statement writes the `Result` encoding once the destination span is valid -/
  tail :
    DestSpan c.fst₃ c.addr c.off c.size →
      ∃ enc,
        Ty.encodeIn width (homeIn c.base.run c.base.low.scope) (.result .unit (.scalar c.ty))
              c.res =
            some enc ∧
          Reaches c.base.run.flat c.tailCode c.fst₃
            { c.fst₃ with
              mem := c.fst₃.mem.writeBytes ((c.fst₃.frame.slots c.addr).toNat + c.off) enc }

/-- Finishes both narrow and wide checked arithmetic memory destinations via one shared
`Before.stores` proof. -/
private theorem CheckedMemPlan.finish {width : Width} {c : CheckedMemCtx width}
    (p : CheckedMemPlan c) :
    ∃ fuel,
      Finish c.base.run c.base.low.scope c.base.low.before c.base.chk.ty c.base.low.dest
        c.base.flatState ⟨.normal c.res, c.base.state.tick⟩
        (Flat.exec c.base.run.flat fuel c.base.low.code c.base.flatState) := by
  have start := p.before.start p.chkTy
  have hDest := start.dest
  rw [p.destEq] at hDest
  have addrBelow : c.addr < c.mid.nextSlot :=
    Nat.lt_of_lt_of_le (hDest.reads c.addr (by simp [destReads])) p.grows₁.slots
  rw [p.codeEq]
  refine p.before.stores (v := c.res) p.chkTy p.fresh ⟨p.grows₁, p.grows₂⟩ (by simp) fun ready => ?_
  rw [p.destEq] at ready ⊢
  obtain ⟨fits, writable⟩ :=
    DestOk.room ready
      (by
        rw [p.sizeEq]
        exact p.sizePos)
  rw [p.sizeEq] at fits writable
  have addrSame := p.compFrame.slots c.addr (Nat.not_le.2 addrBelow)
  have memSame := p.compFrame.mem rfl
  obtain ⟨enc, encOk, tail⟩ := p.tail ⟨by rwa [addrSame], by rwa [addrSame, memSame]⟩
  have eff :
    effectiveAddr (c.fst₂.frame.slots c.addr) c.off = (c.fst₂.frame.slots c.addr).toNat + c.off :=
    effectiveAddr_ofNat
      (by
        have := p.sizePos
        omega)
      rfl
  exact
    ⟨{ c.fst₃ with mem := c.fst₃.mem.writeBytes ((c.fst₃.frame.slots c.addr).toNat + c.off) enc },
      p.reachSeq _ (p.compReach.seq tail), enc, encOk, fun j hj =>
      p.compFrame.slots j (Nat.not_le.2 hj), p.compFrame.dataAddr, by
      simp only [eff, addrSame, memSame], p.compFrame.world, by simpa using p.compFrame.cost⟩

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

/-- Parameters for finishing a checked operation whose destination is `.none`. This is data. -/
private structure CheckedNoneCtx (width : Width) where
  /-- shared expression simulation context -/
  base : ExpSimCtx width
  /-- checked Core expression -/
  exp : Exp
  /-- Flat state after operand evaluation -/
  fst₂ : Flat.State width.bits
  /-- allocator state after operand evaluation -/
  mid : Alloc
  /-- operand scalar type -/
  ty : Scalar
  /-- expected Core `Result` value -/
  res : Val
  /-- left operand statement -/
  c₁ : Flat.Stmt
  /-- right operand statement -/
  c₂ : Flat.Stmt

/-- Plan for finishing a checked operation whose destination is `.none`. This is proof-only
evidence. -/
private structure CheckedNonePlan {width : Width} (c : CheckedNoneCtx width) : Prop where
  /-- pre-state invariant for the expression -/
  before : Before c.base.run c.base.low c.base.chk c.exp c.base.state c.base.flatState
  /-- checked type is `Result () c.ty` -/
  chkTy : c.base.chk.ty = some (.result .unit (.scalar c.ty))
  /-- destination is `.none` -/
  destNone : c.base.low.dest = .none
  /-- lowered statement sequences tick and both operands -/
  codeEq : c.base.low.code = seqs [.tick 1, c.c₁, c.c₂]
  /-- allocator state after operands equals `c.base.low.after` -/
  midEq : c.mid = c.base.low.after
  /-- operand evaluation touches only temporaries -/
  fresh :
    OnlyFresh c.base.low.before { c.base.flatState with cost := c.base.flatState.cost + 1 } c.fst₂
  /-- allocator grew across operand evaluation -/
  grows : Alloc.Grows c.base.low.before c.mid
  /-- both operand statements reach `c.fst₂` -/
  reach :
    Reaches c.base.run.flat (.seq c.c₁ c.c₂)
      { c.base.flatState with cost := c.base.flatState.cost + 1 } c.fst₂

/-- Finishes a checked operation whose destination is `.none` after operand evaluation. -/
private theorem checked_sim_none {width : Width} {c : CheckedNoneCtx width}
    (p : CheckedNonePlan c) :
    ∃ fuel,
      Finish c.base.run c.base.low.scope c.base.low.before c.base.chk.ty c.base.low.dest
        c.base.flatState ⟨.normal c.res, c.base.state.tick⟩
        (Flat.exec c.base.run.flat fuel c.base.low.code c.base.flatState) := by
  have hRes :=
    p.before.stores (v := c.res) p.chkTy p.fresh
      ⟨p.grows, by
        rw [← p.midEq]
        exact .refl _⟩
      (by simp) fun _ => by
      rw [p.destNone]
      exact ⟨c.fst₂, p.reach, OnlyFresh.refl c.mid c.fst₂⟩
  simpa [Outcome.value, p.codeEq, seqs] using hRes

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

/-- Dispatches a wide checked arithmetic operator into `Reaches` and `ComputedWide`. -/
private theorem compute_checked_wide {c : ComputeWideCtx} {op : CheckedOp}
    (ready : ComputeReadyWide c) (h : CheckedOp.apply .w32 op .u64 c.x c.y = some c.res) :
    ∃ fst',
      Reaches c.ctx
          (match op with
          | .add =>
            seqs
              [.bin c.r .add c.alo c.blo, .bin (c.r + 3) .ult (.slot c.r) c.alo,
                .bin (c.r + 4) .add c.ahi c.bhi, .bin (c.r + 5) .ult (.slot (c.r + 4)) c.ahi,
                .bin (c.r + 1) .add (.slot (c.r + 4)) (.slot (c.r + 3)),
                .bin (c.r + 6) .ult (.slot (c.r + 1)) (.slot (c.r + 4)),
                .bin (c.r + 2) .bor (.slot (c.r + 5)) (.slot (c.r + 6))]
          | .sub =>
            seqs
              [.bin (c.r + 3) .ult c.alo c.blo, .bin c.r .sub c.alo c.blo,
                .bin (c.r + 1) .sub c.ahi c.bhi,
                .bin (c.r + 1) .sub (.slot (c.r + 1)) (.slot (c.r + 3)),
                .bin (c.r + 4) .ult c.ahi c.bhi, .bin (c.r + 5) .eq c.ahi c.bhi,
                .bin (c.r + 6) .band (.slot (c.r + 5)) (.slot (c.r + 3)),
                .bin (c.r + 2) .bor (.slot (c.r + 4)) (.slot (c.r + 6))]
          | .mul => seqs (mulWideArith c.r c.alo c.ahi c.blo c.bhi ++ mulWideFlag c.r c.ahi c.bhi))
          c.fst fst' ∧
        ComputedWide c.r (c.r + 1) (c.r + 2) c.fst fst' c.res := by
  cases op with
  | add => exact compute_add_wide ready h
  | sub => exact compute_sub_wide ready h
  | mul => exact compute_mul_wide ready h

/-- Unpacks the wide `lowerChecked` memory branch and finishes via `CheckedMemPlan.finish`. -/
private theorem checked_sim_wide_mem {c : CheckedSimCtx .w32} {addr off : Nat} (h : CheckedSimOk c)
    (hTy : c.ty = .u64) (hDest : c.base.low.dest = .mem addr off) :
    ∃ fuel,
      Finish c.base.run c.base.low.scope c.base.low.before c.base.chk.ty c.base.low.dest
        c.base.flatState ⟨.normal c.res, c.base.state.tick⟩
        (Flat.exec c.base.run.flat fuel c.base.low.code c.base.flatState) := by
  have hWideS : c.base.low.scope.width.bytes < Scalar.bytes c.base.low.scope.width c.ty := by
    rw [h.before.inv.scopeWidth, hTy]
    decide
  have lowered := h.before.lowered
  simp only [lowerExp_checked, lowerChecked, hWideS, ↓reduceIte, hDest] at lowered
  obtain ⟨r1, step1⟩ := BindStep.of_bind lowered
  obtain ⟨r2, step2⟩ := BindStep.of_bind step1.next
  let p : WideAtomPair :=
    ⟨c.lhs, c.rhs, .u64, c.lhsVal, c.rhsVal, r1.val.1, r1.val.2.1, r1.val.2.2, r1.mid, r2.val.1,
      r2.val.2.1, r2.val.2.2, r2.mid⟩
  obtain ⟨fst₂, ops⟩ :=
    evalWidePair (c :=
      ⟨c.base.run, c.base.low.scope, c.base.low.before, c.base.state.tick,
        { c.base.flatState with cost := c.base.flatState.cost + 1 }⟩)
      (p := p) (h.before.start h.chkTy).inv
      ⟨step1.first, step2.first, by simpa [p, hTy, State.tick] using h.lhsEval, by
        simpa [p, hTy, State.tick] using h.rhsEval, .inl rfl⟩
  have hApplied : c.op.apply .w32 .u64 c.lhsVal c.rhsVal = some c.res := by
    simpa [hTy] using h.applied
  have hReady :
    ComputeReadyWide
      ⟨c.base.run.flat, fst₂, p.alo, p.ahi, p.blo, p.bhi, c.lhsVal, c.rhsVal, p.afterRhs.nextSlot,
        c.res⟩ :=
    ⟨ops.lhsLo, ops.lhsHi, ops.rhsLo, ops.rhsHi, ops.aloBelow, ops.ahiBelow, ops.bloBelow,
      ops.bhiBelow, ops.lhsLt64, ops.rhsLt64⟩
  have hRest := step2.next
  rw [hTy] at hRest
  simp only [h.before.inv.scopeWidth, memDest, freshSlot_bind_eq, pure_bind_eq, result_size_wide,
    result_payload_wide, zeroBytes, show Width.w32.bytes = 4 by decide,
    show 16 ≤ unrollLimit by decide, ↓reduceIte,
    show pieces 4 16 = [(0, .w4), (4, .w4), (8, .w4), (12, .w4)] by decide, copy] at hRest
  cases hOp : c.op <;> simp only [hOp, freshSlot_bind_eq, pure_bind_eq] at hRest hApplied
  all_goals
    obtain ⟨rTag, sTag⟩ := BindStep.of_bind hRest
    obtain ⟨hTagEq, hTagA⟩ := accessOf_four_ok sTag.first
    obtain ⟨rCp, sCp⟩ := BindStep.of_bind sTag.next
    obtain ⟨rAcc, sAcc⟩ := BindStep.of_bind sCp.first
    obtain ⟨hAccEq, hAccA⟩ := accessOf_four_ok sAcc.first
    obtain ⟨hCpCode, hCpAfter⟩ := M.pure_ok.1 sAcc.next
    obtain ⟨hFullCode, hFullAfter⟩ := M.pure_ok.1 sCp.next
    obtain ⟨fst₃, compReach, computed⟩ := compute_checked_wide hReady hApplied
    simp only [mulWideArith, mulWideFlag, Nat.add_assoc] at compReach hFullCode hCpCode
    exact
      CheckedMemPlan.finish (c :=
        ⟨c.base, .checked c.op c.ty c.lhs c.rhs, fst₂, fst₃, p.afterRhs, .u64, c.res, addr, off, 16,
          _,
          wideTailCode addr off p.afterRhs.nextSlot (p.afterRhs.nextSlot + 1)
            (p.afterRhs.nextSlot + 2),
          _⟩)
        ⟨h.before, by simpa [hTy] using h.chkTy, hDest, by
          simpa [← hCpCode, hTagEq, hAccEq, wideTailCode, seqs, Nat.add_assoc] using hFullCode.symm,
          result_size_wide, show 0 < 16 by decide, ops.fresh, ops.growsLhs.trans ops.growsRhs, by
          simpa [← hFullAfter, ← hCpAfter, hAccA, hTagA, Nat.add_assoc] using
            checked_slot_grow (m₂ := p.afterRhs),
          fun _ hr => by simpa [wideTailCode, seqs] using ops.reach _ _ hr, compReach,
          computed.frame, fun hSpan =>
          checked_tail_wide (t :=
            ⟨c.base.run.flat, fst₃, homeIn c.base.run c.base.low.scope, c.res, p.afterRhs.nextSlot,
              p.afterRhs.nextSlot + 1, p.afterRhs.nextSlot + 2, addr, off⟩)
            hSpan computed.outcome⟩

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
  | none
  | slot _
  | pair _
  | wide _ _ =>
    have lowered := h.before.lowered
    simp only [lowerExp_checked, lowerChecked, h.before.inv.scopeWidth, hTy,
      show Width.w32.bytes < Scalar.bytes .w32 .u64 by decide, ↓reduceIte, hd] at lowered
    obtain ⟨r1, step1⟩ := BindStep.of_bind lowered
    obtain ⟨r2, step2⟩ := BindStep.of_bind step1.next
    have hRest := step2.next
    first
    | simp [memDest, M.bind_ok] at hRest
    | ( let p : WideAtomPair :=
          ⟨c.lhs, c.rhs, .u64, c.lhsVal, c.rhsVal, r1.val.1, r1.val.2.1, r1.val.2.2, r1.mid,
            r2.val.1, r2.val.2.1, r2.val.2.2, r2.mid⟩
        obtain ⟨fst₂, ops⟩ :=
          evalWidePair (c :=
            ⟨c.base.run, c.base.low.scope, c.base.low.before, c.base.state.tick,
              { c.base.flatState with cost := c.base.flatState.cost + 1 }⟩)
            (p := p) (h.before.start h.chkTy).inv
            ⟨step1.first, step2.first, by simpa [p, hTy, State.tick] using h.lhsEval, by
              simpa [p, hTy, State.tick] using h.rhsEval, .inl rfl⟩
        obtain ⟨hCode, hAfter⟩ := M.pure_ok.1 hRest
        rw [← hd]
        exact
          checked_sim_none (c :=
            ⟨c.base, .checked c.op c.ty c.lhs c.rhs, fst₂, p.afterRhs, .u64, c.res, p.lhsCode,
              p.rhsCode⟩)
            ⟨h.before, by simpa [hTy] using h.chkTy, hd, hCode.symm, hAfter, ops.fresh,
              ops.growsLhs.trans ops.growsRhs, ops.reachPair⟩)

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

/-- Lowered narrow operand pair and post-evaluation state for `narrow_computeReady`. This is data. -/
private structure NarrowOpsLow (width : Width) where
  /-- left operand statement -/
  c₁ : Flat.Stmt
  /-- right operand statement -/
  c₂ : Flat.Stmt
  /-- left lowered operand -/
  op₁ : Flat.Operand
  /-- right lowered operand -/
  op₂ : Flat.Operand
  /-- allocator after first operand -/
  m₁ : Alloc
  /-- allocator after second operand -/
  m₂ : Alloc
  /-- Flat state after evaluating both operands -/
  fst₂ : Flat.State width.bits

/-- Lowering and evaluation evidence for `NarrowOpsLow`. This is proof-only evidence. -/
private structure NarrowOpsLow.Ok {width : Width} (c : CheckedSimCtx width)
    (o : NarrowOpsLow width) : Prop where
  /-- first `atomOperand` succeeded -/
  low₁ : atomOperand c.base.low.scope c.lhs c.base.low.before = .ok ((o.c₁, o.op₁), o.m₁)
  /-- second `atomOperand` succeeded -/
  low₂ : atomOperand c.base.low.scope c.rhs o.m₁ = .ok ((o.c₂, o.op₂), o.m₂)
  /-- both operands hold their evaluated scalar words -/
  ops :
    Operands c.base.low.before { c.base.flatState with cost := c.base.flatState.cost + 1 } o.fst₂
      o.op₁ o.op₂ c.ty c.lhsVal c.rhsVal

/-- Builds `ComputeReady` for the narrow memory-destination branch of `checked_sim`. -/
private theorem narrow_computeReady {width : Width} {c : CheckedSimCtx width}
    {o : NarrowOpsLow width} (h : CheckedSimOk c) (hNotWide : ¬(width.bytes < c.ty.bytes width))
    (hOps : o.Ok c) :
    ComputeReady
      ⟨c.base.run.flat, o.fst₂, o.op₁, o.op₂, c.lhsVal, c.rhsVal, o.m₂.nextSlot, c.ty, c.res⟩ := by
  have inv := (h.before.start h.chkTy).inv
  have g₁ := grows_atomOperand c.base.low.scope c.lhs c.base.low.before (o.c₁, o.op₁) o.m₁ hOps.low₁
  have g₂ := grows_atomOperand c.base.low.scope c.rhs o.m₁ (o.c₂, o.op₂) o.m₂ hOps.low₂
  have hc := CheckedOp.hasChecked_of_apply h.applied
  have notI32 : c.ty ≠ .i32 := fun hEq => by simp [hEq, Scalar.hasChecked] at hc
  have hSize : c.ty.size width = 2 ^ width.bits ∨ c.ty.size width ≤ 256 := by
    rcases width.valid with hw | hw <;> cases width <;> simp at hw <;> subst hw <;>
      cases hTy : c.ty <;>
      simp_all [Scalar.hasChecked, Scalar.size, Scalar.bytes, Width.bytes]
  exact
    ⟨by simpa [Scalar.word_of_ne width notI32] using hOps.ops.first, by
      simpa [Scalar.word_of_ne width notI32] using hOps.ops.second, fun m hm =>
      Nat.lt_of_lt_of_le
        (opSlot_below (q :=
          ⟨⟨c.base.run, c.base.low.scope, c.base.low.before, c.base.state.tick,
              { c.base.flatState with cost := c.base.flatState.cost + 1 }⟩,
            o.m₁, c.lhs, o.c₁, o.op₁, c.ty, c.lhsVal⟩)
          inv hOps.low₁ m hm)
        g₂.slots,
      opSlot_below (q :=
        ⟨⟨c.base.run, c.base.low.scope, o.m₁, c.base.state.tick,
            { c.base.flatState with cost := c.base.flatState.cost + 1 }⟩,
          o.m₂, c.rhs, o.c₂, o.op₂, c.ty, c.rhsVal⟩)
        (inv.realloc (inv.allocated.grow g₁)) hOps.low₂,
      inv.atom_lt (Atom.evalScalar_eval h.lhsEval), inv.atom_lt (Atom.evalScalar_eval h.rhsEval),
      hSize⟩

/-- Unpacked result of lowering a narrow scalar word-to-memory `copy`. This is proof-only
evidence. -/
private structure CopyWordMemOk (width : Width) (ty : Scalar) (valSlot addr off : Nat)
    (alloc after : Alloc) (code : Flat.Stmt) (acc : Flat.Width) : Prop where
  /-- allocator state is unchanged -/
  afterEq : after = alloc
  /-- store width matches `ty.bytes width` -/
  accBytes : acc.bytes = ty.bytes width
  /-- lowered statement is a single store -/
  codeEq : code = .store acc (.slot addr) off (.slot valSlot)

/-- Unpacks `copy width (.scalar ty) (.word (.slot valSlot)) (.mem addr off)` into its allocator
preservation, store width, and statement. -/
private theorem copy_scalar_word_mem_ok {width : Width} {ty : Scalar} {valSlot addr off : Nat}
    {alloc after : Alloc} {code : Flat.Stmt}
    (h :
      copy width (.scalar ty) (.word (.slot valSlot)) (.mem addr off) alloc = .ok (code, after)) :
    ∃ acc : Flat.Width, CopyWordMemOk width ty valSlot addr off alloc after code acc := by
  simp only [copy] at h
  obtain ⟨rK, sK⟩ := BindStep.of_bind h
  obtain ⟨hK, hKA⟩ := wordBytes_ok sK.first
  obtain ⟨rAcc, sAcc⟩ := BindStep.of_bind sK.next
  obtain ⟨accBytes, hAccA⟩ := accessOf_ok sAcc.first
  obtain ⟨hCode, hAfter⟩ := M.pure_ok.1 sAcc.next
  exact
    ⟨rAcc.val, by rw [← hAfter, hAccA, hKA], by simpa [hK, Ty.size, Ty.shape] using accBytes,
      hCode.symm⟩

/-- Unpacks the narrow `lowerChecked` memory branch and finishes via `CheckedMemPlan.finish`. -/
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
  obtain ⟨fst₂, hOps⟩ :=
    operands_reach (c :=
      ⟨c.base.run, c.base.low.scope, c.base.low.before, c.base.state.tick,
        { c.base.flatState with cost := c.base.flatState.cost + 1 }⟩)
      (h.before.start h.chkTy).inv (q :=
      ⟨r1.mid, r2.mid, c.ty, c.lhs, c.rhs, r1.val.1, r2.val.1, r1.val.2, r2.val.2, c.lhsVal,
        c.rhsVal⟩)
      ⟨step1.first, step2.first, h.lhsEval, h.rhsEval⟩
  have hReady :=
    narrow_computeReady (o := ⟨r1.val.1, r2.val.1, r1.val.2, r2.val.2, r1.mid, r2.mid, fst₂⟩) h
      hNotWide ⟨step1.first, step2.first, hOps.operands⟩
  have hApplied := h.applied
  have hRest := step2.next
  simp only [memDest, freshSlot_bind_eq, pure_bind_eq, result_size width c.ty hNotWide,
    result_payload width c.ty hNotWide, zeroBytes,
    show 2 * width.bytes ≤ unrollLimit by
        rcases width.valid with hw | hw <;> simp [Width.bytes, hw, unrollLimit],
    ↓reduceIte] at hRest
  cases hOp : c.op <;> simp only [hOp] at hRest hApplied
  case' mul => split at hRest
  all_goals
    simp only [freshSlot_bind_eq, pure_bind_eq] at hRest
    obtain ⟨rTag, sTag⟩ := BindStep.of_bind hRest
    obtain ⟨hTagB, hTagA⟩ := accessOf_word_ok sTag.first
    obtain ⟨rCp, sCp⟩ := BindStep.of_bind sTag.next
    obtain ⟨acc, hCpOk⟩ := copy_scalar_word_mem_ok sCp.first
    obtain ⟨hFullCode, hFullAfter⟩ := M.pure_ok.1 sCp.next
    obtain ⟨fst₃, compReach, computed⟩ := by
      first
      | exact compute_add hReady hApplied
      | exact compute_sub hReady hApplied
      | ( rename_i hfull
          simpa only [hfull, ↓reduceIte] using compute_mul hReady hApplied)
    exact
      CheckedMemPlan.finish (c :=
        ⟨c.base, .checked c.op c.ty c.lhs c.rhs, fst₂, fst₃, r2.mid, c.ty, c.res, addr, off,
          2 * width.bytes, _,
          narrowTailCode width rTag.val acc addr off r2.mid.nextSlot (r2.mid.nextSlot + 1), _⟩)
        ⟨h.before, h.chkTy, hDest, by
          simpa [hCpOk.codeEq, pieces_two_words hTagB, seqs] using hFullCode.symm,
          result_size width c.ty hNotWide, by
          rcases width.valid with hw | hw <;> simp [Width.bytes, hw], hOps.operands.fresh,
          (grows_atomOperand c.base.low.scope c.lhs c.base.low.before r1.val r1.mid
                step1.first).trans
            (grows_atomOperand c.base.low.scope c.rhs r1.mid r2.val r2.mid step2.first),
          by
          simpa [← hFullAfter, hCpOk.afterEq, hTagA, Nat.add_assoc] using
            checked_slot_grow (m₂ := r2.mid),
          fun _ hr => by simpa [narrowTailCode, seqs] using hOps.seqCont _ _ hr, compReach,
          computed.frame, fun hSpan =>
          checked_tail (t :=
            ⟨c.base.run.flat, fst₃, homeIn c.base.run c.base.low.scope, c.ty, c.res,
              r2.mid.nextSlot, r2.mid.nextSlot + 1, addr, off, acc, rTag.val⟩)
            ⟨CheckedOp.hasChecked_of_apply hApplied, hNotWide, hTagB, hCpOk.accBytes⟩ hSpan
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
  | none
  | slot _
  | pair _
  | wide _ _ =>
    have lowered := h.before.lowered
    simp only [lowerExp_checked, lowerChecked, h.before.inv.scopeWidth, hNotWide, ↓reduceIte,
      hd] at lowered
    obtain ⟨r1, step1⟩ := BindStep.of_bind lowered
    obtain ⟨r2, step2⟩ := BindStep.of_bind step1.next
    have hRest := step2.next
    first
    | simp [memDest, M.bind_ok] at hRest
    | ( obtain ⟨fst₂, hOps⟩ :=
          operands_reach (c :=
            ⟨c.base.run, c.base.low.scope, c.base.low.before, c.base.state.tick,
              { c.base.flatState with cost := c.base.flatState.cost + 1 }⟩)
            (h.before.start h.chkTy).inv (q :=
            ⟨r1.mid, r2.mid, c.ty, c.lhs, c.rhs, r1.val.1, r2.val.1, r1.val.2, r2.val.2, c.lhsVal,
              c.rhsVal⟩)
            ⟨step1.first, step2.first, h.lhsEval, h.rhsEval⟩
        obtain ⟨hCode, hAfter⟩ := M.pure_ok.1 hRest
        rw [← hd]
        exact
          checked_sim_none (c :=
            ⟨c.base, .checked c.op c.ty c.lhs c.rhs, fst₂, r2.mid, c.ty, c.res, r1.val.1, r2.val.1⟩)
            ⟨h.before, h.chkTy, hd, hCode.symm, hAfter, hOps.operands.fresh,
              (grows_atomOperand c.base.low.scope c.lhs c.base.low.before r1.val r1.mid
                    step1.first).trans
                (grows_atomOperand c.base.low.scope c.rhs r1.mid r2.val r2.mid step2.first),
              hOps.reach⟩)

/-- A checked operation simulates, by the lemmas about its computation and `checked_tail`. -/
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
