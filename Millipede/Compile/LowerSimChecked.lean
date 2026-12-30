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
pure-block Hoare helpers. `checked_sim` composes operand evaluation (`operands_reach` /
`evalWidePair`), arithmetic, and `CheckedMemPlan.finish` into `ExpSim`.
-/

namespace Millipede.Lower.Sim

open Millipede.Core

section

variable {width : Width} {ctx : Flat.Ctx width.bits} {fst : Flat.State width.bits}
  {a b : Flat.Operand} {x y r bad : Nat} {ty : Scalar} {res : Val}

/-- Evaluates a `freshSlot` bind directly into the continuation from the bumped allocator. -/
private theorem freshSlot_bind_eq {α : Type} {f : Nat → M α} {alloc : Alloc} :
    (freshSlot >>= f) alloc = f alloc.nextSlot { alloc with nextSlot := alloc.nextSlot + 1 } :=
  rfl

/-- Evaluates a `pure` bind directly into its continuation. -/
private theorem pure_bind_eq {α β : Type} {x : α} {f : α → M β} {alloc : Alloc} :
    (pure x >>= f) alloc = f x alloc :=
  rfl

/-- What a checked operation's computation leaves in `r` and `bad`. Proof-only evidence. -/
private def Computed (width : Width) (r bad : Nat) (fst fst' : Flat.State width.bits) (res : Val)
    (ty : Scalar) : Prop :=
  FramePreserved (Footprint.fresh r) 0 fst fst' ∧
    ((∃ n,
        res = .ok (.scalar ty n) ∧
          n < ty.size width ∧
          fst'.frame.slots bad = 0 ∧ fst'.frame.slots r = BitVec.ofNat width.bits n) ∨
      (res = .err .unit ∧ fst'.frame.slots bad ≠ 0))

/-- Unpacks `CheckedOp.apply` for addition or multiplication into overflow and non-overflow cases. -/
private theorem checked_addMul_apply {op : CheckedOp} {v : Nat}
    (hop : (op = .add ∧ v = x + y) ∨ (op = .mul ∧ v = x * y))
    (h : CheckedOp.apply width op ty x y = some res) :
    (v < ty.size width ∧ res = .ok (.scalar ty v)) ∨ (ty.size width ≤ v ∧ res = .err .unit) := by
  rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · simp only [CheckedOp.apply] at h
      split at h
      · simp only [Option.some.injEq] at h
        subst h
        split
        · exact .inl ⟨‹_›, rfl⟩
        · exact .inr ⟨Nat.le_of_not_lt ‹_›, rfl⟩
      · cases h

/-- Unpacks `CheckedOp.apply` for subtraction into non-underflow and underflow cases. -/
private theorem checked_sub_apply (h : CheckedOp.apply width .sub ty x y = some res)
    (hx : x < ty.size width) :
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
private structure ComputeReady (width : Width) (fst : Flat.State width.bits) (a b : Flat.Operand)
    (x y r : Nat) (ty : Scalar) : Prop where
  /-- the first operand's word -/
  lhsEval : a.eval fst.frame = BitVec.ofNat width.bits x
  /-- the second operand's word -/
  rhsEval : b.eval fst.frame = BitVec.ofNat width.bits y
  /-- the first operand's slots lie below `r` -/
  aBelow : ∀ m ∈ operandSlots a, m < r
  /-- the second operand's slots lie below `r` -/
  bBelow : ∀ m ∈ operandSlots b, m < r
  /-- the first number is of the type -/
  lhsLt : x < ty.size width
  /-- the second number is of the type -/
  rhsLt : y < ty.size width
  /-- the type is a whole word or at most a byte -/
  size : ty.size width = 2 ^ width.bits ∨ ty.size width ≤ 256

/-- Word-width validity and operand word bounds derived from `ComputeReady`. -/
private theorem ComputeReady.bounds {width : Width} {fst : Flat.State width.bits}
    {a b : Flat.Operand} {x y r : Nat} {ty : Scalar} (ready : ComputeReady width fst a b x y r ty) :
    width.bits ≠ 0 ∧ 65536 < 2 ^ width.bits ∧ x < 2 ^ width.bits ∧ y < 2 ^ width.bits := by
  have hW : width.bits ≠ 0 ∧ 65536 < 2 ^ width.bits := by
    rcases width.valid with h | h <;> rw [h] <;> decide
  have := ready.lhsLt
  have := ready.rhsLt
  have := ready.size
  omega

/-- A pure statement writing only slots `≥ r` establishes `Reaches` and `Computed`. -/
private theorem computed_of_pure {code : Flat.Stmt} (hPure : isPure code = true)
    (hWrites : ∀ d ∈ pureWrites code, r ≤ d)
    (hPost :
      (∃ n,
          res = .ok (.scalar ty n) ∧
            n < ty.size width ∧
            (runPure fst.frame code).slots bad = 0 ∧
            (runPure fst.frame code).slots r = BitVec.ofNat width.bits n) ∨
        (res = .err .unit ∧ (runPure fst.frame code).slots bad ≠ 0)) :
    ∃ fst', Reaches ctx code fst fst' ∧ Computed width r bad fst fst' res ty :=
  ⟨{ fst with frame := runPure fst.frame code }, Reaches.of_isPure hPure,
    FramePreserved.of_isPure hPure fun d hd => by simpa only [Footprint.fresh] using hWrites d hd,
    hPost⟩

/-- The code of a checked addition leaves the sum and whether it does not fit. -/
private theorem compute_add (ready : ComputeReady width fst a b x y r ty)
    (h : CheckedOp.apply width .add ty x y = some res) :
    ∃ fst',
      Reaches ctx
          (seqs
            [.bin r .add a b,
              if ty.size width - 1 + 1 = 2 ^ width.bits then .bin (r + 1) .ult (.slot r) a
              else .bin (r + 1) .ult (.imm (ty.size width - 1)) (.slot r)])
          fst fst' ∧
        Computed width r (r + 1) fst fst' res ty := by
  obtain ⟨hbits, hgt, hWords⟩ := ready.bounds
  have ⟨hxw, hyw⟩ := hWords
  have hx := ready.lhsLt
  have hy := ready.rhsLt
  have size := ready.size
  split <;>
    · rename_i hBranch
      refine
        computed_of_pure rfl
          (fun d hd => by
            simp only [pureWrites, seqs, List.mem_append, List.mem_singleton] at hd
            omega)
          ?_
      dsimp only [runPure, seqs]
      simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte, Operand.eval_slot,
        Operand.eval_imm, operand_eval_set_ge ready.aBelow, ready.lhsEval, ready.rhsEval,
        Flat.BinOp.eval, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hxw,
        Nat.mod_eq_of_lt hyw]
      rcases checked_addMul_apply (.inl ⟨rfl, rfl⟩) h with ⟨lt, rfl⟩ | ⟨ge, rfl⟩
      · have hMod : (x + y) % 2 ^ width.bits = x + y := Nat.mod_eq_of_lt (by omega)
        refine .inl ⟨x + y, rfl, lt, ?_, BitVec.ofNat_add_ofNat _ _⟩
        simp [hMod, Nat.mod_eq_of_lt (show ty.size width - 1 < 2 ^ width.bits by omega), hbits]
        try omega
      · refine .inr ⟨rfl, ?_⟩
        first
        | ( have hlt_lt : (x + y) % 2 ^ width.bits < x := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              omega
            simp [hlt_lt, hbits])
        | ( simp [Nat.mod_eq_of_lt (show x + y < 2 ^ width.bits by omega),
              Nat.mod_eq_of_lt (show ty.size width - 1 < 2 ^ width.bits by omega), hbits]
            omega)

/-- The code of a checked subtraction leaves the difference and whether it does not fit. -/
private theorem compute_sub (ready : ComputeReady width fst a b x y r ty)
    (h : CheckedOp.apply width .sub ty x y = some res) :
    ∃ fst',
      Reaches ctx (seqs [.bin r .sub a b, .bin (r + 1) .ult a b]) fst fst' ∧
        Computed width r (r + 1) fst fst' res ty := by
  obtain ⟨hbits, hgt, hWords⟩ := ready.bounds
  have ⟨hxw, hyw⟩ := hWords
  have hx := ready.lhsLt
  have hy := ready.rhsLt
  refine
    computed_of_pure rfl
      (fun d hd => by
        simp only [pureWrites, seqs, List.mem_append, List.mem_singleton] at hd
        omega)
      ?_
  dsimp only [runPure, seqs]
  simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte,
    operand_eval_set_ge ready.aBelow, operand_eval_set_ge ready.bBelow, ready.lhsEval,
    ready.rhsEval, Flat.BinOp.eval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hxw, Nat.mod_eq_of_lt hyw]
  rcases checked_sub_apply h hx with ⟨le, lt, rfl⟩ | ⟨lt, rfl⟩
  · refine .inl ⟨x - y, rfl, lt, ?_, ?_⟩
    · simp [hbits]
      omega
    · apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hxw, Nat.mod_eq_of_lt hyw,
        Nat.mod_eq_of_lt (show x - y < 2 ^ width.bits by omega)]
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  · exact .inr ⟨rfl, by simp [hbits, lt]⟩

/-- Full-word branch of `compute_mul` when `ty` occupies a whole machine word. -/
private theorem compute_mul_full (ready : ComputeReady width fst a b x y r ty)
    (hFull : ty.size width - 1 + 1 = 2 ^ width.bits)
    (cases :
      (x * y < ty.size width ∧ res = .ok (.scalar ty (x * y))) ∨
        (ty.size width ≤ x * y ∧ res = .err .unit)) :
    ∃ fst',
      Reaches ctx
          (seqs
            [.bin r .mul a b, .bin (r + 2) .udiv (.slot r) a, .bin (r + 1) .ne (.slot (r + 2)) b,
              .bin (r + 3) .ne a (.imm 0), .bin (r + 1) .band (.slot (r + 1)) (.slot (r + 3))])
          fst fst' ∧
        Computed width r (r + 1) fst fst' res ty := by
  obtain ⟨hbits, hgt, hWords⟩ := ready.bounds
  have ⟨hxw, hyw⟩ := hWords
  have hx := ready.lhsLt
  have hy := ready.rhsLt
  refine
    computed_of_pure rfl
      (fun d hd => by
        simp only [pureWrites, seqs, List.mem_append, List.mem_singleton] at hd
        omega)
      ?_
  dsimp only [runPure, seqs]
  simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte, Operand.eval_slot,
    Operand.eval_imm, operand_eval_set_ge ready.aBelow, operand_eval_set_ge ready.bBelow,
    ready.lhsEval, ready.rhsEval, Flat.BinOp.eval, BitVec.ofNat_mul_ofNat]
  by_cases zero : x = 0
  · subst zero
    simp only [Nat.zero_mul] at *
    rcases cases with ⟨lt, rfl⟩ | ⟨ge, -⟩
    · exact .inl ⟨0, rfl, lt, by simp, rfl⟩
    · omega
  · have hpos : 0 < 2 ^ width.bits := Nat.two_pow_pos width.bits
    have small : x * y % 2 ^ width.bits / x < 2 ^ width.bits :=
      Nat.lt_of_le_of_lt (Nat.div_le_self _ x) (Nat.mod_lt _ hpos)
    have q :
      BitVec.ofNat width.bits (x * y) / BitVec.ofNat width.bits x =
        BitVec.ofNat width.bits (x * y % 2 ^ width.bits / x) :=
      BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt hxw, Nat.mod_eq_of_lt small])
    have hxNe0 : BitVec.ofNat width.bits x ≠ 0 := by
      simpa using mt (ofNat_eq_iff x 0 hxw hpos).1 zero
    simp only [hxNe0, mt (ofNat_eq_iff x 0 hxw hpos).1 zero, ↓reduceIte, q,
      ofNat_eq_iff _ _ small hyw]
    rcases cases with ⟨lt, rfl⟩ | ⟨ge, rfl⟩
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero zero)]
      exact .inl ⟨x * y, rfl, lt, by simp, rfl⟩
    · have le := Nat.div_mul_le_self (x * y % 2 ^ width.bits) x
      have hNe : x * y % 2 ^ width.bits / x ≠ y := fun eq => by
        have := Nat.mod_lt (x * y) hpos
        rw [eq, Nat.mul_comm y x] at le
        omega
      exact .inr ⟨rfl, by simp [hbits, hNe]⟩

/-- The code of a checked multiplication leaves the product and whether it does not fit. -/
private theorem compute_mul (ready : ComputeReady width fst a b x y r ty)
    (h : CheckedOp.apply width .mul ty x y = some res) :
    ∃ fst',
      Reaches ctx
          (if ty.size width - 1 + 1 = 2 ^ width.bits then
            seqs
              [.bin r .mul a b, .bin (r + 2) .udiv (.slot r) a, .bin (r + 1) .ne (.slot (r + 2)) b,
                .bin (r + 3) .ne a (.imm 0), .bin (r + 1) .band (.slot (r + 1)) (.slot (r + 3))]
          else seqs [.bin r .mul a b, .bin (r + 1) .ult (.imm (ty.size width - 1)) (.slot r)])
          fst fst' ∧
        Computed width r (r + 1) fst fst' res ty := by
  obtain ⟨hbits, hgt, _⟩ := ready.bounds
  have hx := ready.lhsLt
  have hy := ready.rhsLt
  have size := ready.size
  split
  · exact compute_mul_full ready ‹_› (checked_addMul_apply (.inr ⟨rfl, rfl⟩) h)
  · have hProdLe := Nat.mul_le_mul (show x ≤ 255 by omega) (show y ≤ 255 by omega)
    refine
      computed_of_pure rfl
        (fun d hd => by
          simp only [pureWrites, seqs, List.mem_append, List.mem_singleton] at hd
          omega)
        ?_
    dsimp only [runPure, seqs]
    simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte, Operand.eval_slot,
      Operand.eval_imm, ready.lhsEval, ready.rhsEval, Flat.BinOp.eval, BitVec.ofNat_mul_ofNat,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show x * y < 2 ^ width.bits by omega),
      Nat.mod_eq_of_lt (show ty.size width - 1 < 2 ^ width.bits by omega)]
    rcases checked_addMul_apply (.inr ⟨rfl, rfl⟩) h with ⟨lt, rfl⟩ | ⟨ge, rfl⟩
    · refine .inl ⟨x * y, rfl, lt, ?_, rfl⟩
      simp [hbits]
      omega
    · refine .inr ⟨rfl, ?_⟩
      simp [hbits]
      omega

end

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

section

variable {w : Nat} {ctx : Flat.Ctx w} {fst st : Flat.State w} {addr off span offset badSlot : Nat}
  {wAcc : Flat.Width} {src : Flat.Operand} {zeroCode okCode : Flat.Stmt} {zBuf : List UInt8}

/-- One aligned store inside a `Result` tail preserving frame and memory regions. -/
private theorem checked_mem_store
    (hSpan :
      (fst.frame.slots addr).toNat + off + span ≤ 2 ^ w ∧
        fst.mem.writable ((fst.frame.slots addr).toNat + off) span = true)
    (frameEq : st.frame = fst.frame) (regionsEq : st.mem.regions = fst.mem.regions)
    (inBounds : offset + wAcc.bytes ≤ span) :
    Reaches ctx (.store wAcc (.slot addr) (off + offset) src) st
      { st with
        mem :=
          st.mem.writeNat ((fst.frame.slots addr).toNat + off + offset) wAcc.bytes
            (src.eval st.frame).toNat } := by
  have hFits := hSpan.1
  have hPos : 0 < wAcc.bytes := by cases wAcc <;> decide
  simpa [Nat.add_assoc] using
    Reaches.store (ctx := ctx) (st := st) (base := .slot addr) (offset := off + offset) (src := src)
      (width := wAcc)
      (effectiveAddr_ofNat (base := (fst.frame.slots addr).toNat) (by omega) (by simp [frameEq]))
      (by
        simpa [Memory.writable, regionsEq, Nat.add_assoc] using
          writable_within hSpan.2 (start := offset) (len := wAcc.bytes) inBounds)

/-- One aligned store overlaying bytes inside an already-written destination buffer of length
`span`. -/
private theorem checked_overlay_store {buf : List UInt8}
    (hSpan :
      (fst.frame.slots addr).toNat + off + span ≤ 2 ^ w ∧
        fst.mem.writable ((fst.frame.slots addr).toNat + off) span = true)
    (hLen : buf.length = span) (inBounds : offset + wAcc.bytes ≤ span) :
    Reaches ctx (.store wAcc (.slot addr) (off + offset) src)
      { fst with mem := fst.mem.writeBytes ((fst.frame.slots addr).toNat + off) buf }
      { fst with
        mem :=
          fst.mem.writeBytes ((fst.frame.slots addr).toNat + off)
            (Bytes.overlay buf offset
              (Memory.natBytes (src.eval fst.frame).toNat wAcc.bytes)) } := by
  have hStore :=
    checked_mem_store (ctx := ctx) hSpan (st :=
      { fst with mem := fst.mem.writeBytes ((fst.frame.slots addr).toNat + off) buf }) (wAcc :=
      wAcc) (offset := offset) (src := src) rfl (by simp [Memory.writeBytes]) inBounds
  simpa only [Memory.writeNat,
    Bytes.writeBytes_overlay fst.mem ((fst.frame.slots addr).toNat + off) offset buf
        (Memory.natBytes (src.eval fst.frame).toNat wAcc.bytes)
        (by simpa [Memory.natBytes_length, hLen] using inBounds)] using
    hStore

/-- Overlaying a list's own prefix at offset 0 leaves it unchanged. -/
private theorem overlay_self_prefix {a b : List UInt8} : Bytes.overlay (a ++ b) 0 a = a ++ b := by
  simp [Bytes.overlay]

/-- Zero-filling followed by the taken overflow branch overlays the tag word `1` at offset 0. -/
private theorem checked_tail_err
    (hSpan :
      (fst.frame.slots addr).toNat + off + span ≤ 2 ^ w ∧
        fst.mem.writable ((fst.frame.slots addr).toNat + off) span = true)
    (hZero :
      Reaches ctx zeroCode fst
        { fst with mem := fst.mem.writeBytes ((fst.frame.slots addr).toNat + off) zBuf })
    (hBounds : zBuf.length = span ∧ wAcc.bytes ≤ span) (badNe : fst.frame.slots badSlot ≠ 0) :
    Reaches ctx
      (seqs [zeroCode, .ite (.slot badSlot) (.store wAcc (.slot addr) off (.imm 1)) okCode]) fst
      { fst with
        mem :=
          fst.mem.writeBytes ((fst.frame.slots addr).toNat + off)
            (Bytes.overlay zBuf 0
              (Memory.natBytes ((Flat.Operand.imm 1).eval fst.frame).toNat wAcc.bytes)) } :=
  Reaches.seqs_cons (ss := [_]) hZero
    (Reaches.ite_true (cond := .slot badSlot) (b := okCode) (by simpa using badNe)
      (by
        simpa only [Nat.add_zero] using
          checked_overlay_store (ctx := ctx) (buf := zBuf) (wAcc := wAcc) (offset := 0) (src :=
            .imm 1) hSpan hBounds.1 (by omega)))

end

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

section

variable {width : Width} {ctx : Flat.Ctx width.bits} {fst : Flat.State width.bits}
  {homeOf : Path → Option PathHome} {ty : Scalar} {res : Val} {valSlot badSlot addr off : Nat}
  {acc tagW : Flat.Width}

/-- Zero-initializing the two tag-sized words of a narrow `Result` writes two zero words. -/
private theorem checked_tail_zero (hTag : tagW.bytes = width.bytes)
    (hSpan :
      (fst.frame.slots addr).toNat + off + 2 * width.bytes ≤ 2 ^ width.bits ∧
        fst.mem.writable ((fst.frame.slots addr).toNat + off) (2 * width.bytes) = true) :
    Reaches ctx
      (seqs
        [.store tagW (.slot addr) (off + 0) (.imm 0),
          .store tagW (.slot addr) (off + width.bytes) (.imm 0)])
      fst
      { fst with
        mem :=
          fst.mem.writeBytes ((fst.frame.slots addr).toNat + off)
            (Memory.natBytes 0 width.bytes ++ Memory.natBytes 0 width.bytes) } := by
  have z :=
    Reaches.seqs_cons (ss := [_])
      (checked_mem_store (ctx := ctx) (wAcc := tagW) (offset := 0) (src := .imm 0) hSpan rfl rfl
        (by omega))
      (checked_mem_store (ctx := ctx) (wAcc := tagW) (offset := width.bytes) (src := .imm 0) hSpan
        rfl (by simp [Memory.writeNat, Memory.writeBytes]) (by omega))
  have app :=
    writeBytes_append fst.mem ((fst.frame.slots addr).toNat + off) (Memory.natBytes 0 width.bytes)
      (Memory.natBytes 0 width.bytes)
  simp only [Memory.natBytes_length] at app
  simpa only [Operand.eval_imm, BitVec.toNat_ofNat, Nat.zero_mod, hTag, Nat.add_zero,
    Memory.writeNat, app] using z

/-- Completes `checked_tail` in the non-overflow (`ok`) branch. -/
private theorem checked_tail_ok {n : Nat}
    (hTy : ty.hasChecked = true ∧ ¬(width.bytes < ty.bytes width))
    (hWidths : tagW.bytes = width.bytes ∧ acc.bytes = ty.bytes width)
    (hSpan :
      (fst.frame.slots addr).toNat + off + 2 * width.bytes ≤ 2 ^ width.bits ∧
        fst.mem.writable ((fst.frame.slots addr).toNat + off) (2 * width.bytes) = true)
    (hOk :
      res = .ok (.scalar ty n) ∧
        n < ty.size width ∧
        fst.frame.slots badSlot = 0 ∧ fst.frame.slots valSlot = BitVec.ofNat width.bits n) :
    ∃ enc,
      Ty.encodeIn width homeOf (.result .unit (.scalar ty)) res = some enc ∧
        Reaches ctx (narrowTailCode width tagW acc addr off valSlot badSlot) fst
          { fst with mem := fst.mem.writeBytes ((fst.frame.slots addr).toNat + off) enc } := by
  obtain ⟨hRes, nlt, hSlots⟩ := hOk
  obtain ⟨badZero, valWord⟩ := hSlots
  have word : ty.bytes width = width.bytes ∨ ty.bytes width = 1 := by
    rcases width.valid with hw | hw <;> cases width <;> simp at hw <;> subst hw <;> cases ty <;>
      simp_all [Scalar.hasChecked, Scalar.bytes, Width.bytes]
  have nSmall : n < 2 ^ width.bits := by
    rcases width.valid with hw | hw <;> cases ty <;>
      simp_all [Scalar.size, Scalar.hasChecked, Scalar.bytes, Width.bytes] <;>
      omega
  have pay := result_payload width ty hTy.2
  have size := result_size width ty hTy.2
  have hEnc :
    Ty.encodeIn width homeOf (.result .unit (.scalar ty)) res =
      some
        (Memory.natBytes 0 width.bytes ++ Memory.natBytes n (ty.bytes width) ++
          Layout.zeros (width.bytes - ty.bytes width)) := by
    rw [hRes]
    rcases width.valid with hw | hw <;>
      simp [Ty.encodeIn, Ty.encode, TyList.encodeAtIn, Layout.enumBytes, nlt, pay,
        show (Layout.enumShape width _).size = 2 * width.bytes from size, Memory.natBytes_length,
        Layout.zeros, Width.bytes, hw]
  have zeroW : Memory.natBytes 0 width.bytes = Layout.zeros width.bytes := by
    rcases width.valid with hw | hw <;> simp [Width.bytes, hw] <;> decide
  refine ⟨_, hEnc, ?_⟩
  let z2w := Memory.natBytes 0 width.bytes ++ Memory.natBytes 0 width.bytes
  have hLenZ : z2w.length = 2 * width.bytes := by
    simp [z2w, Memory.natBytes_length]
    omega
  have t0 :=
    checked_overlay_store (ctx := ctx) (buf := z2w) (wAcc := tagW) (offset := 0) (src := .imm 0)
      hSpan hLenZ (by omega)
  have hZ0 :
    Bytes.overlay z2w 0 (Memory.natBytes ((Flat.Operand.imm 0).eval fst.frame).toNat tagW.bytes) =
      z2w := by
    simpa [z2w, Flat.Operand.eval, hWidths.1] using
      overlay_self_prefix (a := Memory.natBytes 0 width.bytes) (b := Memory.natBytes 0 width.bytes)
  rw [hZ0] at t0
  have t1 :=
    checked_overlay_store (ctx := ctx) (buf := z2w) (wAcc := acc) (offset := width.bytes) (src :=
      .slot valSlot) hSpan hLenZ
      (by
        rcases width.valid with hw | hw <;> rcases word with h | h <;>
          simp [Width.bytes, hw, hWidths.2, h])
  have t :=
    Reaches.seqs_cons (ss := [_]) (checked_tail_zero hWidths.1 hSpan)
      (Reaches.ite_false (cond := .slot badSlot) (a := .store tagW (.slot addr) off (.imm 1))
        (by simpa using badZero)
        (Reaches.seqs_cons (ss := [_]) (by simpa only [Nat.add_zero] using t0)
          (by simpa only [seqs] using t1)))
  simp only [Flat.Operand.eval, valWord, BitVec.toNat_ofNat, Nat.mod_eq_of_lt nSmall,
    hWidths.2] at t
  rcases width.valid with hw | hw <;> rcases word with h | h <;>
    simp only [h, Width.bytes, hw] at t zeroW ⊢ <;>
    simpa [narrowTailCode, seqs, Bytes.overlay, z2w, zeroW, Layout.zeros, Width.bytes, hw,
      Memory.natBytes_length, List.drop_append] using t

/-- The code after a narrow checked operation's computation writes the `Result`'s encoding. -/
private theorem checked_tail (hTy : ty.hasChecked = true ∧ ¬(width.bytes < ty.bytes width))
    (hWidths : tagW.bytes = width.bytes ∧ acc.bytes = ty.bytes width)
    (hSpan :
      (fst.frame.slots addr).toNat + off + 2 * width.bytes ≤ 2 ^ width.bits ∧
        fst.mem.writable ((fst.frame.slots addr).toNat + off) (2 * width.bytes) = true)
    (hResult :
      (∃ n,
          res = .ok (.scalar ty n) ∧
            n < ty.size width ∧
            fst.frame.slots badSlot = 0 ∧ fst.frame.slots valSlot = BitVec.ofNat width.bits n) ∨
        (res = .err .unit ∧ fst.frame.slots badSlot ≠ 0)) :
    ∃ enc,
      Ty.encodeIn width homeOf (.result .unit (.scalar ty)) res = some enc ∧
        Reaches ctx (narrowTailCode width tagW acc addr off valSlot badSlot) fst
          { fst with mem := fst.mem.writeBytes ((fst.frame.slots addr).toNat + off) enc } := by
  rcases hResult with ⟨n, hOk⟩ | ⟨hRes, badNe⟩
  · exact checked_tail_ok hTy hWidths hSpan hOk
  · have pay := result_payload width ty hTy.2
    have size := result_size width ty hTy.2
    refine ⟨Memory.natBytes 1 width.bytes ++ Memory.natBytes 0 width.bytes, ?_, ?_⟩
    · rw [hRes]
      rcases width.valid with hw | hw <;>
        simp [Ty.encodeIn, TyList.encodeAtIn, Layout.enumBytes, pay,
          show (Layout.enumShape width _).size = 2 * width.bytes from size, Memory.natBytes,
          Layout.zeros, Width.bytes, hw, List.map_const']
    · have hOneMod : 1 % 2 ^ width.bits = 1 := by
        rcases width.valid with hw | hw <;> rw [hw] <;> decide
      simpa [narrowTailCode, seqs, Bytes.overlay, Flat.Operand.eval, BitVec.toNat_ofNat, hOneMod,
        hWidths.1, List.drop_append] using
        checked_tail_err (ctx := ctx) (wAcc := tagW) hSpan (checked_tail_zero hWidths.1 hSpan)
          ⟨by
            simp [Memory.natBytes_length]
            omega, by omega⟩
          badNe

end

/-! ## Wide (`u64`) checked operations on 32-bit targets -/

/-- Post-state of a 64-bit checked operation computed in 32-bit slots `rlo`, `rhi`, and `bad`. -/
private def ComputedWide (rlo rhi bad : Nat) (fst fst' : Flat.State 32) (res : Val) : Prop :=
  FramePreserved (Footprint.fresh rlo) 0 fst fst' ∧
    ((∃ n,
        res = .ok (.u64 n) ∧
          n < 2 ^ 64 ∧
          fst'.frame.slots bad = 0 ∧
          fst'.frame.slots rlo = BitVec.ofNat 32 (n % 2 ^ 32) ∧
          fst'.frame.slots rhi = BitVec.ofNat 32 (n / 2 ^ 32)) ∨
      (res = .err .unit ∧ fst'.frame.slots bad ≠ 0))

/-- Input operands and bounds for a 64-bit checked operation on a 32-bit target. Proof-only
evidence. -/
private structure ComputeReadyWide (fst : Flat.State 32) (alo ahi blo bhi : Flat.Operand)
    (x y r : Nat) : Prop where
  /-- low operand of `x` holds `x % 2 ^ 32` -/
  halo : alo.eval fst.frame = BitVec.ofNat 32 (x % 2 ^ 32)
  /-- high operand of `x` holds `x / 2 ^ 32` -/
  hahi : ahi.eval fst.frame = BitVec.ofNat 32 (x / 2 ^ 32)
  /-- low operand of `y` holds `y % 2 ^ 32` -/
  hblo : blo.eval fst.frame = BitVec.ofNat 32 (y % 2 ^ 32)
  /-- high operand of `y` holds `y / 2 ^ 32` -/
  hbhi : bhi.eval fst.frame = BitVec.ofNat 32 (y / 2 ^ 32)
  /-- `alo` reads only slots below `r` -/
  aloB : ∀ m ∈ operandSlots alo, m < r
  /-- `ahi` reads only slots below `r` -/
  ahiB : ∀ m ∈ operandSlots ahi, m < r
  /-- `blo` reads only slots below `r` -/
  bloB : ∀ m ∈ operandSlots blo, m < r
  /-- `bhi` reads only slots below `r` -/
  bhiB : ∀ m ∈ operandSlots bhi, m < r
  /-- `x` fits in `u64` -/
  lhsLt : x < 2 ^ 64
  /-- `y` fits in `u64` -/
  rhsLt : y < 2 ^ 64

/-- Input operands evaluated as `lo32` and `hi32` limbs of the two 64-bit operands. -/
private theorem ComputeReadyWide.limbs {fst : Flat.State 32} {alo ahi blo bhi : Flat.Operand}
    {x y r : Nat} (ready : ComputeReadyWide fst alo ahi blo bhi x y r) :
    alo.eval fst.frame = lo32 (BitVec.ofNat 64 x) ∧
      ahi.eval fst.frame = hi32 (BitVec.ofNat 64 x) ∧
      blo.eval fst.frame = lo32 (BitVec.ofNat 64 y) ∧
      bhi.eval fst.frame = hi32 (BitVec.ofNat 64 y) :=
  ⟨ready.halo.trans (lo32_ofNat _).symm, ready.hahi.trans (hi32_ofNat ready.lhsLt).symm,
    ready.hblo.trans (lo32_ofNat _).symm, ready.hbhi.trans (hi32_ofNat ready.rhsLt).symm⟩

section

variable {ctx : Flat.Ctx 32} {fst : Flat.State 32} {alo ahi blo bhi : Flat.Operand} {x y r : Nat}
  {res : Val}

/-- A pure 32-bit statement writing only slots `≥ r` establishes `Reaches` and `ComputedWide`. -/
private theorem computedWide_of_pure {code : Flat.Stmt} (hPure : isPure code = true)
    (hWrites : ∀ d ∈ pureWrites code, r ≤ d)
    (hPost :
      (∃ n,
          res = .ok (.u64 n) ∧
            n < 2 ^ 64 ∧
            (runPure fst.frame code).slots (r + 2) = 0 ∧
            (runPure fst.frame code).slots r = BitVec.ofNat 32 (n % 2 ^ 32) ∧
            (runPure fst.frame code).slots (r + 1) = BitVec.ofNat 32 (n / 2 ^ 32)) ∨
        (res = .err .unit ∧ (runPure fst.frame code).slots (r + 2) ≠ 0)) :
    ∃ fst', Reaches ctx code fst fst' ∧ ComputedWide r (r + 1) (r + 2) fst fst' res :=
  ⟨{ fst with frame := runPure fst.frame code }, Reaches.of_isPure hPure,
    FramePreserved.of_isPure hPure fun d hd => by simpa only [Footprint.fresh] using hWrites d hd,
    hPost⟩

/-- Evaluates checked 64-bit addition on a 32-bit target into slots `r`, `r + 1`, and `r + 2`. -/
private theorem compute_add_wide (ready : ComputeReadyWide fst alo ahi blo bhi x y r)
    (h : CheckedOp.apply .w32 .add .u64 x y = some res) :
    ∃ fst',
      Reaches ctx
          (seqs
            [.bin r .add alo blo, .bin (r + 3) .ult (.slot r) alo, .bin (r + 4) .add ahi bhi,
              .bin (r + 5) .ult (.slot (r + 4)) ahi,
              .bin (r + 1) .add (.slot (r + 4)) (.slot (r + 3)),
              .bin (r + 6) .ult (.slot (r + 1)) (.slot (r + 4)),
              .bin (r + 2) .bor (.slot (r + 5)) (.slot (r + 6))])
          fst fst' ∧
        ComputedWide r (r + 1) (r + 2) fst fst' res := by
  have hx := ready.lhsLt
  have hy := ready.rhsLt
  have hIn := ready.limbs
  let a := BitVec.ofNat 64 x
  let b := BitVec.ofNat 64 y
  have hOv := add_overflow_iff a b
  simp only [a, b, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hOv
  refine
    computedWide_of_pure rfl
      (fun d hd => by
        simp only [pureWrites, seqs, List.mem_append, List.mem_singleton] at hd
        omega)
      ?_
  dsimp only [runPure, seqs]
  simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte, Operand.eval_slot,
    operand_eval_set_ge ready.aloB, operand_eval_set_ge ready.ahiB, operand_eval_set_ge ready.bhiB,
    hIn.1, hIn.2.1, hIn.2.2.1, hIn.2.2.2]
  rcases checked_addMul_apply (.inl ⟨rfl, rfl⟩) h with ⟨lt, rfl⟩ | ⟨ge, rfl⟩
  · simp only [Scalar.size] at lt
    have hLimbs := limbs_of_pair64 (pair64_add_carry a b) (BitVec.ofNat_add_ofNat x y).symm lt
    exact .inl ⟨x + y, rfl, lt, hOv.2 lt, hLimbs.1, hLimbs.2⟩
  · simp only [Scalar.size] at ge
    exact .inr ⟨rfl, mt hOv.1 (by omega)⟩

/-- Evaluates checked 64-bit subtraction on a 32-bit target into slots `r`, `r + 1`, and `r + 2`. -/
private theorem compute_sub_wide (ready : ComputeReadyWide fst alo ahi blo bhi x y r)
    (h : CheckedOp.apply .w32 .sub .u64 x y = some res) :
    ∃ fst',
      Reaches ctx
          (seqs
            [.bin (r + 3) .ult alo blo, .bin r .sub alo blo, .bin (r + 1) .sub ahi bhi,
              .bin (r + 1) .sub (.slot (r + 1)) (.slot (r + 3)), .bin (r + 4) .ult ahi bhi,
              .bin (r + 5) .eq ahi bhi, .bin (r + 6) .band (.slot (r + 5)) (.slot (r + 3)),
              .bin (r + 2) .bor (.slot (r + 4)) (.slot (r + 6))])
          fst fst' ∧
        ComputedWide r (r + 1) (r + 2) fst fst' res := by
  have hx := ready.lhsLt
  have hy := ready.rhsLt
  have hIn := ready.limbs
  let a := BitVec.ofNat 64 x
  let b := BitVec.ofNat 64 y
  have hUn := sub_underflow_iff a b
  simp only [a, b, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hUn
  refine
    computedWide_of_pure rfl
      (fun d hd => by
        simp only [pureWrites, seqs, List.mem_append, List.mem_singleton] at hd
        omega)
      ?_
  dsimp only [runPure, seqs]
  simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte, Operand.eval_slot,
    operand_eval_set_ge ready.aloB, operand_eval_set_ge ready.ahiB, operand_eval_set_ge ready.bloB,
    operand_eval_set_ge ready.bhiB, hIn.1, hIn.2.1, hIn.2.2.1, hIn.2.2.2]
  rcases checked_sub_apply h (by simpa [Scalar.size] using hx) with ⟨le, lt, rfl⟩ | ⟨lt, rfl⟩
  · simp only [Scalar.size] at lt
    have hSubEq : BitVec.ofNat 64 (x - y) = a - b := by
      apply BitVec.eq_of_toNat_eq
      simp [a, b, BitVec.toNat_sub, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt lt]
      omega
    have hLimbs := limbs_of_pair64 (pair64_sub_borrow a b) hSubEq lt
    exact .inl ⟨x - y, rfl, lt, hUn.2 le, hLimbs.1, hLimbs.2⟩
  · exact .inr ⟨rfl, mt hUn.1 (by omega)⟩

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

/-- Evaluates checked 64-bit multiplication on a 32-bit target into slots `r`, `r + 1`, and
`r + 2`. -/
private theorem compute_mul_wide (ready : ComputeReadyWide fst alo ahi blo bhi x y r)
    (h : CheckedOp.apply .w32 .mul .u64 x y = some res) :
    ∃ fst',
      Reaches ctx (seqs (mulWideArith r alo ahi blo bhi ++ mulWideFlag r ahi bhi)) fst fst' ∧
        ComputedWide r (r + 1) (r + 2) fst fst' res := by
  have hx := ready.lhsLt
  have hy := ready.rhsLt
  have hIn := ready.limbs
  let a := BitVec.ofNat 64 x
  let b := BitVec.ofNat 64 y
  have hOv := mul_overflow_iff a b
  simp only [a, b, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hOv
  refine
    computedWide_of_pure rfl
      (fun d hd => by
        simp only [mulWideArith, mulWideFlag, List.cons_append, List.nil_append, seqs, pureWrites,
          List.mem_cons, List.not_mem_nil, or_false] at hd
        omega)
      ?_
  rw [runPure_seqs_append fst.frame (mulWideArith r alo ahi blo bhi) (mulWideFlag r ahi bhi)
      (by simp [mulWideArith]) (by simp [mulWideFlag])]
  generalize hFr₁ : runPure fst.frame (seqs (mulWideArith r alo ahi blo bhi)) = fr₁
  have hMid :
    ahi.eval fr₁ = hi32 a ∧
      bhi.eval fr₁ = hi32 b ∧
      fr₁.slots r = lo32 a * lo32 b ∧
      fr₁.slots (r + 1) =
        Flat.BinOp.mulhu.eval (lo32 a) (lo32 b) + lo32 a * hi32 b + hi32 a * lo32 b ∧
      fr₁.slots (r + 5) = Flat.BinOp.mulhu.eval (lo32 a) (hi32 b) ∧
      fr₁.slots (r + 7) = Flat.BinOp.mulhu.eval (hi32 a) (lo32 b) ∧
      fr₁.slots (r + 9) = carry32 (Flat.BinOp.mulhu.eval (lo32 a) (lo32 b)) (lo32 a * hi32 b) ∧
      fr₁.slots (r + 10) =
        carry32 (Flat.BinOp.mulhu.eval (lo32 a) (lo32 b) + lo32 a * hi32 b) (hi32 a * lo32 b) := by
    rw [← hFr₁]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      dsimp only [mulWideArith, runPure, seqs]
      simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte, Operand.eval_slot,
        operand_eval_set_ge ready.aloB, operand_eval_set_ge ready.ahiB,
        operand_eval_set_ge ready.bloB, operand_eval_set_ge ready.bhiB, hIn.1, hIn.2.1, hIn.2.2.1,
        hIn.2.2.2]
      try rfl
  obtain ⟨hAhi, hBhi, hMidR⟩ := hMid
  obtain ⟨hR0, hR1, hMidR2⟩ := hMidR
  obtain ⟨hR5, hR7, hMidC⟩ := hMidR2
  obtain ⟨hR9, hR10⟩ := hMidC
  dsimp only [mulWideFlag, runPure, seqs]
  simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte, Operand.eval_slot,
    Operand.eval_imm, operand_eval_set_ge ready.bhiB, hAhi, hBhi, hR0, hR1, hR5, hR7, hR9, hR10]
  rcases by simpa [Scalar.size] using checked_addMul_apply (.inr ⟨rfl, rfl⟩) h with ⟨lt, rfl⟩ |
    ⟨ge, rfl⟩
  · have hLimbs := limbs_of_pair64 (pair64_mul a b) (BitVec.ofNat_mul_ofNat x y).symm lt
    exact .inl ⟨x * y, rfl, lt, hOv.2 lt, hLimbs.1, hLimbs.2⟩
  · exact .inr ⟨rfl, mt hOv.1 (by omega)⟩

end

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

section

variable {ctx : Flat.Ctx 32} {fst : Flat.State 32} {homeOf : Path → Option PathHome} {res : Val}
  {rlo rhi bad addr off : Nat}

/-- Zero-initializing the four 4-byte words of a wide `Result` writes sixteen zero bytes. -/
private theorem checked_tail_wide_zero
    (hSpan :
      (fst.frame.slots addr).toNat + off + 16 ≤ 2 ^ 32 ∧
        fst.mem.writable ((fst.frame.slots addr).toNat + off) 16 = true) :
    Reaches ctx
      (seqs
        [.store .w4 (.slot addr) (off + 0) (.imm 0), .store .w4 (.slot addr) (off + 4) (.imm 0),
          .store .w4 (.slot addr) (off + 8) (.imm 0), .store .w4 (.slot addr) (off + 12) (.imm 0)])
      fst
      { fst with
        mem :=
          fst.mem.writeBytes ((fst.frame.slots addr).toNat + off)
            (Memory.natBytes 0 4 ++ Memory.natBytes 0 4 ++ Memory.natBytes 0 4 ++
              Memory.natBytes 0 4) } := by
  have step :=
    fun (o : Nat) {st : Flat.State 32} (hf : st.frame = fst.frame)
      (hr : st.mem.regions = fst.mem.regions) (hb : o + 4 ≤ 16) =>
    checked_mem_store (ctx := ctx) (st := st) hSpan (offset := o) (wAcc := .w4) (src := .imm 0) hf
      hr hb
  have z :=
    Reaches.seqs_cons (step 0 rfl rfl (by decide))
      (Reaches.seqs_cons (step 4 rfl (by simp [Memory.writeNat, Memory.writeBytes]) (by decide))
        (Reaches.seqs_cons (ss := [_])
          (step 8 rfl (by simp [Memory.writeNat, Memory.writeBytes]) (by decide))
          (step 12 rfl (by simp [Memory.writeNat, Memory.writeBytes]) (by decide))))
  simp only [Operand.eval_imm, BitVec.toNat_ofNat, Nat.zero_mod, Flat.Width.bytes, Nat.add_zero,
    Memory.writeNat] at z
  simpa [← writeBytes_append, Memory.natBytes_length] using z

/-- Completes `checked_tail_wide` in the non-overflow (`ok`) branch. -/
private theorem checked_tail_wide_ok {n : Nat}
    (hSpan :
      (fst.frame.slots addr).toNat + off + 16 ≤ 2 ^ 32 ∧
        fst.mem.writable ((fst.frame.slots addr).toNat + off) 16 = true)
    (hOk :
      res = .ok (.u64 n) ∧
        n < 2 ^ 64 ∧
        fst.frame.slots bad = 0 ∧
        fst.frame.slots rlo = BitVec.ofNat 32 (n % 2 ^ 32) ∧
        fst.frame.slots rhi = BitVec.ofNat 32 (n / 2 ^ 32)) :
    ∃ enc,
      Ty.encodeIn .w32 homeOf (.result .unit .u64) res = some enc ∧
        Reaches ctx (wideTailCode addr off rlo rhi bad) fst
          { fst with mem := fst.mem.writeBytes ((fst.frame.slots addr).toNat + off) enc } := by
  obtain ⟨hRes, nlt, hRest⟩ := hOk
  obtain ⟨badZero, loWord, hiWord⟩ := hRest
  have zero4 : Memory.natBytes 0 4 = Layout.zeros 4 := by decide
  have hEnc :
    Ty.encodeIn .w32 homeOf (.result .unit .u64) res =
      some (Memory.natBytes 0 4 ++ Layout.zeros 4 ++ Memory.natBytes n 8) := by
    rw [hRes]
    simp [Ty.encodeIn, Ty.encode, nlt, Scalar.size, TyList.encodeAtIn, Layout.enumBytes,
      Memory.natBytes_length, Layout.zeros, Width.bytes, Width.w32, Scalar.bytes]
    rfl
  refine ⟨_, hEnc, ?_⟩
  let z16 :=
    Memory.natBytes 0 4 ++ Memory.natBytes 0 4 ++ Memory.natBytes 0 4 ++ Memory.natBytes 0 4
  have t0 :=
    checked_overlay_store (ctx := ctx) (buf := z16) (wAcc := .w4) (offset := 0) (src := .imm 0)
      hSpan (by decide) (by decide)
  have hZ0 :
    Bytes.overlay z16 0
        (Memory.natBytes ((Flat.Operand.imm 0).eval fst.frame).toNat Flat.Width.w4.bytes) =
      z16 := by
    simp only [Operand.eval_imm, BitVec.toNat_ofNat, Nat.zero_mod, Flat.Width.bytes]
    decide
  rw [hZ0] at t0
  have t1 :=
    checked_overlay_store (ctx := ctx) (buf := z16) (wAcc := .w4) (offset := 8) (src := .slot rlo)
      hSpan (by decide) (by decide)
  have t2 :=
    checked_overlay_store (ctx := ctx) (buf :=
      Bytes.overlay z16 8
        (Memory.natBytes ((Flat.Operand.slot rlo).eval fst.frame).toNat Flat.Width.w4.bytes))
      (wAcc := .w4) (offset := 12) (src := .slot rhi) hSpan
      (by simp [Bytes.overlay, z16, Memory.natBytes_length, Flat.Width.bytes]) (by decide)
  have t :=
    Reaches.seqs_cons (ss := [_]) (checked_tail_wide_zero hSpan)
      (Reaches.ite_false (cond := .slot bad) (a := .store .w4 (.slot addr) off (.imm 1))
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
    List.append_assoc] using t

/-- Writes the 16-byte `Result` encoding after a 64-bit checked operation on a 32-bit target. -/
private theorem checked_tail_wide
    (hSpan :
      (fst.frame.slots addr).toNat + off + 16 ≤ 2 ^ 32 ∧
        fst.mem.writable ((fst.frame.slots addr).toNat + off) 16 = true)
    (hResult :
      (∃ n,
          res = .ok (.u64 n) ∧
            n < 2 ^ 64 ∧
            fst.frame.slots bad = 0 ∧
            fst.frame.slots rlo = BitVec.ofNat 32 (n % 2 ^ 32) ∧
            fst.frame.slots rhi = BitVec.ofNat 32 (n / 2 ^ 32)) ∨
        (res = .err .unit ∧ fst.frame.slots bad ≠ 0)) :
    ∃ enc,
      Ty.encodeIn .w32 homeOf (.result .unit .u64) res = some enc ∧
        Reaches ctx (wideTailCode addr off rlo rhi bad) fst
          { fst with mem := fst.mem.writeBytes ((fst.frame.slots addr).toNat + off) enc } := by
  rcases hResult with ⟨n, hOk⟩ | ⟨hRes, badNe⟩
  · exact checked_tail_wide_ok hSpan hOk
  · refine ⟨Memory.natBytes 1 4 ++ Layout.zeros 12, ?_, ?_⟩
    · rw [hRes]
      simp [Ty.encodeIn, TyList.encodeAtIn, Layout.enumBytes, Memory.natBytes, Layout.zeros,
        Width.bytes, Width.w32]
      rfl
    · have hZ4 : Memory.natBytes 0 4 = [0, 0, 0, 0] := by decide
      simpa [wideTailCode, seqs, Bytes.overlay, hZ4, Layout.zeros, Flat.Width.bytes,
        Flat.Operand.eval, List.drop_append, List.append_assoc] using
        checked_tail_err (ctx := ctx) (wAcc := .w4) hSpan (checked_tail_wide_zero hSpan)
          ⟨by decide, by decide⟩ badNe

end

/-! ## Shared memory-store finisher and `checked_sim` -/

/-- Shared plan for finishing a checked operation that writes its `Result` to destination memory.
Proof-only evidence. -/
private structure CheckedMemPlan {width : Width} (run : Run width) (low : Lowered) (chk : Checked)
    (e : Exp) (st : State) (fst fst₂ fst₃ : Flat.State width.bits) (mid : Alloc) (ty : Scalar)
    (res : Val) (addr off size : Nat) (compCode tailCode rest : Flat.Stmt) : Prop where
  /-- pre-state invariant for the expression -/
  before : Before run low chk e st fst
  /-- checked type is `Result () ty` -/
  chkTy : chk.ty = some (.result .unit (.scalar ty))
  /-- destination is `.mem addr off` -/
  destEq : low.dest = .mem addr off
  /-- full lowered code is `.seq (.tick 1) rest` -/
  codeEq : low.code = .seq (.tick 1) rest
  /-- `Result () ty` occupies `size` positive bytes -/
  sizeEq : Ty.size width (.result .unit (.scalar ty)) = size
  /-- `size` is positive -/
  sizePos : 0 < size
  /-- operand evaluation touches only temporaries above `low.before` -/
  fresh : OnlyFresh low.before { fst with cost := fst.cost + 1 } fst₂
  /-- allocator grew across operand evaluation -/
  grows₁ : Alloc.Grows low.before mid
  /-- allocator grew across computation and tail -/
  grows₂ : Alloc.Grows mid low.after
  /-- prepends operand evaluation to the computation and tail -/
  reachSeq :
    ∀ fst',
      Reaches run.flat (compCode.seq tailCode) fst₂ fst' →
        Reaches run.flat rest { fst with cost := fst.cost + 1 } fst'
  /-- computation statement reaches `fst₃` -/
  compReach : Reaches run.flat compCode fst₂ fst₃
  /-- computation preserves everything outside `Footprint.fresh mid.nextSlot` -/
  compFrame : FramePreserved (Footprint.fresh mid.nextSlot) 0 fst₂ fst₃
  /-- tail statement writes the `Result` encoding once the destination span is valid -/
  tail :
    (fst₃.frame.slots addr).toNat + off + size ≤ 2 ^ width.bits →
      fst₃.mem.writable ((fst₃.frame.slots addr).toNat + off) size = true →
      ∃ enc,
        Ty.encodeIn width (homeIn run low.scope) (.result .unit (.scalar ty)) res = some enc ∧
          Reaches run.flat tailCode fst₃
            { fst₃ with mem := fst₃.mem.writeBytes ((fst₃.frame.slots addr).toNat + off) enc }

section

variable {width : Width} {run : Run width} {low : Lowered} {chk : Checked} {e : Exp} {st : State}
  {fst fst₂ fst₃ : Flat.State width.bits} {mid : Alloc} {ty : Scalar} {res : Val}
  {addr off size : Nat} {compCode tailCode rest : Flat.Stmt}

/-- Finishes both narrow and wide checked arithmetic memory destinations via one shared
`Before.stores` proof. -/
private theorem CheckedMemPlan.finish
    (p :
      CheckedMemPlan run low chk e st fst fst₂ fst₃ mid ty res addr off size compCode tailCode
        rest) :
    ∃ fuel,
      Finish run low.scope low.before chk.ty low.dest fst ⟨.normal res, st.tick⟩
        (Flat.exec run.flat fuel low.code fst) := by
  have start := p.before.start p.chkTy
  have hDest := start.dest
  rw [p.destEq] at hDest
  have addrBelow : addr < mid.nextSlot :=
    Nat.lt_of_lt_of_le (hDest.reads addr (by simp [destReads])) p.grows₁.slots
  rw [p.codeEq]
  refine p.before.stores (v := res) p.chkTy p.fresh ⟨p.grows₁, p.grows₂⟩ (by simp) fun ready => ?_
  rw [p.destEq] at ready ⊢
  obtain ⟨fits, writable⟩ :=
    DestOk.room ready
      (by
        rw [p.sizeEq]
        exact p.sizePos)
  rw [p.sizeEq] at fits writable
  have addrSame := p.compFrame.slots addr (Nat.not_le.2 addrBelow)
  have memSame := p.compFrame.mem rfl
  obtain ⟨enc, encOk, tail⟩ := p.tail (by rwa [addrSame]) (by rwa [addrSame, memSame])
  have eff : effectiveAddr (fst₂.frame.slots addr) off = (fst₂.frame.slots addr).toNat + off :=
    effectiveAddr_ofNat
      (by
        have := p.sizePos
        omega)
      rfl
  exact
    ⟨{ fst₃ with mem := fst₃.mem.writeBytes ((fst₃.frame.slots addr).toNat + off) enc },
      p.reachSeq _ (p.compReach.seq tail), enc, encOk, fun j hj =>
      p.compFrame.slots j (Nat.not_le.2 hj), p.compFrame.dataAddr, by
      simp only [eff, addrSame, memSame], p.compFrame.world, by simpa using p.compFrame.cost⟩

end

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

section

variable {width : Width} {run : Run width} {low : Lowered} {chk : Checked} {e : Exp} {st : State}
  {fst fst₂ : Flat.State width.bits} {mid : Alloc} {ty : Scalar} {res : Val} {c₁ c₂ : Flat.Stmt}

/-- Finishes a checked operation whose destination is `.none` after operand evaluation. -/
private theorem checked_sim_none (before : Before run low chk e st fst)
    (hMeta :
      chk.ty = some (.result .unit (.scalar ty)) ∧
        low.dest = .none ∧ low.code = seqs [.tick 1, c₁, c₂] ∧ mid = low.after)
    (hOps :
      OnlyFresh low.before { fst with cost := fst.cost + 1 } fst₂ ∧
        Alloc.Grows low.before mid ∧
        Reaches run.flat (.seq c₁ c₂) { fst with cost := fst.cost + 1 } fst₂) :
    ∃ fuel,
      Finish run low.scope low.before chk.ty low.dest fst ⟨.normal res, st.tick⟩
        (Flat.exec run.flat fuel low.code fst) := by
  have hRes :=
    before.stores (v := res) hMeta.1 hOps.1
      ⟨hOps.2.1, by
        rw [← hMeta.2.2.2]
        exact .refl _⟩
      (by simp) fun _ => by
      rw [hMeta.2.1]
      exact ⟨fst₂, hOps.2.2, OnlyFresh.refl mid fst₂⟩
  simpa [Outcome.value, hMeta.2.2.1, seqs] using hRes

end

section

variable {run : Run .w32} {low : Lowered} {chk : Checked} {st : State} {fst : Flat.State 32}
  {op : CheckedOp} {lhs rhs : Atom} {lhsVal rhsVal : Nat} {res : Val} {p : WideAtomPair}
  {fst₂ : Flat.State 32} {addr off : Nat}

/-- Unpacks the wide `lowerChecked` memory branch and finishes via `CheckedMemPlan.finish`. -/
private theorem checked_sim_wide_mem (before : Before run low chk (.checked op .u64 lhs rhs) st fst)
    (hMeta :
      chk.ty = some (.result .unit .u64) ∧
        low.dest = .mem addr off ∧ op.apply .w32 .u64 lhsVal rhsVal = some res)
    (hEval :
      Atom.evalScalar .w32 st.cells .u64 lhs = some lhsVal ∧
        Atom.evalScalar .w32 st.cells .u64 rhs = some rhsVal) :
    ∃ fuel,
      Finish run low.scope low.before chk.ty low.dest fst ⟨.normal res, st.tick⟩
        (Flat.exec run.flat fuel low.code fst) := by
  have hWideS : low.scope.width.bytes < Scalar.bytes low.scope.width .u64 := by
    rw [before.inv.scopeWidth]
    decide
  have lowered := before.lowered
  simp only [lowerExp_checked, lowerChecked, hWideS, ↓reduceIte, hMeta.2.1] at lowered
  obtain ⟨r1, step1⟩ := BindStep.of_bind lowered
  obtain ⟨r2, step2⟩ := BindStep.of_bind step1.next
  let p : WideAtomPair :=
    ⟨r1.val.1, r1.val.2.1, r1.val.2.2, r1.mid, r2.val.1, r2.val.2.1, r2.val.2.2, r2.mid⟩
  obtain ⟨fst₂, ops⟩ :=
    evalWidePair (c := ⟨run, low.scope, low.before, st.tick, { fst with cost := fst.cost + 1 }⟩)
      (p := p) (before.start hMeta.1).inv ⟨step1.first, step2.first, hEval.1, hEval.2, .inl rfl⟩
  have hApplied := hMeta.2.2
  have hReady : ComputeReadyWide fst₂ p.alo p.ahi p.blo p.bhi lhsVal rhsVal p.afterRhs.nextSlot :=
    ⟨ops.lhsLo, ops.lhsHi, ops.rhsLo, ops.rhsHi, ops.aloBelow, ops.ahiBelow, ops.bloBelow,
      ops.bhiBelow, ops.lhsLt64, ops.rhsLt64⟩
  have hRest := step2.next
  simp only [before.inv.scopeWidth, memDest, freshSlot_bind_eq, pure_bind_eq, result_size_wide,
    result_payload_wide, zeroBytes, show Width.w32.bytes = 4 by decide,
    show 16 ≤ unrollLimit by decide, ↓reduceIte,
    show pieces 4 16 = [(0, .w4), (4, .w4), (8, .w4), (12, .w4)] by decide, copy] at hRest
  cases hOp : op <;> simp only [hOp, freshSlot_bind_eq, pure_bind_eq] at hRest hApplied
  all_goals
    obtain ⟨rTag, sTag⟩ := BindStep.of_bind hRest
    obtain ⟨hTagEq, hTagA⟩ := accessOf_four_ok sTag.first
    obtain ⟨rCp, sCp⟩ := BindStep.of_bind sTag.next
    obtain ⟨rAcc, sAcc⟩ := BindStep.of_bind sCp.first
    obtain ⟨hAccEq, hAccA⟩ := accessOf_four_ok sAcc.first
    obtain ⟨hCpCode, hCpAfter⟩ := M.pure_ok.1 sAcc.next
    obtain ⟨hFullCode, hFullAfter⟩ := M.pure_ok.1 sCp.next
    obtain ⟨fst₃, compReach, computed⟩ :
      ∃ fst₃,
        Reaches run.flat _ fst₂ fst₃ ∧
          ComputedWide p.afterRhs.nextSlot (p.afterRhs.nextSlot + 1) (p.afterRhs.nextSlot + 2) fst₂
            fst₃ res :=
      by
      first
      | exact compute_add_wide hReady hApplied
      | exact compute_sub_wide hReady hApplied
      | ( have hM := compute_mul_wide (ctx := run.flat) hReady hApplied
          simp only [mulWideArith, mulWideFlag] at hM
          exact hM)
    have hGrow2 : Alloc.Grows p.afterRhs low.after := by
      rw [← hFullAfter, ← hCpAfter, hAccA, hTagA]
      simpa [Nat.add_assoc] using checked_slot_grow (m₂ := p.afterRhs)
    simp only [Nat.add_assoc] at hFullCode hCpCode
    exact
      CheckedMemPlan.finish
        ⟨before, hMeta.1, hMeta.2.1, by
          rw [← hFullCode, ← hCpCode, hTagEq, hAccEq]
          rfl, result_size_wide, by decide, ops.fresh, ops.growsLhs.trans ops.growsRhs, hGrow2,
          fun _ hr => by simpa [wideTailCode, seqs] using ops.reach _ _ hr, compReach, computed.1,
          fun hFits hWr => checked_tail_wide ⟨hFits, hWr⟩ computed.2⟩

/-- Handles the 64-bit on 32-bit target branch of `checked_sim`. -/
private theorem checked_sim_wide (before : Before run low chk (.checked op .u64 lhs rhs) st fst)
    (chkTy : chk.ty = some (.result .unit .u64))
    (hEval :
      Atom.evalScalar .w32 st.cells .u64 lhs = some lhsVal ∧
        Atom.evalScalar .w32 st.cells .u64 rhs = some rhsVal)
    (applied : op.apply .w32 .u64 lhsVal rhsVal = some res) :
    ∃ fuel,
      Finish run low.scope low.before chk.ty low.dest fst ⟨.normal res, st.tick⟩
        (Flat.exec run.flat fuel low.code fst) := by
  cases hd : low.dest with
  | mem addr off =>
    rw [← hd]
    exact checked_sim_wide_mem before ⟨chkTy, hd, applied⟩ hEval
  | none
  | slot _
  | pair _
  | wide _ _ =>
    have lowered := before.lowered
    simp only [lowerExp_checked, lowerChecked, before.inv.scopeWidth,
      show Width.w32.bytes < Scalar.bytes .w32 .u64 by decide, ↓reduceIte, hd] at lowered
    obtain ⟨r1, step1⟩ := BindStep.of_bind lowered
    obtain ⟨r2, step2⟩ := BindStep.of_bind step1.next
    have hRest := step2.next
    first
    | simp [memDest, M.bind_ok] at hRest
    | ( let p : WideAtomPair :=
          ⟨r1.val.1, r1.val.2.1, r1.val.2.2, r1.mid, r2.val.1, r2.val.2.1, r2.val.2.2, r2.mid⟩
        obtain ⟨fst₂, ops⟩ :=
          evalWidePair (c :=
            ⟨run, low.scope, low.before, st.tick, { fst with cost := fst.cost + 1 }⟩) (p := p)
            (before.start chkTy).inv ⟨step1.first, step2.first, hEval.1, hEval.2, .inl rfl⟩
        obtain ⟨hCode, hAfter⟩ := M.pure_ok.1 hRest
        rw [← hd]
        exact
          checked_sim_none before ⟨chkTy, hd, hCode.symm, hAfter⟩
            ⟨ops.fresh, ops.growsLhs.trans ops.growsRhs, ops.reachPair⟩)

end

section

variable {width : Width} {run : Run width} {low : Lowered} {chk : Checked} {st : State}
  {fst fst₂ : Flat.State width.bits} {op : CheckedOp} {ty : Scalar} {lhs rhs a : Atom}
  {lhsVal rhsVal addr off : Nat} {res : Val} {m₁ m₂ after : Alloc} {c₁ c₂ code : Flat.Stmt}
  {op₁ op₂ opd : Flat.Operand} {c : InvStateCtx width}

/-- Any slot referenced by an operand lowered via `atomOperand` lies below its post-allocator. -/
private theorem opSlot_below (inv : Inv c.run c.scope c.alloc c.state c.flatState)
    (hLow : atomOperand c.scope a c.alloc = .ok ((code, opd), after)) :
    ∀ m ∈ operandSlots opd, m < after.nextSlot := fun m hm => by
  cases hOp : opd with
  | imm _ => simp [hOp, operandSlots] at hm
  | slot j =>
    simp only [hOp, operandSlots, List.mem_singleton] at hm
    subst hm
    exact atomOperand_below inv ⟨a, code, m, after⟩ (by simpa [hOp] using hLow)

/-- Builds `ComputeReady` for the narrow memory-destination branch of `checked_sim`. -/
private theorem narrow_computeReady
    (hInv :
      Inv run low.scope low.before st.tick { fst with cost := fst.cost + 1 } ∧
        ¬(width.bytes < ty.bytes width))
    (hLow :
      atomOperand low.scope lhs low.before = .ok ((c₁, op₁), m₁) ∧
        atomOperand low.scope rhs m₁ = .ok ((c₂, op₂), m₂))
    (hEval :
      Atom.evalScalar width st.cells ty lhs = some lhsVal ∧
        Atom.evalScalar width st.cells ty rhs = some rhsVal ∧
        op.apply width ty lhsVal rhsVal = some res)
    (ops : Operands low.before { fst with cost := fst.cost + 1 } fst₂ op₁ op₂ ty lhsVal rhsVal) :
    ComputeReady width fst₂ op₁ op₂ lhsVal rhsVal m₂.nextSlot ty := by
  have g₁ := grows_atomOperand low.scope lhs low.before (c₁, op₁) m₁ hLow.1
  have g₂ := grows_atomOperand low.scope rhs m₁ (c₂, op₂) m₂ hLow.2
  have hc := CheckedOp.hasChecked_of_apply hEval.2.2
  have notI32 : ty ≠ .i32 := fun hEq => by simp [hEq, Scalar.hasChecked] at hc
  have hSize : ty.size width = 2 ^ width.bits ∨ ty.size width ≤ 256 := by
    have hNw := hInv.2
    rcases width.valid with hw | hw <;> cases width <;> simp at hw <;> subst hw <;> cases ty <;>
      simp_all [Scalar.hasChecked, Scalar.size, Scalar.bytes, Width.bytes]
  exact
    ⟨by simpa [Scalar.word_of_ne width notI32] using ops.first, by
      simpa [Scalar.word_of_ne width notI32] using ops.second, fun m hm =>
      Nat.lt_of_lt_of_le
        (opSlot_below (c :=
          ⟨run, low.scope, low.before, st.tick, { fst with cost := fst.cost + 1 }⟩) hInv.1 hLow.1 m
          hm)
        g₂.slots,
      opSlot_below (c := ⟨run, low.scope, m₁, st.tick, { fst with cost := fst.cost + 1 }⟩)
        (hInv.1.realloc (hInv.1.allocated.grow g₁)) hLow.2,
      hInv.1.atom_lt (Atom.evalScalar_eval hEval.1),
      hInv.1.atom_lt (Atom.evalScalar_eval hEval.2.1), hSize⟩

/-- Unpacks `copy width (.scalar ty) (.word (.slot valSlot)) (.mem addr off)` into its allocator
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

/-- Unpacks the narrow `lowerChecked` memory branch and finishes via `CheckedMemPlan.finish`. -/
private theorem checked_sim_narrow_mem (before : Before run low chk (.checked op ty lhs rhs) st fst)
    (hMeta :
      chk.ty = some (.result .unit (.scalar ty)) ∧
        ¬(width.bytes < ty.bytes width) ∧
        low.dest = .mem addr off ∧ op.apply width ty lhsVal rhsVal = some res)
    (hEval :
      Atom.evalScalar width st.cells ty lhs = some lhsVal ∧
        Atom.evalScalar width st.cells ty rhs = some rhsVal) :
    ∃ fuel,
      Finish run low.scope low.before chk.ty low.dest fst ⟨.normal res, st.tick⟩
        (Flat.exec run.flat fuel low.code fst) := by
  obtain ⟨hChkTy, hNotWide, hDestApp⟩ := hMeta
  obtain ⟨hDestEq, hApplied⟩ := hDestApp
  have start := before.start hChkTy
  have lowered := before.lowered
  simp only [lowerExp_checked, lowerChecked, before.inv.scopeWidth, hNotWide, ↓reduceIte,
    hDestEq] at lowered
  obtain ⟨r1, step1⟩ := BindStep.of_bind lowered
  obtain ⟨r2, step2⟩ := BindStep.of_bind step1.next
  obtain ⟨fst₂, hOps⟩ :=
    operands_reach (c := ⟨run, low.scope, low.before, st.tick, { fst with cost := fst.cost + 1 }⟩)
      start.inv (q :=
      ⟨r1.mid, r2.mid, ty, lhs, rhs, r1.val.1, r2.val.1, r1.val.2, r2.val.2, lhsVal, rhsVal⟩)
      ⟨step1.first, step2.first, hEval.1, hEval.2⟩
  have hReady :=
    narrow_computeReady ⟨start.inv, hNotWide⟩ ⟨step1.first, step2.first⟩
      ⟨hEval.1, hEval.2, hApplied⟩ hOps.operands
  have hRest := step2.next
  simp only [memDest, freshSlot_bind_eq, pure_bind_eq, result_size width ty hNotWide,
    result_payload width ty hNotWide, zeroBytes,
    show 2 * width.bytes ≤ unrollLimit by
        rcases width.valid with hw | hw <;> simp [Width.bytes, hw, unrollLimit],
    ↓reduceIte] at hRest
  cases hOp : op <;> simp only [hOp] at hRest hApplied
  case' mul => split at hRest
  all_goals
    simp only [freshSlot_bind_eq, pure_bind_eq] at hRest
    obtain ⟨rTag, sTag⟩ := BindStep.of_bind hRest
    obtain ⟨hTagB, hTagA⟩ := accessOf_word_ok sTag.first
    obtain ⟨rCp, sCp⟩ := BindStep.of_bind sTag.next
    obtain ⟨hCpAfter, acc, hAcc⟩ := copy_scalar_word_mem_ok sCp.first
    obtain ⟨accBytes, hCpCode⟩ := hAcc
    obtain ⟨hFullCode, hFullAfter⟩ := M.pure_ok.1 sCp.next
    obtain ⟨fst₃, compReach, computed⟩ :
      ∃ fst₃,
        Reaches run.flat _ fst₂ fst₃ ∧
          Computed width r2.mid.nextSlot (r2.mid.nextSlot + 1) fst₂ fst₃ res ty :=
      by
      first
      | exact compute_add hReady hApplied
      | exact compute_sub hReady hApplied
      | ( rename_i hfull
          simpa only [hfull, ↓reduceIte] using compute_mul hReady hApplied)
    exact
      CheckedMemPlan.finish
        ⟨before, hChkTy, hDestEq, by
          simpa [hCpCode, pieces_two_words hTagB, seqs] using hFullCode.symm,
          result_size width ty hNotWide, by
          rcases width.valid with hw | hw <;> simp [Width.bytes, hw], hOps.operands.fresh,
          (grows_atomOperand low.scope lhs low.before r1.val r1.mid step1.first).trans
            (grows_atomOperand low.scope rhs r1.mid r2.val r2.mid step2.first),
          by
          simpa [← hFullAfter, hCpAfter, hTagA, Nat.add_assoc] using
            checked_slot_grow (m₂ := r2.mid),
          fun _ hr => by simpa [narrowTailCode, seqs] using hOps.seqCont _ _ hr, compReach,
          computed.1, fun hFits hWr =>
          checked_tail ⟨CheckedOp.hasChecked_of_apply hApplied, hNotWide⟩ ⟨hTagB, accBytes⟩
            ⟨hFits, hWr⟩ computed.2⟩

/-- Handles the word-or-smaller branch of `checked_sim`. -/
private theorem checked_sim_narrow (before : Before run low chk (.checked op ty lhs rhs) st fst)
    (hMeta : chk.ty = some (.result .unit (.scalar ty)) ∧ ¬(width.bytes < ty.bytes width))
    (hEval :
      Atom.evalScalar width st.cells ty lhs = some lhsVal ∧
        Atom.evalScalar width st.cells ty rhs = some rhsVal)
    (applied : op.apply width ty lhsVal rhsVal = some res) :
    ∃ fuel,
      Finish run low.scope low.before chk.ty low.dest fst ⟨.normal res, st.tick⟩
        (Flat.exec run.flat fuel low.code fst) := by
  cases hd : low.dest with
  | mem addr off =>
    rw [← hd]
    exact checked_sim_narrow_mem before ⟨hMeta.1, hMeta.2, hd, applied⟩ hEval
  | none
  | slot _
  | pair _
  | wide _ _ =>
    have lowered := before.lowered
    simp only [lowerExp_checked, lowerChecked, before.inv.scopeWidth, hMeta.2, ↓reduceIte,
      hd] at lowered
    obtain ⟨r1, step1⟩ := BindStep.of_bind lowered
    obtain ⟨r2, step2⟩ := BindStep.of_bind step1.next
    have hRest := step2.next
    first
    | simp [memDest, M.bind_ok] at hRest
    | ( obtain ⟨fst₂, hOps⟩ :=
          operands_reach (c :=
            ⟨run, low.scope, low.before, st.tick, { fst with cost := fst.cost + 1 }⟩)
            (before.start hMeta.1).inv (q :=
            ⟨r1.mid, r2.mid, ty, lhs, rhs, r1.val.1, r2.val.1, r1.val.2, r2.val.2, lhsVal, rhsVal⟩)
            ⟨step1.first, step2.first, hEval.1, hEval.2⟩
        obtain ⟨hCode, hAfter⟩ := M.pure_ok.1 hRest
        rw [← hd]
        exact
          checked_sim_none before ⟨hMeta.1, hd, hCode.symm, hAfter⟩
            ⟨hOps.operands.fresh,
              (grows_atomOperand low.scope lhs low.before r1.val r1.mid step1.first).trans
                (grows_atomOperand low.scope rhs r1.mid r2.val r2.mid step2.first),
              hOps.reach⟩)

end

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
  by_cases hWide : width.bytes < ty.bytes width
  · rcases width with ⟨wb, hw⟩
    rcases hw with rfl | rfl
    · have hTy64 : ty = .u64 := by
        cases ty <;> simp_all [Scalar.hasChecked, Scalar.bytes, Width.bytes]
      subst hTy64
      exact checked_sim_wide before chkTy ⟨hScalar.lhs, hScalar.rhs⟩ applied
    · cases ty <;> simp [Scalar.bytes, Width.bytes] at hWide
  · exact checked_sim_narrow before ⟨chkTy, hWide⟩ ⟨hScalar.lhs, hScalar.rhs⟩ applied

end Millipede.Lower.Sim
