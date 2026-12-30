module

public import Millipede.Compile.LowerSimValueProofs

/-!
# The simulation of checked arithmetic

Checked arithmetic computes a result value together with an overflow flag and stores the resulting
`Result` enum into memory. On 32-bit targets, 64-bit checked operations compute two 32-bit limbs
plus an overflow flag.

`checked_tail` and `checked_tail_wide` zero-fill and populate a narrow or 64-bit `Result` in
destination memory. `compute_add`, `compute_sub`, and `compute_mul` simulate narrow checked
arithmetic and overflow detection, while `compute_add_wide`, `compute_sub_wide`, and
`compute_mul_wide` simulate 64-bit checked arithmetic on 32-bit targets. `checked_sim` composes
operand evaluation, arithmetic, and tail storage into `ExpSim`.
-/

namespace Millipede.Lower.Sim

open Millipede.Core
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

/-- A write inside bytes just written replaces part of them. -/
public theorem writeBytes_inside (mem : Memory) (addr k : Nat) (outer inner : List UInt8)
    (inside : k + inner.length ≤ outer.length) :
    (mem.writeBytes addr outer).writeBytes (addr + k) inner =
      mem.writeBytes addr (outer.take k ++ inner ++ outer.drop (k + inner.length)) := by
  simp only [Memory.writeBytes, Memory.mk.injEq, and_true]
  funext a
  have hl : (outer.take k).length = k := by
    simp only [List.length_take]
    omega
  rw [show (outer.take k ++ inner ++ outer.drop (k + inner.length)).length = outer.length
      by
      simp [hl]
      omega]
  by_cases hi : addr + k ≤ a ∧ a < addr + k + inner.length
  · simp only [hi, show addr ≤ a ∧ a < addr + outer.length by omega, and_self, ↓reduceIte,
      List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left
        (by
          simp [hl]
          omega),
      List.getElem?_append_right (by omega), hl, show a - addr - k = a - (addr + k) by omega]
  · simp only [hi, ↓reduceIte]
    split
    · simp only [List.getD_eq_getElem?_getD]
      by_cases lt : a - addr < k
      · rw [List.getElem?_append_left
            (by
              simp [hl]
              omega),
          List.getElem?_append_left (by omega), List.getElem?_take_of_lt lt]
      · rw [List.getElem?_append_right
            (by
              simp [hl]
              omega),
          List.length_append, hl, List.getElem?_drop,
          show k + inner.length + (a - addr - (k + inner.length)) = a - addr by omega]
    · rfl

/-- What a checked operation's computation leaves in `r` and `bad`. Proof-only evidence. -/
private structure Computed (width : Width) (r bad : Nat) (fst fst' : Flat.State width.bits)
    (res : Val) (ty : Scalar) : Prop where
  /-- the slots below `r` are kept -/
  slots : ∀ j, j < r → fst'.frame.slots j = fst.frame.slots j
  /-- the data block's address is kept -/
  dataAddr : fst'.frame.dataAddr = fst.frame.dataAddr
  /-- memory, events and cost are kept -/
  rest : fst'.mem = fst.mem ∧ fst'.world = fst.world ∧ fst'.cost = fst.cost
  /-- the result and the test -/
  result :
    (∃ n,
        res = .ok (.scalar ty n) ∧
          n < ty.size width ∧
          fst'.frame.slots bad = 0 ∧ fst'.frame.slots r = BitVec.ofNat width.bits n) ∨
      (res = .err .unit ∧ fst'.frame.slots bad ≠ 0)

/-- An operand whose slot is below `r` keeps its word when a slot from `r` on is set. -/
private theorem Operand.eval_set_above {w r k : Nat} {a : Flat.Operand}
    (below : ∀ j, a = .slot j → j < r) (le : r ≤ k) {frame : Flat.Frame w} {v : Word w} :
    a.eval (frame.set k v) = a.eval frame := by
  cases a with
  | imm _ => rfl
  | slot j =>
    have hLt := below j rfl
    simp [Flat.Operand.eval, show j ≠ k by omega]

/-- Outcome characterization of `CheckedOp.apply` in terms of the exact mathematical result.
Proof-only evidence. -/
private structure CheckedApplied (width : Width) (op : CheckedOp) (ty : Scalar) (x y : Nat)
    (res : Val) (exact : Nat) : Prop where
  /-- either the exact result fits and yields `ok`, or it overflows and yields `err ()` -/
  outcome :
    (exact < ty.size width ∧ res = .ok (.scalar ty exact)) ∨
      (ty.size width ≤ exact ∧ res = .err .unit)
  /-- for addition, `exact = x + y` -/
  onAdd : op = .add → exact = x + y
  /-- for multiplication, `exact = x * y` -/
  onMul : op = .mul → exact = x * y
  /-- for subtraction, either `y ≤ x` with `exact = x - y`, or `x < y` with `err ()` -/
  onSub : op = .sub → (y ≤ x ∧ exact = x - y) ∨ (x < y ∧ res = .err .unit)

/-- A checked operation on numbers of its type gives `ok` of the exact result, or `err ()`. -/
private theorem checked_apply {op : CheckedOp} {x y : Nat} (h : op.apply width ty x y = some res)
    (hx : x < ty.size width) : ∃ exact, CheckedApplied width op ty x y res exact := by
  simp only [CheckedOp.apply] at h
  split at h
  case isFalse => cases h
  cases op <;> simp only [Option.some.injEq] at h <;> subst h
  · refine ⟨x + y, ?_, fun _ => rfl, nofun, nofun⟩
    split
    · exact .inl ⟨‹_›, rfl⟩
    · exact .inr ⟨Nat.le_of_not_lt ‹_›, rfl⟩
  · by_cases le : y ≤ x
    · exact ⟨x - y, .inl ⟨by omega, by simp [le]⟩, nofun, nofun, fun _ => .inl ⟨le, rfl⟩⟩
    · exact
        ⟨ty.size width, .inr ⟨Nat.le_refl _, by simp [le]⟩, nofun, nofun, fun _ =>
          .inr ⟨by omega, by simp [le]⟩⟩
  · refine ⟨x * y, ?_, nofun, fun _ => rfl, nofun⟩
    split
    · exact .inl ⟨‹_›, rfl⟩
    · exact .inr ⟨Nat.le_of_not_lt ‹_›, rfl⟩

/-- What a checked operation's code needs of its operands and slots. Proof-only evidence. -/
private structure ComputeReady (width : Width) (fst : Flat.State width.bits) (a b : Flat.Operand)
    (x y r : Nat) (ty : Scalar) : Prop where
  /-- the first operand's word -/
  lhsEval : a.eval fst.frame = BitVec.ofNat width.bits x
  /-- the second operand's word -/
  rhsEval : b.eval fst.frame = BitVec.ofNat width.bits y
  /-- the first operand's slot is below `r` -/
  aBelow : ∀ j, a = .slot j → j < r
  /-- the second operand's slot is below `r` -/
  bBelow : ∀ j, b = .slot j → j < r
  /-- the first number is of the type -/
  lhsLt : x < ty.size width
  /-- the second number is of the type -/
  rhsLt : y < ty.size width
  /-- the type is a whole word or at most a byte -/
  size : ty.size width = 2 ^ width.bits ∨ ty.size width ≤ 256

/-- Every supported machine word width strictly exceeds 256. -/
private theorem two_pow_bits_gt_256 (w : Width) : 256 < 2 ^ w.bits := by
  rcases w.valid with h | h <;> rw [h] <;> decide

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
  have hgt : 512 < 2 ^ width.bits := by rcases width.valid with h | h <;> rw [h] <;> decide
  have hbits : width.bits ≠ 0 := by rcases width.valid with h | h <;> rw [h] <;> decide
  have hx := ready.lhsLt
  have hy := ready.rhsLt
  have size := ready.size
  have ⟨hxw, hyw⟩ : x < 2 ^ width.bits ∧ y < 2 ^ width.bits := by omega
  obtain ⟨exact, hApp⟩ := checked_apply h hx
  obtain rfl := hApp.onAdd rfl
  split
  · rename_i hfull
    have hfull' : ty.size width = 2 ^ width.bits := by omega
    refine
      ⟨_,
        Reaches.seqs_cons (Reaches.bin (ctx := ctx) fst r .add a b)
          (Reaches.bin (ctx := ctx) _ (r + 1) .ult (.slot r) a),
        ⟨fun j lt => by simp (disch := omega) [ite_eq_right], rfl, ⟨rfl, rfl, rfl⟩, ?_⟩⟩
    simp (disch := omega) [Operand.eval_set_above ready.aBelow, ready.lhsEval, ready.rhsEval,
      Flat.BinOp.eval, Nat.mod_eq_of_lt hxw, Nat.mod_eq_of_lt hyw]
    rcases hApp.outcome with ⟨lt, rfl⟩ | ⟨ge, rfl⟩
    · have hlt_mod : (x + y) % 2 ^ width.bits = x + y := Nat.mod_eq_of_lt (by omega)
      exact .inl ⟨x + y, rfl, lt, by simp [hlt_mod, hbits], BitVec.ofNat_add_ofNat _ _⟩
    · have hlt_lt : (x + y) % 2 ^ width.bits < x := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      exact .inr ⟨rfl, by simp [hlt_lt, hbits]⟩
  · rename_i hnotfull
    have hsmall : ty.size width ≤ 256 := by omega
    have hsumw : x + y < 2 ^ width.bits := by omega
    have hlim : ty.size width - 1 < 2 ^ width.bits := by omega
    refine
      ⟨_,
        Reaches.seqs_cons (Reaches.bin (ctx := ctx) fst r .add a b)
          (Reaches.bin (ctx := ctx) _ (r + 1) .ult (.imm (ty.size width - 1)) (.slot r)),
        ⟨fun j lt => by simp (disch := omega) [ite_eq_right], rfl, ⟨rfl, rfl, rfl⟩, ?_⟩⟩
    simp (disch := omega) [ready.lhsEval, ready.rhsEval, Flat.BinOp.eval, Nat.mod_eq_of_lt hxw,
      Nat.mod_eq_of_lt hyw, Nat.mod_eq_of_lt hsumw, Nat.mod_eq_of_lt hlim]
    rcases hApp.outcome with ⟨lt, rfl⟩ | ⟨ge, rfl⟩
    · refine .inl ⟨x + y, rfl, lt, ?_, BitVec.ofNat_add_ofNat _ _⟩
      simp [hbits]
      omega
    · refine .inr ⟨rfl, ?_⟩
      simp [hbits]
      omega

/-- The code of a checked subtraction leaves the difference and whether it does not fit. -/
private theorem compute_sub (ready : ComputeReady width fst a b x y r ty)
    (h : CheckedOp.apply width .sub ty x y = some res) :
    ∃ fst',
      Reaches ctx (seqs [.bin r .sub a b, .bin (r + 1) .ult a b]) fst fst' ∧
        Computed width r (r + 1) fst fst' res ty := by
  have hgt := two_pow_bits_gt_256 width
  have hbits : width.bits ≠ 0 := by rcases width.valid with h | h <;> rw [h] <;> decide
  have hx := ready.lhsLt
  have hy := ready.rhsLt
  have size := ready.size
  have ⟨hxw, hyw⟩ : x < 2 ^ width.bits ∧ y < 2 ^ width.bits := by omega
  obtain ⟨exact, hApp⟩ := checked_apply h hx
  refine
    ⟨_,
      Reaches.seqs_cons (Reaches.bin (ctx := ctx) fst r .sub a b)
        (Reaches.bin (ctx := ctx) _ (r + 1) .ult a b),
      ⟨fun j lt => by simp (disch := omega) [ite_eq_right], rfl, ⟨rfl, rfl, rfl⟩, ?_⟩⟩
  simp (disch := omega) [Operand.eval_set_above ready.aBelow, Operand.eval_set_above ready.bBelow,
    ready.lhsEval, ready.rhsEval, Flat.BinOp.eval, Nat.mod_eq_of_lt hxw, Nat.mod_eq_of_lt hyw]
  rcases hApp.onSub rfl with ⟨le, rfl⟩ | ⟨lt, rfl⟩
  · rcases hApp.outcome with ⟨lt, rfl⟩ | ⟨ge, rfl⟩
    · refine .inl ⟨x - y, rfl, lt, ?_, ?_⟩
      · simp [hbits]
        omega
      · apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hxw, Nat.mod_eq_of_lt hyw,
          Nat.mod_eq_of_lt (show x - y < 2 ^ width.bits by omega)]
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
    · omega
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
  have hgt : 65536 < 2 ^ width.bits := by rcases width.valid with h | h <;> rw [h] <;> decide
  have hbits : width.bits ≠ 0 := by rcases width.valid with h | h <;> rw [h] <;> decide
  have hx := ready.lhsLt
  have hy := ready.rhsLt
  have size := ready.size
  have ⟨hxw, hyw⟩ : x < 2 ^ width.bits ∧ y < 2 ^ width.bits := by omega
  refine
    ⟨_,
      Reaches.seqs_cons (Reaches.bin (ctx := ctx) fst r .mul a b)
        (Reaches.seqs_cons (Reaches.bin (ctx := ctx) _ (r + 2) .udiv (.slot r) a)
          (Reaches.seqs_cons (Reaches.bin (ctx := ctx) _ (r + 1) .ne (.slot (r + 2)) b)
            (Reaches.seqs_cons (Reaches.bin (ctx := ctx) _ (r + 3) .ne a (.imm 0))
              (Reaches.bin (ctx := ctx) _ (r + 1) .band (.slot (r + 1)) (.slot (r + 3)))))),
      ⟨fun j lt => by simp (disch := omega) [ite_eq_right], rfl, ⟨rfl, rfl, rfl⟩, ?_⟩⟩
  simp (disch := omega) [Operand.eval_set_above ready.aBelow, Operand.eval_set_above ready.bBelow,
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
    simp only [mt (ofNat_eq_iff x 0 hxw hpos).1 zero, ↓reduceIte, q, ofNat_eq_iff _ _ small hyw]
    rcases cases with ⟨lt, rfl⟩ | ⟨ge, rfl⟩
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero zero)]
      exact .inl ⟨x * y, rfl, lt, by simp, rfl⟩
    · have le := Nat.div_mul_le_self (x * y % 2 ^ width.bits) x
      have hNe : x * y % 2 ^ width.bits / x ≠ y := fun eq => by
        have hModLt := Nat.mod_lt (x * y) hpos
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
  have hgt : 65536 < 2 ^ width.bits := by rcases width.valid with h | h <;> rw [h] <;> decide
  have hbits : width.bits ≠ 0 := by rcases width.valid with h | h <;> rw [h] <;> decide
  have hx := ready.lhsLt
  have hy := ready.rhsLt
  have size := ready.size
  obtain ⟨exact, hApp⟩ := checked_apply h hx
  obtain rfl := hApp.onMul rfl
  split
  · rename_i hFull
    exact compute_mul_full ready hFull hApp.outcome
  · have hProdLe := Nat.mul_le_mul (show x ≤ 255 by omega) (show y ≤ 255 by omega)
    have hlim : ty.size width - 1 < 2 ^ width.bits := by omega
    refine
      ⟨_,
        Reaches.seqs_cons (Reaches.bin (ctx := ctx) fst r .mul a b)
          (Reaches.bin (ctx := ctx) _ (r + 1) .ult (.imm (ty.size width - 1)) (.slot r)),
        ⟨fun j lt => by simp (disch := omega) [ite_eq_right], rfl, ⟨rfl, rfl, rfl⟩, ?_⟩⟩
    simp (disch := omega) [ready.lhsEval, ready.rhsEval, Flat.BinOp.eval, BitVec.ofNat_mul_ofNat,
      Nat.mod_eq_of_lt (show x * y < 2 ^ width.bits by omega), Nat.mod_eq_of_lt hlim]
    rcases hApp.outcome with ⟨lt, rfl⟩ | ⟨ge, rfl⟩
    · refine .inl ⟨x * y, rfl, lt, ?_, rfl⟩
      simp [hbits]
      omega
    · refine .inr ⟨rfl, ?_⟩
      simp [hbits]
      omega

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

/-- Parameters for writing a narrow checked arithmetic `Result` to memory. This is data. -/
private structure NarrowTailCtx (width : Width) where
  /-- Flat execution context -/
  ctx : Flat.Ctx width.bits
  /-- state before writing the `Result` -/
  fst : Flat.State width.bits
  /-- path-to-home map -/
  homeOf : Path → Option PathHome
  /-- checked scalar type -/
  ty : Scalar
  /-- expected `Result` value -/
  res : Val
  /-- slot holding the computed value -/
  valSlot : Nat
  /-- slot holding the overflow flag -/
  badSlot : Nat
  /-- destination address slot -/
  addr : Nat
  /-- byte offset from `addr` -/
  off : Nat
  /-- store width for the scalar payload -/
  acc : Flat.Width
  /-- store width for the enum tag -/
  tagW : Flat.Width

/-- Evidence for `checked_tail`. Proof-only evidence. -/
private structure NarrowTailReq {width : Width} (c : NarrowTailCtx width) : Prop where
  /-- scalar supports checked arithmetic -/
  checked : c.ty.hasChecked = true
  /-- scalar fits in one machine word -/
  notWide : ¬(width.bytes < c.ty.bytes width)
  /-- tag access width equals `width.bytes` -/
  tagBytes : c.tagW.bytes = width.bytes
  /-- payload access width equals `c.ty.bytes width` -/
  accBytes : c.acc.bytes = c.ty.bytes width
  /-- `valSlot` and `badSlot` reflect `c.res` -/
  result :
    (∃ n,
        c.res = .ok (.scalar c.ty n) ∧
          n < c.ty.size width ∧
          c.fst.frame.slots c.badSlot = 0 ∧
          c.fst.frame.slots c.valSlot = BitVec.ofNat width.bits n) ∨
      (c.res = .err .unit ∧ c.fst.frame.slots c.badSlot ≠ 0)
  /-- destination range does not wrap -/
  fits : (c.fst.frame.slots c.addr).toNat + c.off + 2 * width.bytes ≤ 2 ^ width.bits
  /-- destination range is writable -/
  writable : c.fst.mem.writable ((c.fst.frame.slots c.addr).toNat + c.off) (2 * width.bytes) = true

/-- Parameters for one aligned store inside `checked_tail`. This is data. -/
private structure NarrowStoreSpec (width : Width) where
  /-- Flat state before the store -/
  st : Flat.State width.bits
  /-- store access width -/
  wAcc : Flat.Width
  /-- byte offset relative to `c.off` -/
  offset : Nat
  /-- operand stored -/
  src : Flat.Operand

/-- Frame, region, and bounds obligations for `checked_tail_store`. Proof-only evidence. -/
private structure NarrowStoreReq {width : Width} (c : NarrowTailCtx width)
    (spec : NarrowStoreSpec width) : Prop where
  /-- frame matches `c.fst.frame` -/
  frameEq : spec.st.frame = c.fst.frame
  /-- memory regions match `c.fst.mem.regions` -/
  regionsEq : spec.st.mem.regions = c.fst.mem.regions
  /-- store stays within the two-word result slot -/
  inBounds : spec.offset + spec.wAcc.bytes ≤ 2 * width.bytes

/-- One aligned store inside `checked_tail` that preserves the frame and memory regions. -/
private theorem checked_tail_store {c : NarrowTailCtx width} (req : NarrowTailReq c)
    {spec : NarrowStoreSpec width} (hSpec : NarrowStoreReq c spec) :
    Reaches c.ctx (.store spec.wAcc (.slot c.addr) (c.off + spec.offset) spec.src) spec.st
      { spec.st with
        mem :=
          spec.st.mem.writeNat ((c.fst.frame.slots c.addr).toNat + c.off + spec.offset)
            spec.wAcc.bytes (spec.src.eval spec.st.frame).toNat } := by
  have hFits := req.fits
  have hLe := hSpec.inBounds
  have hPos : 0 < spec.wAcc.bytes := by cases spec.wAcc <;> decide
  simpa [Nat.add_assoc] using
    Reaches.store (ctx := c.ctx) (st := spec.st) (base := .slot c.addr) (offset :=
      c.off + spec.offset) (src := spec.src) (width := spec.wAcc)
      (effectiveAddr_ofNat (base := (c.fst.frame.slots c.addr).toNat) (by omega)
        (by simp [hSpec.frameEq]))
      (by
        simpa [Memory.writable, hSpec.regionsEq, Nat.add_assoc] using
          writable_within req.writable (start := spec.offset) (len := spec.wAcc.bytes) hLe)

/-- Zero-initializing the two tag-sized words of a narrow `Result` writes two zero words. -/
private theorem checked_tail_zero {c : NarrowTailCtx width} (req : NarrowTailReq c) :
    Reaches c.ctx
      (seqs
        [.store c.tagW (.slot c.addr) (c.off + 0) (.imm 0),
          .store c.tagW (.slot c.addr) (c.off + width.bytes) (.imm 0)])
      c.fst
      { c.fst with
        mem :=
          c.fst.mem.writeBytes ((c.fst.frame.slots c.addr).toNat + c.off)
            (Memory.natBytes 0 width.bytes ++ Memory.natBytes 0 width.bytes) } := by
  have hTag := req.tagBytes
  have z :=
    Reaches.seqs_cons (ss := [_])
      (checked_tail_store req (spec := ⟨c.fst, c.tagW, 0, .imm 0⟩)
        ⟨rfl, rfl, by
          dsimp only
          omega⟩)
      (checked_tail_store req (spec := ⟨_, c.tagW, width.bytes, .imm 0⟩)
        ⟨rfl, by simp [Memory.writeNat, Memory.writeBytes], by
          dsimp only
          omega⟩)
  have app :=
    writeBytes_append c.fst.mem ((c.fst.frame.slots c.addr).toNat + c.off)
      (Memory.natBytes 0 width.bytes) (Memory.natBytes 0 width.bytes)
  simp only [Memory.natBytes_length] at app
  simpa only [Operand.eval_imm, BitVec.toNat_ofNat, Nat.zero_mod, hTag, Nat.add_zero,
    Memory.writeNat, app] using z

/-- Non-overflow branch evidence for `checked_tail_ok`. Proof-only evidence. -/
private structure NarrowTailOk {width : Width} (c : NarrowTailCtx width) (n : Nat) : Prop where
  /-- expected `Result` is `ok n` -/
  resEq : c.res = .ok (.scalar c.ty n)
  /-- scalar value fits in `c.ty` -/
  inRange : n < c.ty.size width
  /-- overflow flag slot is zero -/
  badZero : c.fst.frame.slots c.badSlot = 0
  /-- value slot holds `n` -/
  valWord : c.fst.frame.slots c.valSlot = BitVec.ofNat width.bits n

/-- Encodes a narrow non-overflow `Result` and characterizes its scalar width and value bound. -/
private theorem checked_tail_ok_encode {c : NarrowTailCtx width} (req : NarrowTailReq c) {n : Nat}
    (ok : NarrowTailOk c n) :
    (c.ty.bytes width = width.bytes ∨ c.ty.bytes width = 1) ∧
      n < 2 ^ width.bits ∧
      Ty.encodeIn width c.homeOf (.result .unit (.scalar c.ty)) c.res =
        some
          (Memory.natBytes 0 width.bytes ++ Memory.natBytes n (c.ty.bytes width) ++
            Layout.zeros (width.bytes - c.ty.bytes width)) := by
  have nlt := ok.inRange
  have word : c.ty.bytes width = width.bytes ∨ c.ty.bytes width = 1 := by
    have hChk := req.checked
    have hNw := req.notWide
    rcases width.valid with hw | hw <;> cases width <;> simp at hw <;> subst hw <;>
      cases hT : c.ty <;>
      simp_all [Scalar.hasChecked, Scalar.bytes, Width.bytes]
  have nSmall : n < 2 ^ width.bits := by
    have hChk := req.checked
    have hNw := req.notWide
    rcases width.valid with hw | hw <;> cases hT : c.ty <;>
      simp_all [Scalar.size, Scalar.hasChecked, Scalar.bytes, Width.bytes] <;>
      omega
  have pay := result_payload width c.ty req.notWide
  have size :
    (Layout.enumShape width (TyList.shapes width (.cons (.scalar c.ty) (.cons .unit .nil)))).size =
      2 * width.bytes :=
    result_size width c.ty req.notWide
  refine ⟨word, nSmall, ?_⟩
  rw [ok.resEq]
  rcases width.valid with hw | hw <;>
    simp [Ty.encodeIn, Ty.encode, TyList.encodeAtIn, Layout.enumBytes, nlt, pay, size,
      Memory.natBytes_length, Layout.zeros, Width.bytes, hw]

/-- Completes `checked_tail` in the non-overflow (`ok`) branch. -/
private theorem checked_tail_ok {c : NarrowTailCtx width} (req : NarrowTailReq c) {n : Nat}
    (ok : NarrowTailOk c n) :
    ∃ enc,
      Ty.encodeIn width c.homeOf (.result .unit (.scalar c.ty)) c.res = some enc ∧
        Reaches c.ctx
          (seqs
            [seqs
                [.store c.tagW (.slot c.addr) (c.off + 0) (.imm 0),
                  .store c.tagW (.slot c.addr) (c.off + width.bytes) (.imm 0)],
              .ite (.slot c.badSlot) (.store c.tagW (.slot c.addr) c.off (.imm 1))
                (seqs
                  [.store c.tagW (.slot c.addr) c.off (.imm 0),
                    .store c.acc (.slot c.addr) (c.off + width.bytes) (.slot c.valSlot)])])
          c.fst
          { c.fst with
            mem := c.fst.mem.writeBytes ((c.fst.frame.slots c.addr).toNat + c.off) enc } := by
  obtain ⟨word, nSmall, hEnc⟩ := checked_tail_ok_encode req ok
  have zeroW : Memory.natBytes 0 width.bytes = Layout.zeros width.bytes := by
    rcases width.valid with hw | hw <;> simp [Width.bytes, hw] <;> decide
  refine ⟨_, hEnc, ?_⟩
  have hTag := req.tagBytes
  have hAcc := req.accBytes
  let base := (c.fst.frame.slots c.addr).toNat + c.off
  let z2w := Memory.natBytes 0 width.bytes ++ Memory.natBytes 0 width.bytes
  let stZ : Flat.State width.bits := { c.fst with mem := c.fst.mem.writeBytes base z2w }
  have t0 :=
    checked_tail_store req (spec := ⟨stZ, c.tagW, 0, .imm 0⟩)
      ⟨rfl, by simp [stZ, Memory.writeBytes], by
        dsimp only
        omega⟩
  let st0 := { stZ with mem := stZ.mem.writeNat (base + 0) c.tagW.bytes 0 }
  have t1 :=
    checked_tail_store req (spec := ⟨st0, c.acc, width.bytes, .slot c.valSlot⟩)
      ⟨rfl, by simp [st0, stZ, Memory.writeNat, Memory.writeBytes], by
        rcases width.valid with hw | hw <;> rcases word with h | h <;>
          simp [Width.bytes, hw, hAcc, h]⟩
  have t :=
    Reaches.seqs_cons (ss := [_]) (checked_tail_zero req)
      (Reaches.ite_false (cond := .slot c.badSlot) (a :=
        .store c.tagW (.slot c.addr) c.off (.imm 1)) (by simpa using ok.badZero)
        (Reaches.seqs_cons (ss := [_]) (by simpa [stZ, base, z2w] using t0)
          (by simpa [seqs, st0, stZ, base, z2w] using t1)))
  simp only [ok.valWord, BitVec.toNat_ofNat, Nat.mod_eq_of_lt nSmall, hTag, hAcc,
    Memory.writeNat] at t
  have w0 :=
    writeBytes_inside c.fst.mem ((c.fst.frame.slots c.addr).toNat + c.off) 0 z2w
      (Memory.natBytes 0 width.bytes) (by simp [z2w, Memory.natBytes_length])
  have w1 :=
    writeBytes_inside c.fst.mem ((c.fst.frame.slots c.addr).toNat + c.off) width.bytes
      (z2w.take 0 ++ Memory.natBytes 0 width.bytes ++
        z2w.drop (0 + (Memory.natBytes 0 width.bytes).length))
      (Memory.natBytes n (c.ty.bytes width))
      (by
        simp only [z2w, List.length_append, List.length_take, List.length_drop,
          Memory.natBytes_length]
        rcases width.valid with hw | hw <;> rcases word with h | h <;> simp [Width.bytes, hw, h])
  simp only [Nat.add_zero, z2w] at w0 w1
  rw [w0, w1] at t
  rcases width.valid with hw | hw <;> rcases word with h | h <;>
    simp only [h, Width.bytes, hw] at t zeroW ⊢ <;>
    simpa [seqs, zeroW, Layout.zeros, List.drop_append] using t

/-- The code after a narrow checked operation's computation writes the `Result`'s encoding. -/
private theorem checked_tail {c : NarrowTailCtx width} (req : NarrowTailReq c) :
    ∃ enc,
      Ty.encodeIn width c.homeOf (.result .unit (.scalar c.ty)) c.res = some enc ∧
        Reaches c.ctx
          (seqs
            [seqs
                [.store c.tagW (.slot c.addr) (c.off + 0) (.imm 0),
                  .store c.tagW (.slot c.addr) (c.off + width.bytes) (.imm 0)],
              .ite (.slot c.badSlot) (.store c.tagW (.slot c.addr) c.off (.imm 1))
                (seqs
                  [.store c.tagW (.slot c.addr) c.off (.imm 0),
                    .store c.acc (.slot c.addr) (c.off + width.bytes) (.slot c.valSlot)])])
          c.fst
          { c.fst with
            mem := c.fst.mem.writeBytes ((c.fst.frame.slots c.addr).toNat + c.off) enc } := by
  rcases req.result with ⟨n, hOkRaw⟩ | ⟨hRes, badNe⟩
  · have hOk : NarrowTailOk c n := by
      revert hOkRaw
      simpa only [and_imp] using @NarrowTailOk.mk width c n
    exact checked_tail_ok req hOk
  · have pay := result_payload width c.ty req.notWide
    have size :
      (Layout.enumShape width
            (TyList.shapes width (.cons (.scalar c.ty) (.cons .unit .nil)))).size =
        2 * width.bytes :=
      result_size width c.ty req.notWide
    have hTag := req.tagBytes
    have hEnc :
      Ty.encodeIn width c.homeOf (.result .unit (.scalar c.ty)) c.res =
        some (Memory.natBytes 1 width.bytes ++ Memory.natBytes 0 width.bytes) := by
      rw [hRes]
      rcases width.valid with hw | hw <;>
        simp [Ty.encodeIn, TyList.encodeAtIn, Layout.enumBytes, pay, size, Memory.natBytes,
          Layout.zeros, Width.bytes, hw, List.map_const']
    refine ⟨_, hEnc, ?_⟩
    let base := (c.fst.frame.slots c.addr).toNat + c.off
    let z2w := Memory.natBytes 0 width.bytes ++ Memory.natBytes 0 width.bytes
    let stZ : Flat.State width.bits := { c.fst with mem := c.fst.mem.writeBytes base z2w }
    have t0 :=
      checked_tail_store req (spec := ⟨stZ, c.tagW, 0, .imm 1⟩)
        ⟨rfl, by simp [stZ, Memory.writeBytes], by
          dsimp only
          omega⟩
    have t :=
      Reaches.seqs_cons (ss := [_]) (checked_tail_zero req)
        (Reaches.ite_true (cond := .slot c.badSlot) (b :=
          seqs
            [.store c.tagW (.slot c.addr) c.off (.imm 0),
              .store c.acc (.slot c.addr) (c.off + width.bytes) (.slot c.valSlot)])
          (by simpa using badNe) (by simpa [stZ, base, z2w] using t0))
    have hOneMod : 1 % 2 ^ width.bits = 1 := by
      rcases width.valid with hw | hw <;> rw [hw] <;> decide
    simp only [hOneMod, hTag, Memory.writeNat] at t
    have w0 :=
      writeBytes_inside c.fst.mem ((c.fst.frame.slots c.addr).toNat + c.off) 0 z2w
        (Memory.natBytes 1 width.bytes) (by simp [z2w, Memory.natBytes_length])
    simp only [Nat.add_zero, z2w] at w0
    rw [w0] at t
    simpa [seqs, List.drop_append] using t

/-! ## Wide (`u64`) checked operations on 32-bit targets -/

/-- Post-state of a 64-bit checked operation computed in 32-bit slots `rlo`, `rhi`, and `bad`.
Proof-only evidence. -/
private structure ComputedWide (rlo rhi bad : Nat) (fst fst' : Flat.State 32) (res : Val) :
    Prop where
  /-- slots below `rlo` are preserved -/
  slots : ∀ j, j < rlo → fst'.frame.slots j = fst.frame.slots j
  /-- frame data address is preserved -/
  dataAddr : fst'.frame.dataAddr = fst.frame.dataAddr
  /-- memory, world, and cost are preserved -/
  rest : fst'.mem = fst.mem ∧ fst'.world = fst.world ∧ fst'.cost = fst.cost
  /-- `rlo`, `rhi`, and `bad` reflect either an in-range `ok` value or an `err ()` overflow -/
  result :
    (∃ n,
        res = .ok (.u64 n) ∧
          n < 2 ^ 64 ∧
          fst'.frame.slots bad = 0 ∧
          fst'.frame.slots rlo = BitVec.ofNat 32 (n % 2 ^ 32) ∧
          fst'.frame.slots rhi = BitVec.ofNat 32 (n / 2 ^ 32)) ∨
      (res = .err .unit ∧ fst'.frame.slots bad ≠ 0)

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
  aloB : ∀ j, alo = .slot j → j < r
  /-- `ahi` reads only slots below `r` -/
  ahiB : ∀ j, ahi = .slot j → j < r
  /-- `blo` reads only slots below `r` -/
  bloB : ∀ j, blo = .slot j → j < r
  /-- `bhi` reads only slots below `r` -/
  bhiB : ∀ j, bhi = .slot j → j < r
  /-- `x` fits in `u64` -/
  lhsLt : x < 2 ^ 64
  /-- `y` fits in `u64` -/
  rhsLt : y < 2 ^ 64

/-- Parameters for a 64-bit checked binary operation emitted on a 32-bit target. This is data. -/
private structure WideOpCtx where
  /-- 32-bit Flat execution context -/
  ctx : Flat.Ctx 32
  /-- state before the computation -/
  fst : Flat.State 32
  /-- low word operand of the left input -/
  alo : Flat.Operand
  /-- high word operand of the left input -/
  ahi : Flat.Operand
  /-- low word operand of the right input -/
  blo : Flat.Operand
  /-- high word operand of the right input -/
  bhi : Flat.Operand
  /-- left 64-bit input value -/
  lhsVal : Nat
  /-- right 64-bit input value -/
  rhsVal : Nat
  /-- base temporary slot -/
  baseSlot : Nat

/-- Evaluates checked 64-bit addition on a 32-bit target into slots `baseSlot`, `baseSlot + 1`,
and `baseSlot + 2`. -/
private theorem compute_add_wide {c : WideOpCtx} {res : Val}
    (ready : ComputeReadyWide c.fst c.alo c.ahi c.blo c.bhi c.lhsVal c.rhsVal c.baseSlot)
    (h : CheckedOp.apply .w32 .add .u64 c.lhsVal c.rhsVal = some res) :
    ∃ fst',
      Reaches c.ctx
          (seqs
            [.bin c.baseSlot .add c.alo c.blo, .bin (c.baseSlot + 3) .ult (.slot c.baseSlot) c.alo,
              .bin (c.baseSlot + 4) .add c.ahi c.bhi,
              .bin (c.baseSlot + 5) .ult (.slot (c.baseSlot + 4)) c.ahi,
              .bin (c.baseSlot + 1) .add (.slot (c.baseSlot + 4)) (.slot (c.baseSlot + 3)),
              .bin (c.baseSlot + 6) .ult (.slot (c.baseSlot + 1)) (.slot (c.baseSlot + 4)),
              .bin (c.baseSlot + 2) .bor (.slot (c.baseSlot + 5)) (.slot (c.baseSlot + 6))])
          c.fst fst' ∧
        ComputedWide c.baseSlot (c.baseSlot + 1) (c.baseSlot + 2) c.fst fst' res := by
  have hx := ready.lhsLt
  have hy := ready.rhsLt
  obtain ⟨exact, hApp⟩ := checked_apply h (by simpa [Scalar.size] using hx)
  obtain rfl := hApp.onAdd rfl
  refine
    ⟨_,
      Reaches.seqs_cons (Reaches.bin (ctx := c.ctx) c.fst c.baseSlot .add c.alo c.blo)
        (Reaches.seqs_cons
          (Reaches.bin (ctx := c.ctx) _ (c.baseSlot + 3) .ult (.slot c.baseSlot) c.alo)
          (Reaches.seqs_cons (Reaches.bin (ctx := c.ctx) _ (c.baseSlot + 4) .add c.ahi c.bhi)
            (Reaches.seqs_cons
              (Reaches.bin (ctx := c.ctx) _ (c.baseSlot + 5) .ult (.slot (c.baseSlot + 4)) c.ahi)
              (Reaches.seqs_cons
                (Reaches.bin (ctx := c.ctx) _ (c.baseSlot + 1) .add (.slot (c.baseSlot + 4))
                  (.slot (c.baseSlot + 3)))
                (Reaches.seqs_cons
                  (Reaches.bin (ctx := c.ctx) _ (c.baseSlot + 6) .ult (.slot (c.baseSlot + 1))
                    (.slot (c.baseSlot + 4)))
                  (Reaches.bin (ctx := c.ctx) _ (c.baseSlot + 2) .bor (.slot (c.baseSlot + 5))
                    (.slot (c.baseSlot + 6)))))))),
      ⟨fun j lt => by simp (disch := omega) [ite_eq_right], rfl, ⟨rfl, rfl, rfl⟩, ?_⟩⟩
  simp (disch := omega) [Operand.eval_set_above ready.aloB, Operand.eval_set_above ready.ahiB,
    Operand.eval_set_above ready.bhiB, ready.halo, ready.hahi, ready.hblo, ready.hbhi,
    Flat.BinOp.eval, BitVec.ofNat_add_ofNat]
  have hlo :
    BitVec.ofNat 32 (c.lhsVal % 2 ^ 32 + c.rhsVal % 2 ^ 32) =
      BitVec.ofNat 32 ((c.lhsVal + c.rhsVal) % 2 ^ 32) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofNat]
  have hhiEq :
    BitVec.ofNat 32 (c.lhsVal / 2 ^ 32 + c.rhsVal / 2 ^ 32) +
        (if (c.lhsVal + c.rhsVal) % 2 ^ 32 < c.lhsVal % 2 ^ 32 then (1#32 : BitVec 32) else 0#32) =
      BitVec.ofNat 32 ((c.lhsVal + c.rhsVal) / 2 ^ 32) := by
    apply BitVec.eq_of_toNat_eq
    split <;> simp [BitVec.toNat_add, BitVec.toNat_ofNat] <;> omega
  rcases hApp.outcome with ⟨lt, rfl⟩ | ⟨ge, rfl⟩
  · simp only [Scalar.size] at lt
    refine .inl ⟨c.lhsVal + c.rhsVal, rfl, lt, ?_, hlo, hhiEq⟩
    refine ⟨by omega, ?_⟩
    split <;>
      simp only [show (1#32 : BitVec 32).toNat = 1 by decide,
        show (0#32 : BitVec 32).toNat = 0 by decide] <;>
      omega
  · simp only [Scalar.size] at ge
    refine .inr ⟨rfl, ?_⟩
    intro hc1_0
    by_cases h1 : (c.lhsVal / 2 ^ 32 + c.rhsVal / 2 ^ 32) % 2 ^ 32 < c.lhsVal / 2 ^ 32
    · omega
    · have hltSum : (c.lhsVal + c.rhsVal) % 2 ^ 32 < c.lhsVal % 2 ^ 32 := by omega
      simp only [hltSum, ↓reduceIte, show (1#32 : BitVec 32).toNat = 1 by decide]
      omega

/-- High 32-bit limb of non-underflowing 64-bit subtraction matches `(x - y) / 2 ^ 32`. -/
private theorem sub_wide_hi_bv {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (hle : y ≤ x) :
    BitVec.ofNat 32 (x / 2 ^ 32) - BitVec.ofNat 32 (y / 2 ^ 32) -
        (if x % 2 ^ 32 < y % 2 ^ 32 then (1 : BitVec 32) else 0) =
      BitVec.ofNat 32 ((x - y) / 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  have h1 :
    (BitVec.ofNat 32 (x / 2 ^ 32) - BitVec.ofNat 32 (y / 2 ^ 32)).toNat =
      (2 ^ 32 + x / 2 ^ 32 - y / 2 ^ 32) % 2 ^ 32 := by
    simp [BitVec.toNat_sub, Nat.mod_eq_of_lt (show x / 2 ^ 32 < 2 ^ 32 by omega),
      Nat.mod_eq_of_lt (show y / 2 ^ 32 < 2 ^ 32 by omega)]
    omega
  rw [BitVec.toNat_sub, h1]
  by_cases hxb : x % 2 ^ 32 < y % 2 ^ 32 <;> simp [hxb, BitVec.toNat_ofNat] <;> omega

/-- Evaluates checked 64-bit subtraction on a 32-bit target into slots `baseSlot`, `baseSlot + 1`,
and `baseSlot + 2`. -/
private theorem compute_sub_wide {c : WideOpCtx} {res : Val}
    (ready : ComputeReadyWide c.fst c.alo c.ahi c.blo c.bhi c.lhsVal c.rhsVal c.baseSlot)
    (h : CheckedOp.apply .w32 .sub .u64 c.lhsVal c.rhsVal = some res) :
    ∃ fst',
      Reaches c.ctx
          (seqs
            [.bin (c.baseSlot + 3) .ult c.alo c.blo, .bin c.baseSlot .sub c.alo c.blo,
              .bin (c.baseSlot + 1) .sub c.ahi c.bhi,
              .bin (c.baseSlot + 1) .sub (.slot (c.baseSlot + 1)) (.slot (c.baseSlot + 3)),
              .bin (c.baseSlot + 4) .ult c.ahi c.bhi, .bin (c.baseSlot + 5) .eq c.ahi c.bhi,
              .bin (c.baseSlot + 6) .band (.slot (c.baseSlot + 5)) (.slot (c.baseSlot + 3)),
              .bin (c.baseSlot + 2) .bor (.slot (c.baseSlot + 4)) (.slot (c.baseSlot + 6))])
          c.fst fst' ∧
        ComputedWide c.baseSlot (c.baseSlot + 1) (c.baseSlot + 2) c.fst fst' res := by
  have hx := ready.lhsLt
  have hy := ready.rhsLt
  obtain ⟨exact, hApp⟩ := checked_apply h (by simpa [Scalar.size] using hx)
  refine
    ⟨_,
      Reaches.seqs_cons (Reaches.bin (ctx := c.ctx) c.fst (c.baseSlot + 3) .ult c.alo c.blo)
        (Reaches.seqs_cons (Reaches.bin (ctx := c.ctx) _ c.baseSlot .sub c.alo c.blo)
          (Reaches.seqs_cons (Reaches.bin (ctx := c.ctx) _ (c.baseSlot + 1) .sub c.ahi c.bhi)
            (Reaches.seqs_cons
              (Reaches.bin (ctx := c.ctx) _ (c.baseSlot + 1) .sub (.slot (c.baseSlot + 1))
                (.slot (c.baseSlot + 3)))
              (Reaches.seqs_cons (Reaches.bin (ctx := c.ctx) _ (c.baseSlot + 4) .ult c.ahi c.bhi)
                (Reaches.seqs_cons (Reaches.bin (ctx := c.ctx) _ (c.baseSlot + 5) .eq c.ahi c.bhi)
                  (Reaches.seqs_cons
                    (Reaches.bin (ctx := c.ctx) _ (c.baseSlot + 6) .band (.slot (c.baseSlot + 5))
                      (.slot (c.baseSlot + 3)))
                    (Reaches.bin (ctx := c.ctx) _ (c.baseSlot + 2) .bor (.slot (c.baseSlot + 4))
                      (.slot (c.baseSlot + 6))))))))),
      ⟨fun j lt => by simp (disch := omega) [ite_eq_right], rfl, ⟨rfl, rfl, rfl⟩, ?_⟩⟩
  simp (disch := omega) [Operand.eval_set_above ready.aloB, Operand.eval_set_above ready.ahiB,
    Operand.eval_set_above ready.bloB, Operand.eval_set_above ready.bhiB, ready.halo, ready.hahi,
    ready.hblo, ready.hbhi, Flat.BinOp.eval,
    Nat.mod_eq_of_lt (show c.lhsVal % 2 ^ 32 < 2 ^ 32 from Nat.mod_lt _ (by decide)),
    Nat.mod_eq_of_lt (show c.rhsVal % 2 ^ 32 < 2 ^ 32 from Nat.mod_lt _ (by decide)),
    Nat.mod_eq_of_lt (show c.lhsVal / 2 ^ 32 < 2 ^ 32 by omega),
    Nat.mod_eq_of_lt (show c.rhsVal / 2 ^ 32 < 2 ^ 32 by omega),
    ofNat_eq_iff _ _ (show c.lhsVal / 2 ^ 32 < 2 ^ 32 by omega)
        (show c.rhsVal / 2 ^ 32 < 2 ^ 32 by omega)]
  rcases hApp.onSub rfl with ⟨le, rfl⟩ | ⟨lt, rfl⟩
  · rcases hApp.outcome with ⟨lt, rfl⟩ | ⟨ge, rfl⟩
    · have hbad :
        ((if c.lhsVal / 2 ^ 32 = c.rhsVal / 2 ^ 32 then (1 : BitVec 32) else 0) &&&
            (if c.lhsVal % 2 ^ 32 < c.rhsVal % 2 ^ 32 then (1 : BitVec 32) else 0)) =
          0 := by
        by_cases heq : c.lhsVal / 2 ^ 32 = c.rhsVal / 2 ^ 32
        · simp [heq, show ¬(c.lhsVal % 2 ^ 32 < c.rhsVal % 2 ^ 32) by omega]
        · simp [heq]
      refine .inl ⟨c.lhsVal - c.rhsVal, rfl, lt, ⟨by omega, hbad⟩, ?_, sub_wide_hi_bv hx hy le⟩
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_sub, Nat.mod_eq_of_lt (show c.lhsVal % 2 ^ 32 < 2 ^ 32 by omega),
        Nat.mod_eq_of_lt (show c.rhsVal % 2 ^ 32 < 2 ^ 32 by omega)]
      omega
    · simp only [Scalar.size] at ge
      omega
  · refine .inr ⟨rfl, ?_⟩
    by_cases hlt : c.lhsVal / 2 ^ 32 < c.rhsVal / 2 ^ 32
    · intro h0
      omega
    · have hEq : c.lhsVal / 2 ^ 32 = c.rhsVal / 2 ^ 32 := by omega
      have hBrw : c.lhsVal % 2 ^ 32 < c.rhsVal % 2 ^ 32 := by omega
      simp [hEq, hBrw]

/-- Post-state of the arithmetic prefix of 64-bit checked multiplication on a 32-bit target. This is
proof-only evidence. -/
private structure MulWideArithOut (c : WideOpCtx) (st9 : Flat.State 32) : Prop where
  /-- prefix statements reach `st9` -/
  reach :
    Reaches c.ctx
      (seqs
        [.bin c.baseSlot .mul c.alo c.blo, .bin (c.baseSlot + 3) .mulhu c.alo c.blo,
          .bin (c.baseSlot + 4) .mul c.alo c.bhi, .bin (c.baseSlot + 5) .mulhu c.alo c.bhi,
          .bin (c.baseSlot + 6) .mul c.ahi c.blo, .bin (c.baseSlot + 7) .mulhu c.ahi c.blo,
          .bin (c.baseSlot + 8) .add (.slot (c.baseSlot + 3)) (.slot (c.baseSlot + 4)),
          .bin (c.baseSlot + 9) .ult (.slot (c.baseSlot + 8)) (.slot (c.baseSlot + 3)),
          .bin (c.baseSlot + 1) .add (.slot (c.baseSlot + 8)) (.slot (c.baseSlot + 6)),
          .bin (c.baseSlot + 10) .ult (.slot (c.baseSlot + 1)) (.slot (c.baseSlot + 8))])
      c.fst st9
  /-- slots below `c.baseSlot` are preserved -/
  pre : ∀ j < c.baseSlot, st9.frame.slots j = c.fst.frame.slots j
  /-- frame data address is preserved -/
  dataAddr : st9.frame.dataAddr = c.fst.frame.dataAddr
  /-- memory is preserved -/
  mem : st9.mem = c.fst.mem
  /-- world is preserved -/
  world : st9.world = c.fst.world
  /-- cost is preserved -/
  cost : st9.cost = c.fst.cost
  /-- low result slot holds `x0 * y0` -/
  slotLo : st9.frame.slots c.baseSlot = BitVec.ofNat 32 ((c.lhsVal % 2 ^ 32) * (c.rhsVal % 2 ^ 32))
  /-- high result slot holds `(p0h + p1l) % 2 ^ 32 + p2l` -/
  slotHi :
    st9.frame.slots (c.baseSlot + 1) =
      BitVec.ofNat 32
        (((c.lhsVal % 2 ^ 32) * (c.rhsVal % 2 ^ 32) / 2 ^ 32 +
              (c.lhsVal % 2 ^ 32) * (c.rhsVal / 2 ^ 32) % 2 ^ 32) %
            2 ^ 32 +
          (c.lhsVal / 2 ^ 32) * (c.rhsVal % 2 ^ 32) % 2 ^ 32)
  /-- slot `baseSlot + 5` holds `x0 * y1 / 2 ^ 32` -/
  slot5 :
    st9.frame.slots (c.baseSlot + 5) =
      BitVec.ofNat 32 ((c.lhsVal % 2 ^ 32) * (c.rhsVal / 2 ^ 32) / 2 ^ 32)
  /-- slot `baseSlot + 7` holds `x1 * y0 / 2 ^ 32` -/
  slot7 :
    st9.frame.slots (c.baseSlot + 7) =
      BitVec.ofNat 32 ((c.lhsVal / 2 ^ 32) * (c.rhsVal % 2 ^ 32) / 2 ^ 32)
  /-- slot `baseSlot + 9` holds carry flag 1 -/
  slot9 :
    st9.frame.slots (c.baseSlot + 9) =
      BitVec.ofNat 32
        (if
            (c.lhsVal % 2 ^ 32) * (c.rhsVal % 2 ^ 32) / 2 ^ 32 +
                (c.lhsVal % 2 ^ 32) * (c.rhsVal / 2 ^ 32) % 2 ^ 32 ≥
              2 ^ 32 then
          1
        else 0)
  /-- slot `baseSlot + 10` holds carry flag 2 -/
  slot10 :
    st9.frame.slots (c.baseSlot + 10) =
      BitVec.ofNat 32
        (if
            ((c.lhsVal % 2 ^ 32) * (c.rhsVal % 2 ^ 32) / 2 ^ 32 +
                    (c.lhsVal % 2 ^ 32) * (c.rhsVal / 2 ^ 32) % 2 ^ 32) %
                  2 ^ 32 +
                (c.lhsVal / 2 ^ 32) * (c.rhsVal % 2 ^ 32) % 2 ^ 32 ≥
              2 ^ 32 then
          1
        else 0)

/-- Frame after the first six multiply instructions of 64-bit checked multiplication. -/
private def mulWidePartialFrame (c : WideOpCtx) : Flat.Frame 32 :=
  let f0 :=
    c.fst.frame.set c.baseSlot
      (Flat.BinOp.mul.eval (c.alo.eval c.fst.frame) (c.blo.eval c.fst.frame))
  let f1 := f0.set (c.baseSlot + 3) (Flat.BinOp.mulhu.eval (c.alo.eval f0) (c.blo.eval f0))
  let f2 := f1.set (c.baseSlot + 4) (Flat.BinOp.mul.eval (c.alo.eval f1) (c.bhi.eval f1))
  let f3 := f2.set (c.baseSlot + 5) (Flat.BinOp.mulhu.eval (c.alo.eval f2) (c.bhi.eval f2))
  let f4 := f3.set (c.baseSlot + 6) (Flat.BinOp.mul.eval (c.ahi.eval f3) (c.blo.eval f3))
  f4.set (c.baseSlot + 7) (Flat.BinOp.mulhu.eval (c.ahi.eval f4) (c.blo.eval f4))

/-- Slot values produced by `mulWidePartialFrame`. This is proof-only evidence. -/
private structure MulWidePartials (c : WideOpCtx) : Prop where
  /-- slots below `c.baseSlot` are unchanged -/
  pre : ∀ j < c.baseSlot, (mulWidePartialFrame c).slots j = c.fst.frame.slots j
  /-- slot `baseSlot` holds `x0 * y0` -/
  prodLo :
    (mulWidePartialFrame c).slots c.baseSlot =
      BitVec.ofNat 32 ((c.lhsVal % 2 ^ 32) * (c.rhsVal % 2 ^ 32))
  /-- slot `baseSlot + 3` holds `x0 * y0 / 2 ^ 32` -/
  prodLoHi :
    (mulWidePartialFrame c).slots (c.baseSlot + 3) =
      BitVec.ofNat 32 ((c.lhsVal % 2 ^ 32) * (c.rhsVal % 2 ^ 32) / 2 ^ 32)
  /-- slot `baseSlot + 4` holds `x0 * y1` -/
  cross1Lo :
    (mulWidePartialFrame c).slots (c.baseSlot + 4) =
      BitVec.ofNat 32 ((c.lhsVal % 2 ^ 32) * (c.rhsVal / 2 ^ 32))
  /-- slot `baseSlot + 5` holds `x0 * y1 / 2 ^ 32` -/
  cross1Hi :
    (mulWidePartialFrame c).slots (c.baseSlot + 5) =
      BitVec.ofNat 32 ((c.lhsVal % 2 ^ 32) * (c.rhsVal / 2 ^ 32) / 2 ^ 32)
  /-- slot `baseSlot + 6` holds `x1 * y0` -/
  cross2Lo :
    (mulWidePartialFrame c).slots (c.baseSlot + 6) =
      BitVec.ofNat 32 ((c.lhsVal / 2 ^ 32) * (c.rhsVal % 2 ^ 32))
  /-- slot `baseSlot + 7` holds `x1 * y0 / 2 ^ 32` -/
  cross2Hi :
    (mulWidePartialFrame c).slots (c.baseSlot + 7) =
      BitVec.ofNat 32 ((c.lhsVal / 2 ^ 32) * (c.rhsVal % 2 ^ 32) / 2 ^ 32)

/-- Verifies the partial-product slots written by `mulWidePartialFrame`. -/
private theorem mulWidePartials_ok {c : WideOpCtx}
    (ready : ComputeReadyWide c.fst c.alo c.ahi c.blo c.bhi c.lhsVal c.rhsVal c.baseSlot) :
    MulWidePartials c := by
  have hx := ready.lhsLt
  have hy := ready.rhsLt
  have hx0 : c.lhsVal % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hy0 : c.rhsVal % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hx1 : c.lhsVal / 2 ^ 32 < 2 ^ 32 := by omega
  have hy1 : c.rhsVal / 2 ^ 32 < 2 ^ 32 := by omega
  refine ⟨fun j lt => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp (disch := omega) [mulWidePartialFrame, Frame.set_slots, ite_eq_right,
      Operand.eval_set_above ready.aloB, Operand.eval_set_above ready.ahiB,
      Operand.eval_set_above ready.bloB, Operand.eval_set_above ready.bhiB, ready.halo, ready.hahi,
      ready.hblo, ready.hbhi, Flat.BinOp.eval, BitVec.ofNat_mul_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hx0, Nat.mod_eq_of_lt hy0, Nat.mod_eq_of_lt hx1, Nat.mod_eq_of_lt hy1]

/-- Frame after the ten-instruction arithmetic prefix of 64-bit checked multiplication. -/
private def mulWideArithFrame (c : WideOpCtx) : Flat.Frame 32 :=
  let f5 := mulWidePartialFrame c
  let f6 :=
    f5.set (c.baseSlot + 8)
      (Flat.BinOp.add.eval (f5.slots (c.baseSlot + 3)) (f5.slots (c.baseSlot + 4)))
  let f7 :=
    f6.set (c.baseSlot + 9)
      (Flat.BinOp.ult.eval (f6.slots (c.baseSlot + 8)) (f6.slots (c.baseSlot + 3)))
  let f8 :=
    f7.set (c.baseSlot + 1)
      (Flat.BinOp.add.eval (f7.slots (c.baseSlot + 8)) (f7.slots (c.baseSlot + 6)))
  f8.set (c.baseSlot + 10)
    (Flat.BinOp.ult.eval (f8.slots (c.baseSlot + 1)) (f8.slots (c.baseSlot + 8)))

/-- High limb and carry slot values produced by `mulWideArithFrame`. -/
private theorem mulWideArith_slots {c : WideOpCtx} (part : MulWidePartials c) :
    (mulWideArithFrame c).slots (c.baseSlot + 1) =
        BitVec.ofNat 32
          (((c.lhsVal % 2 ^ 32) * (c.rhsVal % 2 ^ 32) / 2 ^ 32 +
                (c.lhsVal % 2 ^ 32) * (c.rhsVal / 2 ^ 32) % 2 ^ 32) %
              2 ^ 32 +
            (c.lhsVal / 2 ^ 32) * (c.rhsVal % 2 ^ 32) % 2 ^ 32) ∧
      (mulWideArithFrame c).slots (c.baseSlot + 9) =
        BitVec.ofNat 32
          (if
              (c.lhsVal % 2 ^ 32) * (c.rhsVal % 2 ^ 32) / 2 ^ 32 +
                  (c.lhsVal % 2 ^ 32) * (c.rhsVal / 2 ^ 32) % 2 ^ 32 ≥
                2 ^ 32 then
            1
          else 0) ∧
      (mulWideArithFrame c).slots (c.baseSlot + 10) =
        BitVec.ofNat 32
          (if
              ((c.lhsVal % 2 ^ 32) * (c.rhsVal % 2 ^ 32) / 2 ^ 32 +
                      (c.lhsVal % 2 ^ 32) * (c.rhsVal / 2 ^ 32) % 2 ^ 32) %
                    2 ^ 32 +
                  (c.lhsVal / 2 ^ 32) * (c.rhsVal % 2 ^ 32) % 2 ^ 32 ≥
                2 ^ 32 then
            1
          else 0) := by
  have hp0h : (c.lhsVal % 2 ^ 32) * (c.rhsVal % 2 ^ 32) / 2 ^ 32 < 2 ^ 32 := by
    have :=
      Nat.mul_le_mul (show c.lhsVal % 2 ^ 32 ≤ 2 ^ 32 - 1 by omega)
        (show c.rhsVal % 2 ^ 32 ≤ 2 ^ 32 - 1 by omega)
    omega
  refine ⟨?_, ?_, ?_⟩
  · simp (disch := omega) only [mulWideArithFrame, Frame.set_slots, ite_eq_right, ↓reduceIte,
      part.prodLoHi, part.cross1Lo, part.cross2Lo, Flat.BinOp.eval, BitVec.ofNat_add_ofNat]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_add_mod]
  · simp (disch := omega) only [mulWideArithFrame, Frame.set_slots, ite_eq_right, ↓reduceIte,
      part.prodLoHi, part.cross1Lo, Flat.BinOp.eval, BitVec.ofNat_add_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hp0h]
    split <;> split <;>
      first
      | rfl
      | omega
  · simp (disch := omega) only [mulWideArithFrame, Frame.set_slots, ite_eq_right, ↓reduceIte,
      part.prodLoHi, part.cross1Lo, part.cross2Lo, Flat.BinOp.eval, BitVec.ofNat_add_ofNat,
      BitVec.toNat_ofNat]
    split <;> split <;>
      first
      | rfl
      | omega

/-- Evaluates the arithmetic prefix of 64-bit checked multiplication on a 32-bit target. -/
private theorem compute_mul_wide_arith {c : WideOpCtx}
    (ready : ComputeReadyWide c.fst c.alo c.ahi c.blo c.bhi c.lhsVal c.rhsVal c.baseSlot) :
    ∃ st9, MulWideArithOut c st9 := by
  have part := mulWidePartials_ok ready
  obtain ⟨hSlotHi, hSlot9, hSlot10⟩ := mulWideArith_slots part
  have hEx1 :
    execPure c.fst.frame
        (seqs
          [.bin c.baseSlot .mul c.alo c.blo, .bin (c.baseSlot + 3) .mulhu c.alo c.blo,
            .bin (c.baseSlot + 4) .mul c.alo c.bhi, .bin (c.baseSlot + 5) .mulhu c.alo c.bhi,
            .bin (c.baseSlot + 6) .mul c.ahi c.blo, .bin (c.baseSlot + 7) .mulhu c.ahi c.blo]) =
      some (mulWidePartialFrame c) := by
    simp only [mulWidePartialFrame, execPure, seqs, Option.bind_some]
  have hEx2 :
    execPure (mulWidePartialFrame c)
        (seqs
          [.bin (c.baseSlot + 8) .add (.slot (c.baseSlot + 3)) (.slot (c.baseSlot + 4)),
            .bin (c.baseSlot + 9) .ult (.slot (c.baseSlot + 8)) (.slot (c.baseSlot + 3)),
            .bin (c.baseSlot + 1) .add (.slot (c.baseSlot + 8)) (.slot (c.baseSlot + 6)),
            .bin (c.baseSlot + 10) .ult (.slot (c.baseSlot + 1)) (.slot (c.baseSlot + 8))]) =
      some (mulWideArithFrame c) := by
    simp only [mulWideArithFrame, execPure, seqs, Option.bind_some]
    rfl
  refine
    ⟨{ c.fst with frame := mulWideArithFrame c },
      Reaches.seqs_append (Reaches.of_execPure hEx1) (Reaches.of_execPure hEx2), fun j lt => by
      simp (disch := omega) only [mulWideArithFrame, Frame.set_slots, ite_eq_right, part.pre j lt],
      rfl, rfl, rfl, rfl, by
      simp (disch := omega) only [mulWideArithFrame, Frame.set_slots, ite_eq_right, part.prodLo],
      hSlotHi, by
      simp (disch := omega) only [mulWideArithFrame, Frame.set_slots, ite_eq_right, part.cross1Hi],
      by
      simp (disch := omega) only [mulWideArithFrame, Frame.set_slots, ite_eq_right, part.cross2Hi],
      hSlot9, hSlot10⟩

/-- Five 0/1 overflow flags produced by 64-bit checked multiplication. This is data. -/
private structure MulFlag5 where
  /-- both high limbs nonzero -/
  bothHi : Nat
  /-- high half of `x0 * y1` nonzero -/
  hi1 : Nat
  /-- high half of `x1 * y0` nonzero -/
  hi2 : Nat
  /-- first middle-limb carry -/
  carry1 : Nat
  /-- second middle-limb carry -/
  carry2 : Nat

/-- Computes the five 0/1 overflow flags for 64-bit multiplication of `x` and `y`. -/
private def mulWideFlags (x y : Nat) : MulFlag5 :=
  let x0 := x % 2 ^ 32
  let x1 := x / 2 ^ 32
  let y0 := y % 2 ^ 32
  let y1 := y / 2 ^ 32
  let p0h := x0 * y0 / 2 ^ 32
  let p1l := x0 * y1 % 2 ^ 32
  let p1h := x0 * y1 / 2 ^ 32
  let p2l := x1 * y0 % 2 ^ 32
  let p2h := x1 * y0 / 2 ^ 32
  { bothHi := if x1 ≠ 0 ∧ y1 ≠ 0 then 1 else 0
    hi1 := if p1h ≠ 0 then 1 else 0
    hi2 := if p2h ≠ 0 then 1 else 0
    carry1 := if p0h + p1l ≥ 2 ^ 32 then 1 else 0
    carry2 := if (p0h + p1l) % 2 ^ 32 + p2l ≥ 2 ^ 32 then 1 else 0 }

/-- Bitwise OR of all five overflow flags in a `MulFlag5`. -/
private def MulFlag5.orMask (f : MulFlag5) : Nat :=
  f.bothHi ||| f.hi1 ||| f.hi2 ||| f.carry1 ||| f.carry2

/-- Each flag in a `MulFlag5` is either `0` or `1`. This is proof-only evidence. -/
private structure MulFlag5Bits (f : MulFlag5) : Prop where
  /-- `bothHi` is 0 or 1 -/
  hBoth : f.bothHi = 0 ∨ f.bothHi = 1
  /-- `hi1` is 0 or 1 -/
  hHi1 : f.hi1 = 0 ∨ f.hi1 = 1
  /-- `hi2` is 0 or 1 -/
  hHi2 : f.hi2 = 0 ∨ f.hi2 = 1
  /-- `carry1` is 0 or 1 -/
  hCarry1 : f.carry1 = 0 ∨ f.carry1 = 1
  /-- `carry2` is 0 or 1 -/
  hCarry2 : f.carry2 = 0 ∨ f.carry2 = 1

/-- All five overflow flags in a `MulFlag5` are zero. This is proof-only evidence. -/
private structure MulFlag5Zero (f : MulFlag5) : Prop where
  /-- `bothHi` is zero -/
  hBoth : f.bothHi = 0
  /-- `hi1` is zero -/
  hHi1 : f.hi1 = 0
  /-- `hi2` is zero -/
  hHi2 : f.hi2 = 0
  /-- `carry1` is zero -/
  hCarry1 : f.carry1 = 0
  /-- `carry2` is zero -/
  hCarry2 : f.carry2 = 0

/-- Five 0/1 flags whose bitwise OR is zero in `BitVec 32` are all zero. -/
private theorem bit_or5_eq_zero {f : MulFlag5} (bits : MulFlag5Bits f)
    (h : BitVec.ofNat 32 f.orMask = 0) : MulFlag5Zero f := by
  have hNat := congrArg BitVec.toNat h
  simp only [MulFlag5.orMask, BitVec.toNat_ofNat] at hNat
  rcases bits.hBoth with h1 | h1 <;> rcases bits.hHi1 with h2 | h2 <;>
    rcases bits.hHi2 with h3 | h3 <;>
    rcases bits.hCarry1 with h4 | h4 <;>
    rcases bits.hCarry2 with h5 | h5 <;>
    simp [h1, h2, h3, h4, h5] at hNat
  exact ⟨h1, h2, h3, h4, h5⟩

/-- Product decomposition of two 64-bit numbers into their 32-bit limbs. -/
private theorem mul_limb_decomp (x y : Nat) :
    x * y =
      (x % 2 ^ 32) * (y % 2 ^ 32) +
        2 ^ 32 * ((x % 2 ^ 32) * (y / 2 ^ 32) + (x / 2 ^ 32) * (y % 2 ^ 32)) +
        2 ^ 64 * ((x / 2 ^ 32) * (y / 2 ^ 32)) := by
  have hxEq : x = x % 2 ^ 32 + 2 ^ 32 * (x / 2 ^ 32) := by omega
  have hyEq : y = y % 2 ^ 32 + 2 ^ 32 * (y / 2 ^ 32) := by omega
  have h64 : 2 ^ 32 * 2 ^ 32 = 2 ^ 64 := by decide
  have ha : x % 2 ^ 32 * (2 ^ 32 * (y / 2 ^ 32)) = 2 ^ 32 * (x % 2 ^ 32 * (y / 2 ^ 32)) := by ac_rfl
  have hb : 2 ^ 32 * (x / 2 ^ 32) * (y % 2 ^ 32) = 2 ^ 32 * (x / 2 ^ 32 * (y % 2 ^ 32)) := by ac_rfl
  have hc :
    2 ^ 32 * (x / 2 ^ 32) * (2 ^ 32 * (y / 2 ^ 32)) = 2 ^ 64 * (x / 2 ^ 32 * (y / 2 ^ 32)) := by
    calc
      2 ^ 32 * (x / 2 ^ 32) * (2 ^ 32 * (y / 2 ^ 32)) =
          (2 ^ 32 * 2 ^ 32) * (x / 2 ^ 32 * (y / 2 ^ 32)) :=
        by ac_rfl
      _ = 2 ^ 64 * (x / 2 ^ 32 * (y / 2 ^ 32)) := by rw [h64]
  calc
    x * y = (x % 2 ^ 32 + 2 ^ 32 * (x / 2 ^ 32)) * (y % 2 ^ 32 + 2 ^ 32 * (y / 2 ^ 32)) := by
      rw [← hxEq, ← hyEq]
    _ =
        (x % 2 ^ 32) * (y % 2 ^ 32) +
          2 ^ 32 * ((x % 2 ^ 32) * (y / 2 ^ 32) + (x / 2 ^ 32) * (y % 2 ^ 32)) +
          2 ^ 64 * ((x / 2 ^ 32) * (y / 2 ^ 32)) :=
      by
      simp only [Nat.mul_add, Nat.add_mul, ha, hb, hc]
      omega

/-- Postcondition for non-overflowing 64-bit checked multiplication limbs and flags. This is
proof-only evidence. -/
private structure MulWideFitOut (x y : Nat) : Prop where
  /-- combined overflow flag mask is zero -/
  flagZero : BitVec.ofNat 32 (mulWideFlags x y).orMask = 0
  /-- low 32-bit limb matches `(x * y) % 2 ^ 32` -/
  loEq : BitVec.ofNat 32 ((x % 2 ^ 32) * (y % 2 ^ 32)) = BitVec.ofNat 32 ((x * y) % 2 ^ 32)
  /-- high 32-bit limb matches `(x * y) / 2 ^ 32` -/
  hiEq :
    BitVec.ofNat 32
        (((x % 2 ^ 32) * (y % 2 ^ 32) / 2 ^ 32 + (x % 2 ^ 32) * (y / 2 ^ 32) % 2 ^ 32) % 2 ^ 32 +
          (x / 2 ^ 32) * (y % 2 ^ 32) % 2 ^ 32) =
      BitVec.ofNat 32 ((x * y) / 2 ^ 32)

/-- When `x * y < 2 ^ 64`, all five overflow flags vanish and the computed limbs equal `x * y`. -/
private theorem compute_mul_wide_fit {x y : Nat} (lt : x * y < 2 ^ 64) : MulWideFitOut x y := by
  have hDecomp := mul_limb_decomp x y
  have hMulLo : (x % 2 ^ 32) * (y % 2 ^ 32) % 2 ^ 32 = (x * y) % 2 ^ 32 := by
    rw [hDecomp, show (2 ^ 64 : Nat) = 2 ^ 32 * 2 ^ 32 by decide]
    omega
  have hMulHi :
    (x % 2 ^ 32) * (y % 2 ^ 32) / 2 ^ 32 + (x % 2 ^ 32) * (y / 2 ^ 32) % 2 ^ 32 +
        (x / 2 ^ 32) * (y % 2 ^ 32) % 2 ^ 32 +
        2 ^ 32 *
          ((x % 2 ^ 32) * (y / 2 ^ 32) / 2 ^ 32 + (x / 2 ^ 32) * (y % 2 ^ 32) / 2 ^ 32 +
            (x / 2 ^ 32) * (y / 2 ^ 32)) =
      (x * y) / 2 ^ 32 := by
    rw [hDecomp]
    omega
  have hx1y1 : (x / 2 ^ 32) * (y / 2 ^ 32) = 0 := by omega
  have h1h : (x % 2 ^ 32) * (y / 2 ^ 32) / 2 ^ 32 = 0 := by omega
  have h2h : (x / 2 ^ 32) * (y % 2 ^ 32) / 2 ^ 32 = 0 := by omega
  have hBoth0 : (mulWideFlags x y).bothHi = 0 := by
    rcases Nat.mul_eq_zero.1 hx1y1 with h0 | h0 <;> simp [mulWideFlags, h0]
  have hC1 : (mulWideFlags x y).carry1 = 0 := by
    dsimp only [mulWideFlags]
    split <;> omega
  have hC2 : (mulWideFlags x y).carry2 = 0 := by
    dsimp only [mulWideFlags]
    split <;> omega
  refine ⟨?_, ?_, ?_⟩
  · rw [MulFlag5.orMask, hBoth0, hC1, hC2]
    simp [mulWideFlags, h1h, h2h]
  · apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofNat, hMulLo]
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    rw [← hMulHi, h1h, h2h, hx1y1]
    omega

/-- When `2 ^ 64 ≤ x * y`, at least one of the five multiplication overflow flags is nonzero. -/
private theorem compute_mul_wide_overflow {x y : Nat} (ge : 2 ^ 64 ≤ x * y) :
    BitVec.ofNat 32 (mulWideFlags x y).orMask ≠ 0 := by
  intro h0
  have hBits : MulFlag5Bits (mulWideFlags x y) :=
    ⟨by
      dsimp only [mulWideFlags]
      split <;> omega, by
      dsimp only [mulWideFlags]
      split <;> omega, by
      dsimp only [mulWideFlags]
      split <;> omega, by
      dsimp only [mulWideFlags]
      split <;> omega, by
      dsimp only [mulWideFlags]
      split <;> omega⟩
  have hZ := bit_or5_eq_zero hBits h0
  have hBoth := hZ.hBoth
  have hHi1 := hZ.hHi1
  have hHi2 := hZ.hHi2
  have hC1 := hZ.hCarry1
  have hC2 := hZ.hCarry2
  simp only [mulWideFlags, ite_eq_right_iff, Nat.one_ne_zero, imp_false, Decidable.not_not, not_and,
    ge_iff_le, Nat.not_le] at hBoth hHi1 hHi2 hC1 hC2
  have hX1Y1 : (x / 2 ^ 32) * (y / 2 ^ 32) = 0 := by
    by_cases hX : x / 2 ^ 32 = 0
    · simp [hX]
    · simp [hBoth hX]
  have hDecomp := mul_limb_decomp x y
  have hx0y1 :
    (x % 2 ^ 32) * (y / 2 ^ 32) =
      (x % 2 ^ 32) * (y / 2 ^ 32) % 2 ^ 32 + 2 ^ 32 * ((x % 2 ^ 32) * (y / 2 ^ 32) / 2 ^ 32) := by
    omega
  have hx1y0 :
    (x / 2 ^ 32) * (y % 2 ^ 32) =
      (x / 2 ^ 32) * (y % 2 ^ 32) % 2 ^ 32 + 2 ^ 32 * ((x / 2 ^ 32) * (y % 2 ^ 32) / 2 ^ 32) := by
    omega
  have hx0y0 :
    (x % 2 ^ 32) * (y % 2 ^ 32) =
      (x % 2 ^ 32) * (y % 2 ^ 32) % 2 ^ 32 + 2 ^ 32 * ((x % 2 ^ 32) * (y % 2 ^ 32) / 2 ^ 32) := by
    omega
  rw [hDecomp, hx0y1, hx1y0, hx0y0, hHi1, hHi2, hX1Y1] at ge
  omega

/-- Evaluating `Flat.BinOp.ne` against `0#32` produces `1` for any nonzero 32-bit natural. -/
private theorem bv32_ne_zero_eval {u : Nat} (hu : u < 2 ^ 32) :
    Flat.BinOp.eval .ne (BitVec.ofNat 32 u) 0#32 = BitVec.ofNat 32 (if u ≠ 0 then 1 else 0) := by
  simp only [Flat.BinOp.eval]
  by_cases h : u = 0
  · simp [h]
  · simp only [h, ne_eq, not_false_eq_true, ↓reduceIte]
    have hNeBv : BitVec.ofNat 32 u ≠ 0#32 := fun heq => by
      have hN := congrArg BitVec.toNat heq
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu] at hN
      exact h hN
    simp [hNeBv]

/-- Frame produced by the nine-instruction overflow-flag suffix of 64-bit checked multiplication. -/
private def mulWideFlagFrame (c : WideOpCtx) (f9 : Flat.Frame 32) : Flat.Frame 32 :=
  let f10 := f9.set (c.baseSlot + 11) (Flat.BinOp.ne.eval (c.ahi.eval f9) 0#32)
  let f11 := f10.set (c.baseSlot + 12) (Flat.BinOp.ne.eval (c.bhi.eval f10) 0#32)
  let f12 :=
    f11.set (c.baseSlot + 13)
      (Flat.BinOp.band.eval (f11.slots (c.baseSlot + 11)) (f11.slots (c.baseSlot + 12)))
  let f13 := f12.set (c.baseSlot + 14) (Flat.BinOp.ne.eval (f12.slots (c.baseSlot + 5)) 0#32)
  let f14 := f13.set (c.baseSlot + 15) (Flat.BinOp.ne.eval (f13.slots (c.baseSlot + 7)) 0#32)
  let f15 :=
    f14.set (c.baseSlot + 2)
      (Flat.BinOp.bor.eval (f14.slots (c.baseSlot + 13)) (f14.slots (c.baseSlot + 14)))
  let f16 :=
    f15.set (c.baseSlot + 2)
      (Flat.BinOp.bor.eval (f15.slots (c.baseSlot + 2)) (f15.slots (c.baseSlot + 15)))
  let f17 :=
    f16.set (c.baseSlot + 2)
      (Flat.BinOp.bor.eval (f16.slots (c.baseSlot + 2)) (f16.slots (c.baseSlot + 9)))
  f17.set (c.baseSlot + 2)
    (Flat.BinOp.bor.eval (f17.slots (c.baseSlot + 2)) (f17.slots (c.baseSlot + 10)))

/-- Evaluates the overflow-flag suffix of 64-bit checked multiplication on `st9`. -/
private theorem compute_mul_wide_flags {c : WideOpCtx} {st9 : Flat.State 32}
    (ready : ComputeReadyWide c.fst c.alo c.ahi c.blo c.bhi c.lhsVal c.rhsVal c.baseSlot)
    (arith : MulWideArithOut c st9) :
    execPure st9.frame
          (seqs
            [.bin (c.baseSlot + 11) .ne c.ahi (.imm 0), .bin (c.baseSlot + 12) .ne c.bhi (.imm 0),
              .bin (c.baseSlot + 13) .band (.slot (c.baseSlot + 11)) (.slot (c.baseSlot + 12)),
              .bin (c.baseSlot + 14) .ne (.slot (c.baseSlot + 5)) (.imm 0),
              .bin (c.baseSlot + 15) .ne (.slot (c.baseSlot + 7)) (.imm 0),
              .bin (c.baseSlot + 2) .bor (.slot (c.baseSlot + 13)) (.slot (c.baseSlot + 14)),
              .bin (c.baseSlot + 2) .bor (.slot (c.baseSlot + 2)) (.slot (c.baseSlot + 15)),
              .bin (c.baseSlot + 2) .bor (.slot (c.baseSlot + 2)) (.slot (c.baseSlot + 9)),
              .bin (c.baseSlot + 2) .bor (.slot (c.baseSlot + 2)) (.slot (c.baseSlot + 10))]) =
        some (mulWideFlagFrame c st9.frame) ∧
      (mulWideFlagFrame c st9.frame).slots (c.baseSlot + 2) =
        BitVec.ofNat 32 (mulWideFlags c.lhsVal c.rhsVal).orMask := by
  have hx := ready.lhsLt
  have hy := ready.rhsLt
  have hx1 : c.lhsVal / 2 ^ 32 < 2 ^ 32 := by omega
  have hy1 : c.rhsVal / 2 ^ 32 < 2 ^ 32 := by omega
  have hp1h : (c.lhsVal % 2 ^ 32) * (c.rhsVal / 2 ^ 32) / 2 ^ 32 < 2 ^ 32 := by
    have :=
      Nat.mul_le_mul (show c.lhsVal % 2 ^ 32 ≤ 2 ^ 32 - 1 by omega)
        (show c.rhsVal / 2 ^ 32 ≤ 2 ^ 32 - 1 by omega)
    omega
  have hp2h : (c.lhsVal / 2 ^ 32) * (c.rhsVal % 2 ^ 32) / 2 ^ 32 < 2 ^ 32 := by
    have :=
      Nat.mul_le_mul (show c.lhsVal / 2 ^ 32 ≤ 2 ^ 32 - 1 by omega)
        (show c.rhsVal % 2 ^ 32 ≤ 2 ^ 32 - 1 by omega)
    omega
  have hahi9 : c.ahi.eval st9.frame = BitVec.ofNat 32 (c.lhsVal / 2 ^ 32) := by
    cases hA : c.ahi with
    | imm _ => simpa [hA] using ready.hahi
    | slot s =>
      have hEval := ready.hahi
      simp only [hA, Flat.Operand.eval] at hEval ⊢
      rw [arith.pre s (ready.ahiB s hA), hEval]
  have hbhi9 : c.bhi.eval st9.frame = BitVec.ofNat 32 (c.rhsVal / 2 ^ 32) := by
    cases hB : c.bhi with
    | imm _ => simpa [hB] using ready.hbhi
    | slot s =>
      have hEval := ready.hbhi
      simp only [hB, Flat.Operand.eval] at hEval ⊢
      rw [arith.pre s (ready.bhiB s hB), hEval]
  have hBand :
    Flat.BinOp.eval .band (BitVec.ofNat 32 (if c.lhsVal / 2 ^ 32 ≠ 0 then 1 else 0))
        (BitVec.ofNat 32 (if c.rhsVal / 2 ^ 32 ≠ 0 then 1 else 0)) =
      BitVec.ofNat 32 (mulWideFlags c.lhsVal c.rhsVal).bothHi := by
    by_cases hx1z : c.lhsVal / 2 ^ 32 = 0 <;> by_cases hy1z : c.rhsVal / 2 ^ 32 = 0 <;>
      simp [mulWideFlags, Flat.BinOp.eval, hx1z, hy1z]
  refine ⟨?_, ?_⟩
  · simp only [mulWideFlagFrame, execPure, seqs, Option.bind_some]
    rfl
  simp (disch := omega) only [mulWideFlagFrame, Frame.set_slots, ite_eq_right, ↓reduceIte,
    Operand.eval_set_above ready.bhiB, hahi9, hbhi9, bv32_ne_zero_eval hx1, bv32_ne_zero_eval hy1,
    hBand, arith.slot5, arith.slot7, arith.slot9, arith.slot10, bv32_ne_zero_eval hp1h,
    bv32_ne_zero_eval hp2h]
  simp only [Flat.BinOp.eval, BitVec.ofNat_or, MulFlag5.orMask, mulWideFlags]

/-- Evaluates checked 64-bit multiplication on a 32-bit target into slots `baseSlot`,
`baseSlot + 1`, and `baseSlot + 2`. -/
private theorem compute_mul_wide {c : WideOpCtx} {res : Val}
    (ready : ComputeReadyWide c.fst c.alo c.ahi c.blo c.bhi c.lhsVal c.rhsVal c.baseSlot)
    (h : CheckedOp.apply .w32 .mul .u64 c.lhsVal c.rhsVal = some res) :
    ∃ fst',
      Reaches c.ctx
          (seqs
            [.bin c.baseSlot .mul c.alo c.blo, .bin (c.baseSlot + 3) .mulhu c.alo c.blo,
              .bin (c.baseSlot + 4) .mul c.alo c.bhi, .bin (c.baseSlot + 5) .mulhu c.alo c.bhi,
              .bin (c.baseSlot + 6) .mul c.ahi c.blo, .bin (c.baseSlot + 7) .mulhu c.ahi c.blo,
              .bin (c.baseSlot + 8) .add (.slot (c.baseSlot + 3)) (.slot (c.baseSlot + 4)),
              .bin (c.baseSlot + 9) .ult (.slot (c.baseSlot + 8)) (.slot (c.baseSlot + 3)),
              .bin (c.baseSlot + 1) .add (.slot (c.baseSlot + 8)) (.slot (c.baseSlot + 6)),
              .bin (c.baseSlot + 10) .ult (.slot (c.baseSlot + 1)) (.slot (c.baseSlot + 8)),
              .bin (c.baseSlot + 11) .ne c.ahi (.imm 0), .bin (c.baseSlot + 12) .ne c.bhi (.imm 0),
              .bin (c.baseSlot + 13) .band (.slot (c.baseSlot + 11)) (.slot (c.baseSlot + 12)),
              .bin (c.baseSlot + 14) .ne (.slot (c.baseSlot + 5)) (.imm 0),
              .bin (c.baseSlot + 15) .ne (.slot (c.baseSlot + 7)) (.imm 0),
              .bin (c.baseSlot + 2) .bor (.slot (c.baseSlot + 13)) (.slot (c.baseSlot + 14)),
              .bin (c.baseSlot + 2) .bor (.slot (c.baseSlot + 2)) (.slot (c.baseSlot + 15)),
              .bin (c.baseSlot + 2) .bor (.slot (c.baseSlot + 2)) (.slot (c.baseSlot + 9)),
              .bin (c.baseSlot + 2) .bor (.slot (c.baseSlot + 2)) (.slot (c.baseSlot + 10))])
          c.fst fst' ∧
        ComputedWide c.baseSlot (c.baseSlot + 1) (c.baseSlot + 2) c.fst fst' res := by
  obtain ⟨exact, hApp⟩ :=
    checked_apply h (by simpa [Scalar.size, Width.bits, Width.w32] using ready.lhsLt)
  obtain rfl := hApp.onMul rfl
  obtain ⟨st9, arith⟩ := compute_mul_wide_arith ready
  obtain ⟨hexTail, hf18⟩ := compute_mul_wide_flags ready arith
  let st18 : Flat.State 32 := { st9 with frame := mulWideFlagFrame c st9.frame }
  have hpre : ∀ j < c.baseSlot, st18.frame.slots j = c.fst.frame.slots j := fun j lt => by
    refine (execPure_slots hexTail ?_).trans (arith.pre j lt)
    simp [pureWrites, seqs]
    omega
  have hReach := Reaches.seqs_append arith.reach (Reaches.of_execPure hexTail)
  refine
    ⟨st18, by simpa [seqs] using hReach,
      ⟨hpre, (execPure_dataAddr hexTail).trans arith.dataAddr, ⟨arith.mem, arith.world, arith.cost⟩,
        ?_⟩⟩
  have hLo18 :
    st18.frame.slots c.baseSlot = BitVec.ofNat 32 ((c.lhsVal % 2 ^ 32) * (c.rhsVal % 2 ^ 32)) :=
    (execPure_slots hexTail (by simp [pureWrites, seqs])).trans arith.slotLo
  have hHi18 :
    st18.frame.slots (c.baseSlot + 1) =
      BitVec.ofNat 32
        (((c.lhsVal % 2 ^ 32) * (c.rhsVal % 2 ^ 32) / 2 ^ 32 +
              (c.lhsVal % 2 ^ 32) * (c.rhsVal / 2 ^ 32) % 2 ^ 32) %
            2 ^ 32 +
          (c.lhsVal / 2 ^ 32) * (c.rhsVal % 2 ^ 32) % 2 ^ 32) :=
    (execPure_slots hexTail (by simp [pureWrites, seqs])).trans arith.slotHi
  rw [hLo18, hHi18, show st18.frame.slots (c.baseSlot + 2) = _ from hf18]
  rcases by simpa [Scalar.size] using hApp.outcome with ⟨lt, rfl⟩ | ⟨ge, rfl⟩
  · have hFit := compute_mul_wide_fit lt
    exact
      .inl
        ⟨c.lhsVal * c.rhsVal, rfl, by simpa [Scalar.size] using lt, hFit.flagZero, hFit.loEq,
          hFit.hiEq⟩
  · exact .inr ⟨rfl, compute_mul_wide_overflow ge⟩

/-- On a 32-bit target, `Result () u64` occupies 16 bytes. -/
private theorem result_size_wide : Ty.size .w32 (.result .unit .u64) = 16 := by decide

/-- On a 32-bit target, the `u64` payload of `Result () u64` begins at byte offset 8. -/
private theorem result_payload_wide :
    Layout.payloadOffset .w32 (TyList.shapes .w32 (.cons .u64 (.cons .unit .nil))) = 8 := by decide

/-- Parameters for writing a 64-bit checked arithmetic `Result` on a 32-bit target. This is data. -/
private structure WideTailCtx where
  /-- 32-bit Flat execution context -/
  ctx : Flat.Ctx 32
  /-- state before writing the `Result` -/
  fst : Flat.State 32
  /-- path-to-home map -/
  homeOf : Path → Option PathHome
  /-- expected `Result` value -/
  res : Val
  /-- low value slot -/
  rlo : Nat
  /-- high value slot -/
  rhi : Nat
  /-- overflow flag slot -/
  bad : Nat
  /-- destination address slot -/
  addr : Nat
  /-- byte offset from `addr` -/
  off : Nat

/-- Evidence for `checked_tail_wide`. Proof-only evidence. -/
private structure WideTailReq (c : WideTailCtx) : Prop where
  /-- `rlo`, `rhi`, and `bad` reflect `c.res` -/
  result :
    (∃ n,
        c.res = .ok (.u64 n) ∧
          n < 2 ^ 64 ∧
          c.fst.frame.slots c.bad = 0 ∧
          c.fst.frame.slots c.rlo = BitVec.ofNat 32 (n % 2 ^ 32) ∧
          c.fst.frame.slots c.rhi = BitVec.ofNat 32 (n / 2 ^ 32)) ∨
      (c.res = .err .unit ∧ c.fst.frame.slots c.bad ≠ 0)
  /-- 16-byte destination range fits in 32-bit address space -/
  fits : (c.fst.frame.slots c.addr).toNat + c.off + 16 ≤ 2 ^ 32
  /-- 16-byte destination range is writable -/
  writable : c.fst.mem.writable ((c.fst.frame.slots c.addr).toNat + c.off) 16 = true

/-- Frame and region invariants for a 4-byte store in `checked_tail_wide`. Proof-only evidence. -/
private structure WideStoreStep (c : WideTailCtx) (st : Flat.State 32) (k : Nat) : Prop where
  /-- frame matches `c.fst.frame` -/
  frameEq : st.frame = c.fst.frame
  /-- memory regions match `c.fst.mem.regions` -/
  regionsEq : st.mem.regions = c.fst.mem.regions
  /-- 4-byte store stays within the 16-byte result -/
  inRange : k + 4 ≤ 16

/-- One 4-byte store inside `checked_tail_wide`. -/
private theorem checked_tail_wide_store {c : WideTailCtx} (req : WideTailReq c) {st : Flat.State 32}
    {k : Nat} {src : Flat.Operand} (step : WideStoreStep c st k) :
    Reaches c.ctx (.store .w4 (.slot c.addr) (c.off + k) src) st
      { st with
        mem :=
          st.mem.writeNat ((c.fst.frame.slots c.addr).toNat + c.off + k) 4
            (src.eval st.frame).toNat } := by
  have hFits := req.fits
  have hIn := step.inRange
  simpa [Nat.add_assoc, Flat.Width.bytes] using
    Reaches.store (ctx := c.ctx) (st := st) (base := .slot c.addr) (offset := c.off + k) (src :=
      src) (width := .w4)
      (effectiveAddr_ofNat (base := (c.fst.frame.slots c.addr).toNat) (by omega)
        (by simp [step.frameEq]))
      (by
        simpa [Memory.writable, step.regionsEq, Nat.add_assoc, Flat.Width.bytes] using
          writable_within req.writable (start := k) (len := 4) hIn)

/-- Zero-initializing the four 4-byte words of a wide `Result` writes sixteen zero bytes. -/
private theorem checked_tail_wide_zero {c : WideTailCtx} (req : WideTailReq c) :
    Reaches c.ctx
      (seqs
        [.store .w4 (.slot c.addr) (c.off + 0) (.imm 0),
          .store .w4 (.slot c.addr) (c.off + 4) (.imm 0),
          .store .w4 (.slot c.addr) (c.off + 8) (.imm 0),
          .store .w4 (.slot c.addr) (c.off + 12) (.imm 0)])
      c.fst
      { c.fst with
        mem :=
          c.fst.mem.writeBytes ((c.fst.frame.slots c.addr).toNat + c.off)
            (Memory.natBytes 0 4 ++ Memory.natBytes 0 4 ++ Memory.natBytes 0 4 ++
              Memory.natBytes 0 4) } := by
  have z :=
    Reaches.seqs_cons (checked_tail_wide_store req (k := 0) (src := .imm 0) ⟨rfl, rfl, by decide⟩)
      (Reaches.seqs_cons
        (checked_tail_wide_store req (k := 4) (src := .imm 0)
          ⟨rfl, by simp [Memory.writeNat, Memory.writeBytes], by decide⟩)
        (Reaches.seqs_cons (ss := [_])
          (checked_tail_wide_store req (k := 8) (src := .imm 0)
            ⟨rfl, by simp [Memory.writeNat, Memory.writeBytes], by decide⟩)
          (checked_tail_wide_store req (k := 12) (src := .imm 0)
            ⟨rfl, by simp [Memory.writeNat, Memory.writeBytes], by decide⟩)))
  have app1 :=
    writeBytes_append c.fst.mem ((c.fst.frame.slots c.addr).toNat + c.off) (Memory.natBytes 0 4)
      (Memory.natBytes 0 4)
  have app2 :=
    writeBytes_append c.fst.mem ((c.fst.frame.slots c.addr).toNat + c.off)
      (Memory.natBytes 0 4 ++ Memory.natBytes 0 4) (Memory.natBytes 0 4)
  have app3 :=
    writeBytes_append c.fst.mem ((c.fst.frame.slots c.addr).toNat + c.off)
      (Memory.natBytes 0 4 ++ Memory.natBytes 0 4 ++ Memory.natBytes 0 4) (Memory.natBytes 0 4)
  simp only [Memory.natBytes_length, List.length_append] at app1 app2 app3
  simpa only [Operand.eval_imm, BitVec.toNat_ofNat, Nat.zero_mod, Flat.Width.bytes, Nat.add_zero,
    Memory.writeNat, app1, app2, app3] using z

/-- Splits `Memory.natBytes n 8` into its low and high 4-byte halves. -/
private theorem natBytes_8_split (n : Nat) :
    Memory.natBytes n 8 = Memory.natBytes (n % 2 ^ 32) 4 ++ Memory.natBytes (n / 2 ^ 32) 4 := by
  rw [show (8 : Nat) = 4 + 4 from rfl, natBytes_add,
    natBytes_mod 32 (Or.inl rfl) n 4 (Nat.le_refl 4), show (256 : Nat) ^ 4 = 2 ^ 32 by decide]

/-- Non-overflow branch evidence for `checked_tail_wide_ok`. Proof-only evidence. -/
private structure WideTailOk (c : WideTailCtx) (n : Nat) : Prop where
  /-- expected `Result` is `ok n` -/
  resEq : c.res = .ok (.u64 n)
  /-- 64-bit value fits in `u64` -/
  inRange : n < 2 ^ 64
  /-- overflow flag slot is zero -/
  badZero : c.fst.frame.slots c.bad = 0
  /-- low word slot holds `n % 2 ^ 32` -/
  loWord : c.fst.frame.slots c.rlo = BitVec.ofNat 32 (n % 2 ^ 32)
  /-- high word slot holds `n / 2 ^ 32` -/
  hiWord : c.fst.frame.slots c.rhi = BitVec.ofNat 32 (n / 2 ^ 32)

/-- Completes `checked_tail_wide` in the non-overflow (`ok`) branch. -/
private theorem checked_tail_wide_ok {c : WideTailCtx} (req : WideTailReq c) {n : Nat}
    (ok : WideTailOk c n) :
    ∃ enc,
      Ty.encodeIn .w32 c.homeOf (.result .unit .u64) c.res = some enc ∧
        Reaches c.ctx
          (seqs
            [seqs
                [.store .w4 (.slot c.addr) (c.off + 0) (.imm 0),
                  .store .w4 (.slot c.addr) (c.off + 4) (.imm 0),
                  .store .w4 (.slot c.addr) (c.off + 8) (.imm 0),
                  .store .w4 (.slot c.addr) (c.off + 12) (.imm 0)],
              .ite (.slot c.bad) (.store .w4 (.slot c.addr) c.off (.imm 1))
                (seqs
                  [.store .w4 (.slot c.addr) c.off (.imm 0),
                    seqs
                      [.store .w4 (.slot c.addr) (c.off + 8 + 0) (.slot c.rlo),
                        .store .w4 (.slot c.addr) (c.off + 8 + 4) (.slot c.rhi)]])])
          c.fst
          { c.fst with
            mem := c.fst.mem.writeBytes ((c.fst.frame.slots c.addr).toNat + c.off) enc } := by
  have nlt := ok.inRange
  have zero4 : Memory.natBytes 0 4 = Layout.zeros 4 := by decide
  have hEnc :
    Ty.encodeIn .w32 c.homeOf (.result .unit .u64) c.res =
      some (Memory.natBytes 0 4 ++ Layout.zeros 4 ++ Memory.natBytes n 8) := by
    rw [ok.resEq]
    simp [Ty.encodeIn, Ty.encode, nlt, Scalar.size, TyList.encodeAtIn, Layout.enumBytes,
      Memory.natBytes_length, Layout.zeros, Width.bytes, Width.w32, Scalar.bytes]
    rfl
  refine ⟨_, hEnc, ?_⟩
  let base := (c.fst.frame.slots c.addr).toNat + c.off
  let z16 :=
    Memory.natBytes 0 4 ++ Memory.natBytes 0 4 ++ Memory.natBytes 0 4 ++ Memory.natBytes 0 4
  let stZ : Flat.State 32 := { c.fst with mem := c.fst.mem.writeBytes base z16 }
  have t0 :=
    checked_tail_wide_store req (st := stZ) (k := 0) (src := .imm 0)
      ⟨rfl, by simp [stZ, Memory.writeBytes], by decide⟩
  let st0 := { stZ with mem := stZ.mem.writeNat (base + 0) 4 0 }
  have t1 :=
    checked_tail_wide_store req (st := st0) (k := 8) (src := .slot c.rlo)
      ⟨rfl, by simp [st0, stZ, Memory.writeNat, Memory.writeBytes], by decide⟩
  let st1 := { st0 with mem := st0.mem.writeNat (base + 8) 4 (c.fst.frame.slots c.rlo).toNat }
  have t2 :=
    checked_tail_wide_store req (st := st1) (k := 12) (src := .slot c.rhi)
      ⟨rfl, by simp [st1, st0, stZ, Memory.writeNat, Memory.writeBytes], by decide⟩
  have t :=
    Reaches.seqs_cons (ss := [_]) (checked_tail_wide_zero req)
      (Reaches.ite_false (cond := .slot c.bad) (a := .store .w4 (.slot c.addr) c.off (.imm 1))
        (by simpa using ok.badZero)
        (Reaches.seqs_cons (ss := [_]) (by simpa [stZ, base, z16] using t0)
          (Reaches.seqs_cons (ss := [_]) (by simpa [stZ, st0, base, z16, Nat.add_assoc] using t1)
            (by simpa [stZ, st0, st1, base, z16, seqs, Nat.add_assoc] using t2))))
  simp only [ok.loWord, ok.hiWord, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show n % 2 ^ 32 < 2 ^ 32 from Nat.mod_lt _ (by decide)),
    Nat.mod_eq_of_lt (show n / 2 ^ 32 < 2 ^ 32 by omega), Memory.writeNat, ← Nat.add_assoc] at t
  have w0 :=
    writeBytes_inside c.fst.mem ((c.fst.frame.slots c.addr).toNat + c.off) 0 z16
      (Memory.natBytes 0 4) (by simp [z16, Memory.natBytes_length])
  have w8 :=
    writeBytes_inside c.fst.mem ((c.fst.frame.slots c.addr).toNat + c.off) 8
      (z16.take 0 ++ Memory.natBytes 0 4 ++ z16.drop (0 + (Memory.natBytes 0 4).length))
      (Memory.natBytes (n % 2 ^ 32) 4) (by simp [z16, Memory.natBytes_length])
  have w12 :=
    writeBytes_inside c.fst.mem ((c.fst.frame.slots c.addr).toNat + c.off) 12
      ((z16.take 0 ++ Memory.natBytes 0 4 ++ z16.drop (0 + (Memory.natBytes 0 4).length)).take 8 ++
        Memory.natBytes (n % 2 ^ 32) 4 ++
        (z16.take 0 ++ Memory.natBytes 0 4 ++ z16.drop (0 + (Memory.natBytes 0 4).length)).drop
          (8 + (Memory.natBytes (n % 2 ^ 32) 4).length))
      (Memory.natBytes (n / 2 ^ 32) 4) (by simp [z16, Memory.natBytes_length])
  simp only [Nat.add_zero, z16, List.append_assoc] at w0 w8 w12
  rw [w0, w8, w12] at t
  rw [natBytes_8_split n]
  simpa [seqs, zero4, Layout.zeros, Memory.natBytes_length, List.drop_append, List.take_append,
    List.drop_of_length_le
        (by simp [Memory.natBytes_length] : 8 ≥ (Memory.natBytes (n % 2 ^ 32) 4).length),
    List.append_assoc] using t

/-- Writes the 16-byte `Result` encoding after a 64-bit checked operation on a 32-bit target. -/
private theorem checked_tail_wide {c : WideTailCtx} (req : WideTailReq c) :
    ∃ enc,
      Ty.encodeIn .w32 c.homeOf (.result .unit .u64) c.res = some enc ∧
        Reaches c.ctx
          (seqs
            [seqs
                [.store .w4 (.slot c.addr) (c.off + 0) (.imm 0),
                  .store .w4 (.slot c.addr) (c.off + 4) (.imm 0),
                  .store .w4 (.slot c.addr) (c.off + 8) (.imm 0),
                  .store .w4 (.slot c.addr) (c.off + 12) (.imm 0)],
              .ite (.slot c.bad) (.store .w4 (.slot c.addr) c.off (.imm 1))
                (seqs
                  [.store .w4 (.slot c.addr) c.off (.imm 0),
                    seqs
                      [.store .w4 (.slot c.addr) (c.off + 8 + 0) (.slot c.rlo),
                        .store .w4 (.slot c.addr) (c.off + 8 + 4) (.slot c.rhi)]])])
          c.fst
          { c.fst with
            mem := c.fst.mem.writeBytes ((c.fst.frame.slots c.addr).toNat + c.off) enc } := by
  rcases req.result with ⟨n, hOkRaw⟩ | ⟨hRes, badNe⟩
  · have hOk : WideTailOk c n := by
      revert hOkRaw
      simpa only [and_imp] using @WideTailOk.mk c n
    exact checked_tail_wide_ok req hOk
  · have hEnc :
      Ty.encodeIn .w32 c.homeOf (.result .unit .u64) c.res =
        some (Memory.natBytes 1 4 ++ Layout.zeros 12) := by
      rw [hRes]
      simp [Ty.encodeIn, TyList.encodeAtIn, Layout.enumBytes, Memory.natBytes, Layout.zeros,
        Width.bytes, Width.w32]
      rfl
    refine ⟨_, hEnc, ?_⟩
    let base := (c.fst.frame.slots c.addr).toNat + c.off
    let z16 :=
      Memory.natBytes 0 4 ++ Memory.natBytes 0 4 ++ Memory.natBytes 0 4 ++ Memory.natBytes 0 4
    let stZ : Flat.State 32 := { c.fst with mem := c.fst.mem.writeBytes base z16 }
    have t0 :=
      checked_tail_wide_store req (st := stZ) (k := 0) (src := .imm 1)
        ⟨rfl, by simp [stZ, Memory.writeBytes], by decide⟩
    have t :=
      Reaches.seqs_cons (ss := [_]) (checked_tail_wide_zero req)
        (Reaches.ite_true (cond := .slot c.bad) (b :=
          seqs
            [.store .w4 (.slot c.addr) c.off (.imm 0),
              seqs
                [.store .w4 (.slot c.addr) (c.off + 8 + 0) (.slot c.rlo),
                  .store .w4 (.slot c.addr) (c.off + 8 + 4) (.slot c.rhi)]])
          (by simpa using badNe) (by simpa [stZ, base, z16] using t0))
    simp only [Memory.writeNat] at t
    have w0 :=
      writeBytes_inside c.fst.mem ((c.fst.frame.slots c.addr).toNat + c.off) 0 z16
        (Memory.natBytes 1 4) (by simp [z16, Memory.natBytes_length])
    simp only [Nat.add_zero, z16, List.append_assoc] at w0
    rw [w0] at t
    rw [show Memory.natBytes 0 4 ++ (Memory.natBytes 0 4 ++ Memory.natBytes 0 4) = Layout.zeros 12
        by decide] at t
    simpa [seqs, Layout.zeros, List.drop_append] using t

/-- Parameters shared across the wide and narrow simulation proofs of `checked_sim`. This is
data. -/
private structure CheckedSimCtx (width : Width) where
  /-- run parameters -/
  run : Run width
  /-- lowered expression metadata -/
  low : Lowered
  /-- type-checked expression metadata -/
  chk : Checked
  /-- Core state before the expression -/
  st : State
  /-- Flat state before the expression -/
  fst : Flat.State width.bits
  /-- checked operation -/
  op : CheckedOp
  /-- checked scalar type -/
  ty : Scalar
  /-- left operand atom -/
  lhs : Atom
  /-- right operand atom -/
  rhs : Atom
  /-- left evaluated scalar value -/
  lhsVal : Nat
  /-- right evaluated scalar value -/
  rhsVal : Nat
  /-- evaluated `Result` value -/
  res : Val

/-- Evidence shared across the wide and narrow simulation proofs of `checked_sim`. This is
proof-only evidence. -/
private structure CheckedSimReq {width : Width} (c : CheckedSimCtx width) : Prop where
  /-- simulation invariant and lowering hypotheses before the expression -/
  before : Before c.run c.low c.chk (.checked c.op c.ty c.lhs c.rhs) c.st c.fst
  /-- checked type is `Result () ty` -/
  chkTy : c.chk.ty = some (.result .unit (.scalar c.ty))
  /-- left atom evaluates to `c.lhsVal` -/
  lhsEval : Atom.evalScalar width c.st.cells c.ty c.lhs = some c.lhsVal
  /-- right atom evaluates to `c.rhsVal` -/
  rhsEval : Atom.evalScalar width c.st.cells c.ty c.rhs = some c.rhsVal
  /-- checked operation yields `c.res` -/
  applied : c.op.apply width c.ty c.lhsVal c.rhsVal = some c.res

/-- Unpacked `AtomWideRun` fields with named projections. This is proof-only evidence. -/
private structure WideAtomEval (run : Run .w32) (alloc : Alloc) (code : Flat.Stmt)
    (lo hi : Flat.Operand) (fst fst' : Flat.State 32) (n : Nat) : Prop where
  /-- atom code reaches `fst'` -/
  reach : Reaches run.flat code fst fst'
  /-- atom code touches only temporaries above `alloc` -/
  fresh : OnlyFresh alloc fst fst'
  /-- low operand holds `n % 2 ^ 32` -/
  loVal : lo.eval fst'.frame = BitVec.ofNat 32 (n % 2 ^ 32)
  /-- high operand holds `n / 2 ^ 32` -/
  hiVal : hi.eval fst'.frame = BitVec.ofNat 32 (n / 2 ^ 32)

/-- Parameters for unpacking an `AtomWideRun` conjunction. This is data. -/
private structure WideAtomRunCtx where
  /-- run parameters -/
  run : Run .w32
  /-- allocator state before the atom -/
  alloc : Alloc
  /-- lowered atom statement -/
  code : Flat.Stmt
  /-- low-word operand -/
  lo : Flat.Operand
  /-- high-word operand -/
  hi : Flat.Operand
  /-- evaluated 64-bit natural value -/
  val : Nat
  /-- Flat state before the atom -/
  fst : Flat.State 32
  /-- Flat state after the atom -/
  fst' : Flat.State 32

/-- Unpacks an `AtomWideRun` conjunction into a `WideAtomEval` structure. -/
private theorem WideAtomEval.of_run {a : WideAtomRunCtx}
    (h : AtomWideRun (width := .w32) a.run a.alloc a.code a.lo a.hi a.val a.fst a.fst') :
    WideAtomEval a.run a.alloc a.code a.lo a.hi a.fst a.fst' a.val := by
  have h' :
    Reaches a.run.flat a.code a.fst a.fst' ∧
      OnlyFresh a.alloc a.fst a.fst' ∧
      a.lo.eval a.fst'.frame = BitVec.ofNat 32 (a.val % 2 ^ 32) ∧
      a.hi.eval a.fst'.frame = BitVec.ofNat 32 (a.val / 2 ^ 32) :=
    h
  revert h'
  simpa only [and_imp] using @WideAtomEval.mk a.run a.alloc a.code a.lo a.hi a.fst a.fst' a.val

/-- Data for the memory-destination branch of `checked_sim_wide`. This is data. -/
private structure WideMemCtx where
  /-- shared checked-operation context -/
  base : CheckedSimCtx .w32
  /-- left atom lowered code -/
  lhsCode : Flat.Stmt
  /-- left atom low operand -/
  alo : Flat.Operand
  /-- left atom high operand -/
  ahi : Flat.Operand
  /-- allocator after left atom -/
  afterLhs : Alloc
  /-- right atom lowered code -/
  rhsCode : Flat.Stmt
  /-- right atom low operand -/
  blo : Flat.Operand
  /-- right atom high operand -/
  bhi : Flat.Operand
  /-- allocator after right atom -/
  afterRhs : Alloc
  /-- Flat state after both atoms -/
  fst₂ : Flat.State 32
  /-- destination address slot -/
  addr : Nat
  /-- destination byte offset -/
  off : Nat

/-- Evidence for `checked_sim_wide_mem`. This is proof-only evidence. -/
private structure WideMemReq (w : WideMemCtx) : Prop where
  /-- shared checked-operation requirements -/
  req : CheckedSimReq w.base
  /-- destination is `.mem w.addr w.off` -/
  destEq : w.base.low.dest = .mem w.addr w.off
  /-- scalar type is `u64` -/
  tyEq : w.base.ty = .u64
  /-- left atom lowered -/
  low₁ :
    atomWide w.base.low.scope w.base.lhs w.base.low.before =
      .ok ((w.lhsCode, w.alo, w.ahi), w.afterLhs)
  /-- right atom lowered -/
  low₂ :
    atomWide w.base.low.scope w.base.rhs w.afterLhs = .ok ((w.rhsCode, w.blo, w.bhi), w.afterRhs)
  /-- evaluating both atoms touches only temporaries -/
  fresh : OnlyFresh w.base.low.before { w.base.fst with cost := w.base.fst.cost + 1 } w.fst₂
  /-- prepends both atoms' code to any continuation from `w.fst₂` -/
  reach :
    ∀ s₁ s₂,
      Reaches w.base.run.flat s₁ w.fst₂ s₂ →
        Reaches w.base.run.flat (seqs [w.lhsCode, w.rhsCode, s₁])
          { w.base.fst with cost := w.base.fst.cost + 1 } s₂
  /-- wide operands are ready in `w.fst₂` -/
  computeReady :
    ComputeReadyWide w.fst₂ w.alo w.ahi w.blo w.bhi w.base.lhsVal w.base.rhsVal w.afterRhs.nextSlot

/-- Computation code and post-state passed to `checked_sim_wide_finish`. This is data. -/
private structure WideFinishData where
  /-- wide checked computation statement -/
  compCode : Flat.Stmt
  /-- Flat state after the computation -/
  fst₃ : Flat.State 32

/-- Obligations for `checked_sim_wide_finish`. This is proof-only evidence. -/
private structure WideFinishReq (w : WideMemCtx) (d : WideFinishData) : Prop where
  /-- allocator grew from `w.afterRhs` to `w.base.low.after` -/
  grow : Alloc.Grows w.afterRhs w.base.low.after
  /-- computation statement reaches `d.fst₃` -/
  compReach : Reaches w.base.run.flat d.compCode w.fst₂ d.fst₃
  /-- computation satisfies `ComputedWide` -/
  computed :
    ComputedWide w.afterRhs.nextSlot (w.afterRhs.nextSlot + 1) (w.afterRhs.nextSlot + 2) w.fst₂
      d.fst₃ w.base.res
  /-- overall lowered statement matches tick, atoms, computation, and wide tail -/
  codeEq :
    w.base.low.code =
      seqs
        [.tick 1, w.lhsCode, w.rhsCode, d.compCode,
          seqs
            [.store .w4 (.slot w.addr) (w.off + 0) (.imm 0),
              .store .w4 (.slot w.addr) (w.off + 4) (.imm 0),
              .store .w4 (.slot w.addr) (w.off + 8) (.imm 0),
              .store .w4 (.slot w.addr) (w.off + 12) (.imm 0)],
          .ite (.slot (w.afterRhs.nextSlot + 2)) (.store .w4 (.slot w.addr) w.off (.imm 1))
            (seqs
              [.store .w4 (.slot w.addr) w.off (.imm 0),
                seqs
                  [.store .w4 (.slot w.addr) (w.off + 8 + 0) (.slot w.afterRhs.nextSlot),
                    .store .w4 (.slot w.addr) (w.off + 8 + 4) (.slot (w.afterRhs.nextSlot + 1))]])]

/-- Finishes storing the computed wide result into memory in `checked_sim_wide_mem`. -/
private theorem checked_sim_wide_finish {w : WideMemCtx} {d : WideFinishData} (h : WideMemReq w)
    (fin : WideFinishReq w d) :
    ∃ fuel,
      Finish w.base.run w.base.low.scope w.base.low.before w.base.chk.ty w.base.low.dest w.base.fst
        ⟨.normal w.base.res, w.base.st.tick⟩
        (Flat.exec w.base.run.flat fuel w.base.low.code w.base.fst) := by
  have start := h.req.before.start h.req.chkTy
  have g₁ :=
    grows_atomWide w.base.low.scope w.base.lhs w.base.low.before (w.lhsCode, w.alo, w.ahi)
      w.afterLhs h.low₁
  have g₂ :=
    grows_atomWide w.base.low.scope w.base.rhs w.afterLhs (w.rhsCode, w.blo, w.bhi) w.afterRhs
      h.low₂
  have hDest := start.dest
  rw [h.destEq] at hDest
  have addrBelow : w.addr < w.afterRhs.nextSlot :=
    Nat.lt_of_lt_of_le (hDest.reads w.addr (by simp [destReads])) (g₁.trans g₂).slots
  have hChkTy : w.base.chk.ty = some (.result .unit .u64) := by simpa [h.tyEq] using h.req.chkTy
  rw [fin.codeEq]
  refine
    h.req.before.stores (v := w.base.res) hChkTy h.fresh ⟨g₁.trans g₂, fin.grow⟩ (by simp)
      fun ready => ?_
  rw [h.destEq] at ready ⊢
  have hPos : 0 < Ty.size .w32 (.result .unit .u64) := by
    rw [result_size_wide]
    decide
  obtain ⟨fits, writable⟩ := DestOk.room ready hPos
  rw [result_size_wide] at fits writable
  have addrSame := fin.computed.slots w.addr addrBelow
  obtain ⟨memSame, worldSame, costSame⟩ := fin.computed.rest
  have hFits32 : (d.fst₃.frame.slots w.addr).toNat + w.off + 16 ≤ 2 ^ 32 := by
    rw [addrSame]
    simpa [Width.bits, Width.w32] using fits
  have hWr32 : d.fst₃.mem.writable ((d.fst₃.frame.slots w.addr).toNat + w.off) 16 = true := by
    rw [addrSame, memSame]
    exact writable
  obtain ⟨enc, encOk, tail⟩ :=
    checked_tail_wide (c :=
      ⟨w.base.run.flat, d.fst₃, homeIn w.base.run w.base.low.scope, w.base.res, w.afterRhs.nextSlot,
        w.afterRhs.nextSlot + 1, w.afterRhs.nextSlot + 2, w.addr, w.off⟩)
      ⟨fin.computed.result, hFits32, hWr32⟩
  have eff :
    effectiveAddr (w.fst₂.frame.slots w.addr) w.off = (w.fst₂.frame.slots w.addr).toNat + w.off :=
    effectiveAddr_ofNat
      (by
        have fits' : (w.fst₂.frame.slots w.addr).toNat + w.off + 16 ≤ 2 ^ 32 := fits
        omega)
      rfl
  have hExec := h.reach _ _ (fin.compReach.seq tail)
  have hMemEq :
    d.fst₃.mem.writeBytes ((d.fst₃.frame.slots w.addr).toNat + w.off) enc =
      w.fst₂.mem.writeBytes (effectiveAddr (w.fst₂.frame.slots w.addr) w.off) enc := by
    simp only [eff, addrSame, memSame]
  exact
    ⟨{ d.fst₃ with mem := d.fst₃.mem.writeBytes ((d.fst₃.frame.slots w.addr).toNat + w.off) enc },
      hExec, enc, encOk, fin.computed.slots, fin.computed.dataAddr, hMemEq, worldSame, costSame⟩

/-- A successful 4-byte `accessOf` returns `.w4` without modifying the allocator. -/
private theorem accessOf_four_ok {alloc after : Alloc} {w : Flat.Width}
    (h : accessOf 4 alloc = .ok (w, after)) : w = .w4 ∧ after = alloc := by
  obtain ⟨bytes, hA⟩ := accessOf_ok h
  exact ⟨by cases hW : w <;> simp [Flat.Width.bytes, hW] at bytes <;> rfl, hA⟩

/-- Unpacks the wide `lowerChecked` continuation after `memDest` for `checked_sim_wide`. -/
private theorem checked_sim_wide_mem {w : WideMemCtx} (h : WideMemReq w) :
    ∃ fuel,
      Finish w.base.run w.base.low.scope w.base.low.before w.base.chk.ty w.base.low.dest w.base.fst
        ⟨.normal w.base.res, w.base.st.tick⟩
        (Flat.exec w.base.run.flat fuel w.base.low.code w.base.fst) := by
  have hApplied := h.req.applied
  rw [h.tyEq] at hApplied
  have rest := h.req.before.lowered
  have hWideS : w.base.low.scope.width.bytes < Scalar.bytes w.base.low.scope.width .u64 := by
    rw [h.req.before.inv.scopeWidth]
    decide
  rw [h.tyEq] at rest
  simp only [lowerExp_checked, lowerChecked, hWideS, ↓reduceIte, h.destEq] at rest
  obtain ⟨r1, step1⟩ := BindStep.of_bind rest
  have hEq1 : (r1.val, r1.mid) = ((w.lhsCode, w.alo, w.ahi), w.afterLhs) :=
    Except.ok.inj (step1.first.symm.trans h.low₁)
  have hN1 := step1.next
  rw [show r1.val = (w.lhsCode, w.alo, w.ahi) from (Prod.mk.inj hEq1).1,
    show r1.mid = w.afterLhs from (Prod.mk.inj hEq1).2] at hN1
  obtain ⟨r2, step2⟩ := BindStep.of_bind hN1
  have hEq2 : (r2.val, r2.mid) = ((w.rhsCode, w.blo, w.bhi), w.afterRhs) :=
    Except.ok.inj (step2.first.symm.trans h.low₂)
  have hN2 := step2.next
  rw [show r2.val = (w.rhsCode, w.blo, w.bhi) from (Prod.mk.inj hEq2).1,
    show r2.mid = w.afterRhs from (Prod.mk.inj hEq2).2, h.req.before.inv.scopeWidth] at hN2
  simp only [memDest, freshSlot_bind_eq, pure_bind_eq, result_size_wide, result_payload_wide,
    zeroBytes, show Width.w32.bytes = 4 by decide, show 16 ≤ unrollLimit by decide, ↓reduceIte,
    show pieces 4 16 = [(0, .w4), (4, .w4), (8, .w4), (12, .w4)] by decide, copy] at hN2
  cases hOp : w.base.op <;> simp only [hOp, freshSlot_bind_eq, pure_bind_eq] at hN2 hApplied
  all_goals
    obtain ⟨rTag, sTag⟩ := BindStep.of_bind hN2
    obtain ⟨hTagEq, hTagA⟩ := accessOf_four_ok sTag.first
    obtain ⟨rCp, sCp⟩ := BindStep.of_bind sTag.next
    obtain ⟨rAcc, sAcc⟩ := BindStep.of_bind sCp.first
    obtain ⟨hAccEq, hAccA⟩ := accessOf_four_ok sAcc.first
    obtain ⟨hCpCode, hCpAfter⟩ := M.pure_ok.1 sAcc.next
    obtain ⟨hFullCode, hFullAfter⟩ := M.pure_ok.1 sCp.next
    let opCtx : WideOpCtx :=
      ⟨w.base.run.flat, w.fst₂, w.alo, w.ahi, w.blo, w.bhi, w.base.lhsVal, w.base.rhsVal,
        w.afterRhs.nextSlot⟩
    obtain ⟨fst₃, compReach, computed⟩ :
      ∃ fst₃,
        Reaches w.base.run.flat _ w.fst₂ fst₃ ∧
          ComputedWide w.afterRhs.nextSlot (w.afterRhs.nextSlot + 1) (w.afterRhs.nextSlot + 2)
            w.fst₂ fst₃ w.base.res :=
      by
      first
      | exact compute_add_wide (c := opCtx) h.computeReady hApplied
      | exact compute_sub_wide (c := opCtx) h.computeReady hApplied
      | exact compute_mul_wide (c := opCtx) h.computeReady hApplied
    have hGrow2 : Alloc.Grows w.afterRhs w.base.low.after := by
      rw [← hFullAfter, ← hCpAfter, hAccA, hTagA]
      exact
        ⟨by
          dsimp only
          omega, Nat.le_refl _, Nat.le_refl _, id, Nat.le_refl _, Nat.le_refl _⟩
    exact
      checked_sim_wide_finish (d := ⟨_, fst₃⟩) h
        ⟨hGrow2, compReach, computed, by
          dsimp only
          rw [← hFullCode, ← hCpCode, hTagEq, hAccEq]
          simp [opCtx, Nat.add_assoc]
          rfl⟩

/-- Result of evaluating both 64-bit operands on a 32-bit target. This is proof-only evidence. -/
private structure WideAtomsOut (c : CheckedSimCtx .w32)
    (r1 r2 : BindRes (Flat.Stmt × Flat.Operand × Flat.Operand)) (fst₂ : Flat.State 32) : Prop where
  /-- left atom allocator growth -/
  grow₁ : Alloc.Grows c.low.before r1.mid
  /-- right atom allocator growth -/
  grow₂ : Alloc.Grows r1.mid r2.mid
  /-- both atoms touch only temporaries above `c.low.before` -/
  fresh : OnlyFresh c.low.before { c.fst with cost := c.fst.cost + 1 } fst₂
  /-- both atoms' statements reach `fst₂` -/
  reach : Reaches c.run.flat (r1.val.1.seq r2.val.1) { c.fst with cost := c.fst.cost + 1 } fst₂
  /-- prepends both atoms' code to any continuation from `fst₂` -/
  reachSeq :
    ∀ s₁ s₂,
      Reaches c.run.flat s₁ fst₂ s₂ →
        Reaches c.run.flat (seqs [r1.val.1, r2.val.1, s₁]) { c.fst with cost := c.fst.cost + 1 } s₂
  /-- both wide operands are ready in `fst₂` -/
  computeReady :
    ComputeReadyWide fst₂ r1.val.2.1 r1.val.2.2 r2.val.2.1 r2.val.2.2 c.lhsVal c.rhsVal
      r2.mid.nextSlot

/-- Evaluates the two `u64` operand atoms on a 32-bit target and packs `WideAtomsOut`. -/
private theorem checked_sim_wide_atoms {c : CheckedSimCtx .w32}
    {r1 r2 : BindRes (Flat.Stmt × Flat.Operand × Flat.Operand)} (req : CheckedSimReq c)
    (hTy : c.ty = .u64) (low₁ : atomWide c.low.scope c.lhs c.low.before = .ok (r1.val, r1.mid))
    (low₂ : atomWide c.low.scope c.rhs r1.mid = .ok (r2.val, r2.mid)) :
    ∃ fst₂, WideAtomsOut c r1 r2 fst₂ := by
  have start := req.before.start req.chkTy
  have hHx := req.lhsEval
  have hHy := req.rhsEval
  rw [hTy] at hHx hHy
  have ltx := start.inv.atom_lt (Atom.evalScalar_eval hHx)
  have lty := start.inv.atom_lt (Atom.evalScalar_eval hHy)
  have h4lt8 : Width.w32.bytes < Scalar.bytes Width.w32 .u64 := by decide
  obtain ⟨fst₁, hW1Raw⟩ :=
    atomWide_word start.inv (call :=
      ⟨c.lhs, .u64, c.lhsVal, r1.val.1, r1.val.2.1, r1.val.2.2, r1.mid⟩)
      ⟨low₁, Atom.evalScalar_eval hHx, h4lt8⟩
  have w1 :=
    WideAtomEval.of_run (a :=
      ⟨c.run, c.low.before, r1.val.1, r1.val.2.1, r1.val.2.2, c.lhsVal,
        { c.fst with cost := c.fst.cost + 1 }, fst₁⟩)
      hW1Raw
  have g₁ := grows_atomWide c.low.scope c.lhs c.low.before r1.val r1.mid low₁
  have inv₁ := (w1.fresh.inv start.inv).realloc (start.inv.allocated.grow g₁)
  obtain ⟨fst₂, hW2Raw⟩ :=
    atomWide_word inv₁ (call := ⟨c.rhs, .u64, c.rhsVal, r2.val.1, r2.val.2.1, r2.val.2.2, r2.mid⟩)
      ⟨low₂, Atom.evalScalar_eval hHy, h4lt8⟩
  have w2 :=
    WideAtomEval.of_run (a :=
      ⟨c.run, r1.mid, r2.val.1, r2.val.2.1, r2.val.2.2, c.rhsVal, fst₁, fst₂⟩) hW2Raw
  have g₂ := grows_atomWide c.low.scope c.rhs r1.mid r2.val r2.mid low₂
  have hBelow1 :
    ∀ j, j ∈ operandSlots r1.val.2.1 ∨ j ∈ operandSlots r1.val.2.2 → j < r1.mid.nextSlot :=
    fun j hj => atomWide_below start.inv (Atom.evalScalar_eval hHx) low₁ j (List.mem_append.2 hj)
  have halo' : r1.val.2.1.eval fst₂.frame = BitVec.ofNat 32 (c.lhsVal % 2 ^ 32) :=
    (Lower.Sim.operand_eval_congr r1.val.2.1 fun j hj =>
          w2.fresh.slots j (hBelow1 j (.inl hj))).trans
      w1.loVal
  have hahi' : r1.val.2.2.eval fst₂.frame = BitVec.ofNat 32 (c.lhsVal / 2 ^ 32) :=
    (Lower.Sim.operand_eval_congr r1.val.2.2 fun j hj =>
          w2.fresh.slots j (hBelow1 j (.inr hj))).trans
      w1.hiVal
  have computeReady :
    ComputeReadyWide fst₂ r1.val.2.1 r1.val.2.2 r2.val.2.1 r2.val.2.2 c.lhsVal c.rhsVal
      r2.mid.nextSlot :=
    ⟨halo', hahi', w2.loVal, w2.hiVal, fun j h =>
      Nat.lt_of_lt_of_le (hBelow1 j (.inl (by simp [h, operandSlots]))) g₂.slots, fun j h =>
      Nat.lt_of_lt_of_le (hBelow1 j (.inr (by simp [h, operandSlots]))) g₂.slots, fun j h =>
      atomWide_below inv₁ (Atom.evalScalar_eval hHy) low₂ j (by simp [h, operandSlots]), fun j h =>
      atomWide_below inv₁ (Atom.evalScalar_eval hHy) low₂ j (by simp [h, operandSlots]), by
      simpa [Scalar.size] using ltx, by simpa [Scalar.size] using lty⟩
  exact
    ⟨fst₂, g₁, g₂, w1.fresh.trans (w2.fresh.mono g₁.slots), w1.reach.seq w2.reach, fun _ _ hs =>
      w1.reach.seq (w2.reach.seq hs), computeReady⟩

/-- Handles the 64-bit on 32-bit target branch of `checked_sim`. -/
private theorem checked_sim_wide {c : CheckedSimCtx .w32} (req : CheckedSimReq c)
    (hTy : c.ty = .u64) :
    ∃ fuel,
      Finish c.run c.low.scope c.low.before c.chk.ty c.low.dest c.fst ⟨.normal c.res, c.st.tick⟩
        (Flat.exec c.run.flat fuel c.low.code c.fst) := by
  have lowered := req.before.lowered
  have hWideS : c.low.scope.width.bytes < Scalar.bytes c.low.scope.width .u64 := by
    rw [req.before.inv.scopeWidth]
    decide
  rw [hTy] at lowered
  simp only [lowerExp_checked, lowerChecked, hWideS, ↓reduceIte] at lowered
  obtain ⟨r1, step1⟩ := BindStep.of_bind lowered
  obtain ⟨r2, step2⟩ := BindStep.of_bind step1.next
  obtain ⟨fst₂, atoms⟩ := checked_sim_wide_atoms req hTy step1.first step2.first
  have hRest := step2.next
  cases hd : c.low.dest with
  | none =>
    simp only [hd] at hRest
    obtain ⟨hCode, hAfter⟩ := M.pure_ok.1 hRest
    have hRes :=
      req.before.stores (v := c.res) req.chkTy atoms.fresh
        ⟨atoms.grow₁.trans atoms.grow₂, by
          rw [← hAfter]
          exact .refl _⟩
        (by simp) fun _ => by
        rw [hd]
        exact ⟨fst₂, atoms.reach, OnlyFresh.refl r2.mid fst₂⟩
    simpa [Outcome.value, hd, ← hCode, seqs] using hRes
  | slot _
  | pair _
  | wide _ _ => simp [hd, memDest, M.bind_ok] at hRest
  | mem addr off =>
    simp only [hd] at hRest
    rw [← hd]
    exact
      checked_sim_wide_mem (w :=
        ⟨c, r1.val.1, r1.val.2.1, r1.val.2.2, r1.mid, r2.val.1, r2.val.2.1, r2.val.2.2, r2.mid,
          fst₂, addr, off⟩)
        ⟨req, hd, hTy, step1.first, step2.first, atoms.fresh, atoms.reachSeq, atoms.computeReady⟩

/-- Data for the memory-destination branch of `checked_sim_narrow`. This is data. -/
private structure NarrowMemCtx (width : Width) where
  /-- shared checked-operation context -/
  base : CheckedSimCtx width
  /-- left atom lowered code -/
  lhsCode : Flat.Stmt
  /-- left atom operand -/
  op₁ : Flat.Operand
  /-- allocator after left atom -/
  afterLhs : Alloc
  /-- right atom lowered code -/
  rhsCode : Flat.Stmt
  /-- right atom operand -/
  op₂ : Flat.Operand
  /-- allocator after right atom -/
  afterRhs : Alloc
  /-- Flat state after both atoms -/
  fst₂ : Flat.State width.bits
  /-- destination address slot -/
  addr : Nat
  /-- destination byte offset -/
  off : Nat

/-- Evidence for `checked_sim_narrow_mem`. This is proof-only evidence. -/
private structure NarrowMemReq {width : Width} (n : NarrowMemCtx width) : Prop where
  /-- shared checked-operation requirements -/
  req : CheckedSimReq n.base
  /-- scalar fits in one machine word -/
  notWide : ¬(width.bytes < n.base.ty.bytes width)
  /-- destination is `.mem n.addr n.off` -/
  destEq : n.base.low.dest = .mem n.addr n.off
  /-- left atom lowered -/
  low₁ :
    atomOperand n.base.low.scope n.base.lhs n.base.low.before = .ok ((n.lhsCode, n.op₁), n.afterLhs)
  /-- right atom lowered -/
  low₂ : atomOperand n.base.low.scope n.base.rhs n.afterLhs = .ok ((n.rhsCode, n.op₂), n.afterRhs)
  /-- both atoms evaluated with `Operands` -/
  ops :
    Operands n.base.low.before { n.base.fst with cost := n.base.fst.cost + 1 } n.fst₂ n.op₁ n.op₂
      n.base.ty n.base.lhsVal n.base.rhsVal
  /-- prepends both atoms' code to any continuation from `n.fst₂` -/
  reach :
    ∀ s₁ s₂,
      Reaches n.base.run.flat s₁ n.fst₂ s₂ →
        Reaches n.base.run.flat (n.lhsCode.seq (n.rhsCode.seq s₁))
          { n.base.fst with cost := n.base.fst.cost + 1 } s₂

/-- Computation code, widths, and post-state passed to `checked_sim_narrow_finish`. This is data. -/
private structure NarrowFinishData (width : Width) where
  /-- narrow checked computation statement -/
  compCode : Flat.Stmt
  /-- tag store width -/
  tagW : Flat.Width
  /-- payload store width -/
  acc : Flat.Width
  /-- Flat state after the computation -/
  fst₃ : Flat.State width.bits

/-- Obligations for `checked_sim_narrow_finish`. This is proof-only evidence. -/
private structure NarrowFinishReq {width : Width} (n : NarrowMemCtx width)
    (d : NarrowFinishData width) : Prop where
  /-- allocator grew from `n.afterRhs` to `n.base.low.after` -/
  grow : Alloc.Grows n.afterRhs n.base.low.after
  /-- tag access width equals one machine word -/
  tagBytes : d.tagW.bytes = width.bytes
  /-- payload access width equals `n.base.ty.bytes width` -/
  accBytes : d.acc.bytes = n.base.ty.bytes width
  /-- computation statement reaches `d.fst₃` -/
  compReach : Reaches n.base.run.flat d.compCode n.fst₂ d.fst₃
  /-- computation satisfies `Computed` -/
  computed :
    Computed width n.afterRhs.nextSlot (n.afterRhs.nextSlot + 1) n.fst₂ d.fst₃ n.base.res n.base.ty
  /-- overall lowered statement matches tick, atoms, computation, and narrow tail -/
  codeEq :
    n.base.low.code =
      seqs
        [.tick 1, n.lhsCode, n.rhsCode, d.compCode,
          seqs
            ((pieces width.bytes (2 * width.bytes)).map fun p =>
              .store p.2 (.slot n.addr) (n.off + p.1) (.imm 0)),
          .ite (.slot (n.afterRhs.nextSlot + 1)) (.store d.tagW (.slot n.addr) n.off (.imm 1))
            (seqs
              [.store d.tagW (.slot n.addr) n.off (.imm 0),
                .store d.acc (.slot n.addr) (n.off + width.bytes) (.slot n.afterRhs.nextSlot)])]

/-- Two-word `pieces` decomposition equals two word-sized stores. -/
private theorem pieces_two_words {width : Width} {tagW : Flat.Width}
    (tagBytes : tagW.bytes = width.bytes) :
    pieces width.bytes (2 * width.bytes) = [(0, tagW), (width.bytes, tagW)] := by
  rcases width.valid with hw | hw <;> cases tagW <;>
    simp [Width.bytes, hw, Flat.Width.bytes] at tagBytes ⊢ <;>
    decide

/-- Finishes storing the computed narrow result into memory in `checked_sim_narrow_mem`. -/
private theorem checked_sim_narrow_finish {n : NarrowMemCtx width} {d : NarrowFinishData width}
    (h : NarrowMemReq n) (fin : NarrowFinishReq n d) :
    ∃ fuel,
      Finish n.base.run n.base.low.scope n.base.low.before n.base.chk.ty n.base.low.dest n.base.fst
        ⟨.normal n.base.res, n.base.st.tick⟩
        (Flat.exec n.base.run.flat fuel n.base.low.code n.base.fst) := by
  have start := h.req.before.start h.req.chkTy
  have g₁ :=
    grows_atomOperand n.base.low.scope n.base.lhs n.base.low.before (n.lhsCode, n.op₁) n.afterLhs
      h.low₁
  have g₂ :=
    grows_atomOperand n.base.low.scope n.base.rhs n.afterLhs (n.rhsCode, n.op₂) n.afterRhs h.low₂
  have hc := CheckedOp.hasChecked_of_apply h.req.applied
  have hDest := start.dest
  rw [h.destEq] at hDest
  have addrBelow : n.addr < n.afterRhs.nextSlot :=
    Nat.lt_of_lt_of_le (hDest.reads n.addr (by simp [destReads])) (g₁.trans g₂).slots
  rw [fin.codeEq]
  refine
    h.req.before.stores (v := n.base.res) h.req.chkTy h.ops.fresh ⟨g₁.trans g₂, fin.grow⟩ (by simp)
      fun ready => ?_
  rw [h.destEq] at ready ⊢
  have hPos : 0 < Ty.size width (.result .unit (.scalar n.base.ty)) := by
    rw [result_size width n.base.ty h.notWide]
    rcases width.valid with hw | hw <;> simp [Width.bytes, hw]
  obtain ⟨fits, writable⟩ := DestOk.room ready hPos
  rw [result_size width n.base.ty h.notWide] at fits writable
  have addrSame := fin.computed.slots n.addr addrBelow
  obtain ⟨memSame, worldSame, costSame⟩ := fin.computed.rest
  let addrNat := (d.fst₃.frame.slots n.addr).toNat + n.off
  have hFits3 : addrNat + 2 * width.bytes ≤ 2 ^ width.bits := by
    dsimp only [addrNat]
    rw [addrSame]
    rcases width.valid with hw | hw <;> simp [Width.bytes, hw] at fits ⊢ <;> omega
  have hWr3 : d.fst₃.mem.writable addrNat (2 * width.bytes) = true := by
    dsimp only [addrNat]
    rw [addrSame, memSame]
    exact writable
  obtain ⟨enc, encOk, tail⟩ :=
    checked_tail (c :=
      ⟨n.base.run.flat, d.fst₃, homeIn n.base.run n.base.low.scope, n.base.ty, n.base.res,
        n.afterRhs.nextSlot, n.afterRhs.nextSlot + 1, n.addr, n.off, d.acc, d.tagW⟩)
      ⟨hc, h.notWide, fin.tagBytes, fin.accBytes, fin.computed.result, hFits3, hWr3⟩
  have eff :
    effectiveAddr (n.fst₂.frame.slots n.addr) n.off = (n.fst₂.frame.slots n.addr).toNat + n.off :=
    effectiveAddr_ofNat
      (by rcases width.valid with hw | hw <;> simp [Width.bytes, hw] at fits ⊢ <;> omega) rfl
  rw [pieces_two_words fin.tagBytes]
  exact
    ⟨{ d.fst₃ with mem := d.fst₃.mem.writeBytes addrNat enc }, by
      simpa [seqs] using h.reach _ _ (fin.compReach.seq tail), enc, encOk, fin.computed.slots,
      fin.computed.dataAddr, by simp only [addrNat, eff, addrSame, memSame], worldSame, costSame⟩

/-- Builds `ComputeReady` for the narrow memory-destination branch of `checked_sim`. -/
private theorem narrow_mem_computeReady {n : NarrowMemCtx width} (h : NarrowMemReq n) :
    ComputeReady width n.fst₂ n.op₁ n.op₂ n.base.lhsVal n.base.rhsVal n.afterRhs.nextSlot
      n.base.ty := by
  have start := h.req.before.start h.req.chkTy
  have g₁ :=
    grows_atomOperand n.base.low.scope n.base.lhs n.base.low.before (n.lhsCode, n.op₁) n.afterLhs
      h.low₁
  have g₂ :=
    grows_atomOperand n.base.low.scope n.base.rhs n.afterLhs (n.rhsCode, n.op₂) n.afterRhs h.low₂
  have hc := CheckedOp.hasChecked_of_apply h.req.applied
  have notI32 : n.base.ty ≠ .i32 := by
    intro hEq
    rw [hEq] at hc
    simp [Scalar.hasChecked] at hc
  have hSize : n.base.ty.size width = 2 ^ width.bits ∨ n.base.ty.size width ≤ 256 := by
    have hNw := h.notWide
    rcases width.valid with hw | hw <;> cases width <;> simp at hw <;> subst hw <;>
      cases hT : n.base.ty <;>
      simp_all [Scalar.hasChecked, Scalar.size, Scalar.bytes, Width.bytes]
  exact
    ⟨by simpa [Scalar.word_of_ne width notI32] using h.ops.first, by
      simpa [Scalar.word_of_ne width notI32] using h.ops.second, fun j hEq =>
      Nat.lt_of_lt_of_le
        (atomOperand_below (c :=
          ⟨n.base.run, n.base.low.scope, n.base.low.before, n.base.st.tick,
            { n.base.fst with cost := n.base.fst.cost + 1 }⟩)
          start.inv ⟨n.base.lhs, n.lhsCode, j, n.afterLhs⟩
          (by
            rw [← hEq]
            exact h.low₁))
        g₂.slots,
      fun j hEq =>
      atomOperand_below (c :=
        ⟨n.base.run, n.base.low.scope, n.afterLhs, n.base.st.tick,
          { n.base.fst with cost := n.base.fst.cost + 1 }⟩)
        (start.inv.realloc (start.inv.allocated.grow g₁)) ⟨n.base.rhs, n.rhsCode, j, n.afterRhs⟩
        (by
          rw [← hEq]
          exact h.low₂),
      start.inv.atom_lt (Atom.evalScalar_eval h.req.lhsEval),
      start.inv.atom_lt (Atom.evalScalar_eval h.req.rhsEval), hSize⟩

/-- Purely slot-bumping allocator growth helper for `checked_sim_narrow_mem`. -/
private theorem narrow_mem_grow {m₂ : Alloc} {d : Nat} :
    Alloc.Grows m₂ { m₂ with nextSlot := m₂.nextSlot + d } :=
  ⟨Nat.le_add_right _ _, Nat.le_refl _, Nat.le_refl _, id, Nat.le_refl _, Nat.le_refl _⟩

/-- Unpacks the narrow `lowerChecked` continuation after `memDest`. -/
private theorem checked_sim_narrow_mem {n : NarrowMemCtx width} (h : NarrowMemReq n) :
    ∃ fuel,
      Finish n.base.run n.base.low.scope n.base.low.before n.base.chk.ty n.base.low.dest n.base.fst
        ⟨.normal n.base.res, n.base.st.tick⟩
        (Flat.exec n.base.run.flat fuel n.base.low.code n.base.fst) := by
  have computeReady := narrow_mem_computeReady h
  have hWideS : ¬(n.base.low.scope.width.bytes < n.base.ty.bytes n.base.low.scope.width) := by
    rw [h.req.before.inv.scopeWidth]
    exact h.notWide
  have lowered := h.req.before.lowered
  simp only [lowerExp_checked, lowerChecked, hWideS, ↓reduceIte, h.destEq] at lowered
  obtain ⟨r1, step1⟩ := BindStep.of_bind lowered
  have hEq1 := Except.ok.inj (step1.first.symm.trans h.low₁)
  have hN1 := step1.next
  rw [show r1.val = (n.lhsCode, n.op₁) from (Prod.mk.inj hEq1).1,
    show r1.mid = n.afterLhs from (Prod.mk.inj hEq1).2] at hN1
  obtain ⟨r2, step2⟩ := BindStep.of_bind hN1
  have hEq2 := Except.ok.inj (step2.first.symm.trans h.low₂)
  have hRest := step2.next
  rw [show r2.val = (n.rhsCode, n.op₂) from (Prod.mk.inj hEq2).1,
    show r2.mid = n.afterRhs from (Prod.mk.inj hEq2).2] at hRest
  simp only [memDest, freshSlot_bind_eq, pure_bind_eq, h.req.before.inv.scopeWidth,
    result_size width n.base.ty h.notWide, result_payload width n.base.ty h.notWide, zeroBytes,
    show 2 * width.bytes ≤ unrollLimit by
        rcases width.valid with hw | hw <;> simp [Width.bytes, hw, unrollLimit],
    ↓reduceIte, copy] at hRest
  have hApplied := h.req.applied
  cases hOp : n.base.op <;> simp only [hOp] at hRest hApplied
  case' mul => split at hRest
  all_goals
    simp only [freshSlot_bind_eq, pure_bind_eq] at hRest
    obtain ⟨rTag, sTag⟩ := BindStep.of_bind hRest
    obtain ⟨tagBytes, hTagA⟩ := accessOf_ok sTag.first
    obtain ⟨rCp, sCp⟩ := BindStep.of_bind sTag.next
    obtain ⟨rK, sK⟩ := BindStep.of_bind sCp.first
    obtain ⟨hK, hKA⟩ := wordBytes_ok sK.first
    obtain ⟨rAcc, sAcc⟩ := BindStep.of_bind sK.next
    obtain ⟨accBytes, hAccA⟩ := accessOf_ok sAcc.first
    obtain ⟨hCpCode, hCpAfter⟩ := M.pure_ok.1 sAcc.next
    obtain ⟨hFullCode, hFullAfter⟩ := M.pure_ok.1 sCp.next
    rw [hK] at accBytes
    obtain ⟨fst₃, compReach, computed⟩ :
      ∃ fst₃,
        Reaches n.base.run.flat _ n.fst₂ fst₃ ∧
          Computed width n.afterRhs.nextSlot (n.afterRhs.nextSlot + 1) n.fst₂ fst₃ n.base.res
            n.base.ty :=
      by
      first
      | exact compute_add computeReady hApplied
      | exact compute_sub computeReady hApplied
      | ( rename_i hfull
          simpa only [hfull, ↓reduceIte] using compute_mul computeReady hApplied)
    have hGrow2 : Alloc.Grows n.afterRhs n.base.low.after := by
      rw [← hFullAfter, ← hCpAfter, hAccA, hKA, hTagA]
      simpa [Nat.add_assoc] using narrow_mem_grow (m₂ := n.afterRhs)
    have hTagB : rTag.val.bytes = width.bytes := by
      rcases width.valid with hw | hw <;> cases hT : rTag.val <;>
        simp [Width.bytes, hw, Flat.Width.bytes, hT] at tagBytes ⊢
    exact
      checked_sim_narrow_finish (d := ⟨_, rTag.val, rAcc.val, fst₃⟩) h
        ⟨hGrow2, hTagB, accBytes, compReach, computed, by
          dsimp only
          rw [← hFullCode, ← hCpCode]
          rfl⟩

/-- Handles the word-or-smaller branch of `checked_sim`. -/
private theorem checked_sim_narrow {c : CheckedSimCtx width} (req : CheckedSimReq c)
    (hNotWide : ¬(width.bytes < c.ty.bytes width)) :
    ∃ fuel,
      Finish c.run c.low.scope c.low.before c.chk.ty c.low.dest c.fst ⟨.normal c.res, c.st.tick⟩
        (Flat.exec c.run.flat fuel c.low.code c.fst) := by
  have start := req.before.start req.chkTy
  have hWideS : ¬(c.low.scope.width.bytes < c.ty.bytes c.low.scope.width) := by
    rw [req.before.inv.scopeWidth]
    exact hNotWide
  have lowered := req.before.lowered
  simp only [lowerExp_checked, lowerChecked, hWideS, ↓reduceIte] at lowered
  obtain ⟨r1, step1⟩ := BindStep.of_bind lowered
  obtain ⟨r2, step2⟩ := BindStep.of_bind step1.next
  obtain ⟨fst₂, hOps⟩ :=
    operands_reach (c :=
      ⟨c.run, c.low.scope, c.low.before, c.st.tick, { c.fst with cost := c.fst.cost + 1 }⟩)
      start.inv (q :=
      ⟨r1.mid, r2.mid, c.ty, c.lhs, c.rhs, r1.val.1, r2.val.1, r1.val.2, r2.val.2, c.lhsVal,
        c.rhsVal⟩)
      ⟨step1.first, step2.first, req.lhsEval, req.rhsEval⟩
  have g₁ := grows_atomOperand c.low.scope c.lhs c.low.before r1.val r1.mid step1.first
  have g₂ := grows_atomOperand c.low.scope c.rhs r1.mid r2.val r2.mid step2.first
  have hRest := step2.next
  cases hd : c.low.dest with
  | none =>
    simp only [hd] at hRest
    obtain ⟨hCode, hAfter⟩ := M.pure_ok.1 hRest
    have hGrow2 : Alloc.Grows r2.mid c.low.after := by
      rw [← hAfter]
      exact .refl _
    have hRes :=
      req.before.stores (v := c.res) req.chkTy hOps.operands.fresh ⟨g₁.trans g₂, hGrow2⟩ (by simp)
        fun _ => by
        rw [hd]
        exact ⟨fst₂, hOps.reach, OnlyFresh.refl r2.mid fst₂⟩
    simpa [Outcome.value, hd, ← hCode, seqs] using hRes
  | slot _
  | pair _
  | wide _ _ => simp [hd, memDest, M.bind_ok] at hRest
  | mem addr off =>
    rw [← hd]
    exact
      checked_sim_narrow_mem (n :=
        ⟨c, r1.val.1, r1.val.2, r1.mid, r2.val.1, r2.val.2, r2.mid, fst₂, addr, off⟩)
        ⟨req, hNotWide, hd, step1.first, step2.first, hOps.operands, hOps.seqCont⟩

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
  · have hw32 : width = .w32 := by
      rcases width.valid with hw | hw
      · cases width
        simp at hw
        subst hw
        rfl
      · exfalso
        cases ty <;> simp [Scalar.bytes, Width.bytes, hw] at hWide
    have hTy64 : ty = .u64 := by
      cases ty <;> simp_all [Scalar.hasChecked, Scalar.bytes, Width.bytes, Width.w32]
    subst hw32
    exact
      checked_sim_wide (c := ⟨run, low, chk, st, fst, op, ty, lhs, rhs, x, y, res⟩)
        ⟨before, chkTy, hScalar.lhs, hScalar.rhs, applied⟩ hTy64
  · exact
      checked_sim_narrow (c := ⟨run, low, chk, st, fst, op, ty, lhs, rhs, x, y, res⟩)
        ⟨before, chkTy, hScalar.lhs, hScalar.rhs, applied⟩ hWide

end Millipede.Lower.Sim
