module

public import Millipede.Compile.LowerSimValueProofs

/-!
# The simulation of checked arithmetic

`checked_sim` proves that a checked operation simulates. Its code computes the word (or pair of
words for 64-bit values on a 32-bit target) and whether it does not fit, and then writes the
`Result`'s encoding at the destination, by `checked_tail` / `checked_tail_wide`.
-/

namespace Millipede.Lower.Sim

open Millipede.Core
variable {width : Width} {ctx : Flat.Ctx width.bits} {fst : Flat.State width.bits}
  {a b : Flat.Operand} {x y r bad : Nat} {ty : Scalar} {res : Val}

/-- A write inside bytes just written replaces part of them. -/
public theorem writeBytes_inside (mem : Memory) (addr k : Nat) (outer inner : List UInt8)
    (inside : k + inner.length ≤ outer.length) :
    (mem.writeBytes addr outer).writeBytes (addr + k) inner =
      mem.writeBytes addr (outer.take k ++ inner ++ outer.drop (k + inner.length)) := by
  simp only [Memory.writeBytes, Memory.mk.injEq, and_true]; funext a
  have hl : (outer.take k).length = k := by
    simp only [List.length_take]; omega
  rw [show (outer.take k ++ inner ++ outer.drop (k + inner.length)).length = outer.length by
      simp [hl]; omega]
  by_cases hi : addr + k ≤ a ∧ a < addr + k + inner.length
  · simp only [hi, show addr ≤ a ∧ a < addr + outer.length by omega, and_self, ↓reduceIte,
      List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left
        (by
          simp [hl]; omega),
      List.getElem?_append_right (by omega), hl, show a - addr - k = a - (addr + k) by omega]
  · simp only [hi, ↓reduceIte]; split
    · simp only [List.getD_eq_getElem?_getD]
      by_cases lt : a - addr < k
      · rw [List.getElem?_append_left
            (by
              simp [hl]; omega),
          List.getElem?_append_left (by omega), List.getElem?_take_of_lt lt]
      · rw [List.getElem?_append_right
            (by
              simp [hl]; omega),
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
          n < ty.size width ∧ fst'.frame.slots bad = 0 ∧
            fst'.frame.slots r = BitVec.ofNat width.bits n) ∨
      (res = .err .unit ∧ fst'.frame.slots bad ≠ 0)

/-- An operand whose slot is below `r` keeps its word when a slot from `r` on is set. -/
private theorem Operand.eval_set_above {w : Nat} {a : Flat.Operand} {r k : Nat}
    (below : ∀ j, a = .slot j → j < r) (le : r ≤ k) (frame : Flat.Frame w) (v : Word w) :
    a.eval (frame.set k v) = a.eval frame := by
  cases a with
  | imm _ => rfl
  | slot j =>
    have := below j rfl; simp [Flat.Operand.eval, show j ≠ k by omega]

/-- A checked operation on numbers of its type gives `ok` of the exact result, or `err ()`. -/
private theorem checked_apply {op : CheckedOp} {x y : Nat} (h : op.apply width ty x y = some res)
    (hx : x < ty.size width) :
    ∃ exact,
      (exact < ty.size width ∧ res = .ok (.scalar ty exact) ∨
          ty.size width ≤ exact ∧ res = .err .unit) ∧
        (op = .add → exact = x + y) ∧
        (op = .mul → exact = x * y) ∧
        (op = .sub → (y ≤ x ∧ exact = x - y ∨ x < y ∧ res = .err .unit)) := by
  simp only [CheckedOp.apply] at h; split at h; case isFalse => cases h
  cases op <;> simp only [Option.some.injEq] at h <;> subst h
  · exact
      ⟨x + y, by
        split <;>
          first
          | exact .inl ⟨‹_›, rfl⟩
          | exact .inr ⟨Nat.le_of_not_lt ‹_›, rfl⟩,
        fun _ => rfl, nofun, nofun⟩
  · by_cases le : y ≤ x
    · exact ⟨x - y, .inl ⟨by omega, by simp [le]⟩, nofun, nofun, fun _ => .inl ⟨le, rfl⟩⟩
    · exact
        ⟨ty.size width, .inr ⟨Nat.le_refl _, by simp [le]⟩, nofun, nofun, fun _ =>
          .inr ⟨by omega, by simp [le]⟩⟩
  · exact
      ⟨x * y, by
        split <;>
          first
          | exact .inl ⟨‹_›, rfl⟩
          | exact .inr ⟨Nat.le_of_not_lt ‹_›, rfl⟩,
        nofun, fun _ => rfl, nofun⟩

/-- What a checked operation's code needs of its operands and slots. Proof-only evidence. -/
private structure ComputeReady (width : Width) (fst : Flat.State width.bits)
    (a b : Flat.Operand) (x y r : Nat) (ty : Scalar) : Prop where
  /-- the first operand's word -/
  ha : a.eval fst.frame = BitVec.ofNat width.bits x
  /-- the second operand's word -/
  hb : b.eval fst.frame = BitVec.ofNat width.bits y
  /-- the first operand's slot is below `r` -/
  aBelow : ∀ j, a = .slot j → j < r
  /-- the second operand's slot is below `r` -/
  bBelow : ∀ j, b = .slot j → j < r
  /-- the first number is of the type -/
  hx : x < ty.size width
  /-- the second number is of the type -/
  hy : y < ty.size width
  /-- the type is a whole word or at most a byte -/
  size : ty.size width = 2 ^ width.bits ∨ ty.size width ≤ 256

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
  obtain ⟨ha, hb, aBelow, -, hx, hy, size⟩ := ready
  have hgt : 512 < 2 ^ width.bits := by rcases width.valid with h | h <;> rw [h] <;> decide
  have hbits : width.bits ≠ 0 := by rcases width.valid with h | h <;> rw [h] <;> decide
  have ⟨hxw, hyw⟩ : x < 2 ^ width.bits ∧ y < 2 ^ width.bits := by omega
  obtain ⟨exact, cases, sum, -, -⟩ := checked_apply h hx; obtain rfl := sum rfl
  split
  · rename_i hfull
    have hfull' : ty.size width = 2 ^ width.bits := by omega
    refine
      ⟨_, Reaches.seqs_cons (Reaches.bin _ _ _ _ _) (Reaches.bin _ _ _ _ _),
        ⟨fun j lt => by simp (disch := omega) [ite_eq_right], rfl, ⟨rfl, rfl, rfl⟩, ?_⟩⟩
    simp (disch := omega) [Operand.eval_set_above aBelow, ha, hb, Flat.BinOp.eval,
      Nat.mod_eq_of_lt hxw, Nat.mod_eq_of_lt hyw]
    rcases cases with ⟨lt, rfl⟩ | ⟨ge, rfl⟩
    · have hlt_mod : (x + y) % 2 ^ width.bits = x + y := Nat.mod_eq_of_lt (by omega)
      exact .inl ⟨x + y, rfl, lt, by simp [hlt_mod, hbits], BitVec.ofNat_add_ofNat _ _⟩
    · have hlt_lt : (x + y) % 2 ^ width.bits < x := by
        rw [Nat.mod_eq_sub_mod (by omega)]
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      exact .inr ⟨rfl, by simp [hlt_lt, hbits]⟩
  · rename_i hnotfull
    have hsmall : ty.size width ≤ 256 := by omega
    have hsumw : x + y < 2 ^ width.bits := by omega
    have hlim : ty.size width - 1 < 2 ^ width.bits := by omega
    refine
      ⟨_, Reaches.seqs_cons (Reaches.bin _ _ _ _ _) (Reaches.bin _ _ _ _ _),
        ⟨fun j lt => by simp (disch := omega) [ite_eq_right], rfl, ⟨rfl, rfl, rfl⟩, ?_⟩⟩
    simp (disch := omega) [ha, hb, Flat.BinOp.eval,
      Nat.mod_eq_of_lt hxw, Nat.mod_eq_of_lt hyw, Nat.mod_eq_of_lt hsumw,
      Nat.mod_eq_of_lt hlim]
    rcases cases with ⟨lt, rfl⟩ | ⟨ge, rfl⟩
    · exact .inl ⟨x + y, rfl, lt, by simp [hbits]; omega, BitVec.ofNat_add_ofNat _ _⟩
    · exact .inr ⟨rfl, by simp [hbits]; omega⟩

/-- The code of a checked subtraction leaves the difference and whether it does not fit. -/
private theorem compute_sub (ready : ComputeReady width fst a b x y r ty)
    (h : CheckedOp.apply width .sub ty x y = some res) :
    ∃ fst',
      Reaches ctx (seqs [.bin r .sub a b, .bin (r + 1) .ult a b]) fst fst' ∧
        Computed width r (r + 1) fst fst' res ty := by
  obtain ⟨ha, hb, aBelow, bBelow, hx, hy, size⟩ := ready
  have hgt := two_pow_bits_gt_256 width
  have hbits : width.bits ≠ 0 := by rcases width.valid with h | h <;> rw [h] <;> decide
  have ⟨hxw, hyw⟩ : x < 2 ^ width.bits ∧ y < 2 ^ width.bits := by omega
  obtain ⟨exact, cases, -, -, diff⟩ := checked_apply h hx
  refine
    ⟨_, Reaches.seqs_cons (Reaches.bin _ _ _ _ _) (Reaches.bin _ _ _ _ _),
      ⟨fun j lt => by simp (disch := omega) [ite_eq_right], rfl, ⟨rfl, rfl, rfl⟩, ?_⟩⟩
  simp (disch := omega) [Operand.eval_set_above aBelow, Operand.eval_set_above bBelow, ha, hb,
    Flat.BinOp.eval, Nat.mod_eq_of_lt hxw, Nat.mod_eq_of_lt hyw]
  rcases diff rfl with ⟨le, rfl⟩ | ⟨lt, rfl⟩
  · rcases cases with ⟨lt, rfl⟩ | ⟨ge, rfl⟩
    · refine .inl ⟨x - y, rfl, lt, by simp [hbits]; omega, ?_⟩
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hxw, Nat.mod_eq_of_lt hyw,
        Nat.mod_eq_of_lt (show x - y < 2 ^ width.bits by omega)]
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    · omega
  · exact .inr ⟨rfl, by simp [hbits, lt]⟩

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
  obtain ⟨ha, hb, aBelow, bBelow, hx, hy, size⟩ := ready
  have hgt : 65536 < 2 ^ width.bits := by rcases width.valid with h | h <;> rw [h] <;> decide
  have hbits : width.bits ≠ 0 := by rcases width.valid with h | h <;> rw [h] <;> decide
  have ⟨hxw, hyw⟩ : x < 2 ^ width.bits ∧ y < 2 ^ width.bits := by omega
  obtain ⟨exact, cases, -, prod, -⟩ := checked_apply h hx; obtain rfl := prod rfl
  split
  · refine
      ⟨_,
        Reaches.seqs_cons (Reaches.bin _ _ _ _ _)
          (Reaches.seqs_cons (Reaches.bin _ _ _ _ _)
            (Reaches.seqs_cons (Reaches.bin _ _ _ _ _)
              (Reaches.seqs_cons (Reaches.bin _ _ _ _ _) (Reaches.bin _ _ _ _ _)))),
        ⟨fun j lt => by simp (disch := omega) [ite_eq_right], rfl, ⟨rfl, rfl, rfl⟩, ?_⟩⟩
    simp (disch := omega) [Operand.eval_set_above aBelow, Operand.eval_set_above bBelow, ha, hb,
      Flat.BinOp.eval, BitVec.ofNat_mul_ofNat]
    by_cases zero : x = 0
    · subst zero; simp only [Nat.zero_mul] at *
      rcases cases with ⟨lt, rfl⟩ | ⟨ge, -⟩ <;>
        first
        | exact .inl ⟨0, rfl, lt, by simp, rfl⟩
        | omega
    have hpos : 0 < 2 ^ width.bits := Nat.two_pow_pos width.bits
    have small : x * y % 2 ^ width.bits / x < 2 ^ width.bits :=
      Nat.lt_of_le_of_lt (Nat.div_le_self _ x) (Nat.mod_lt _ hpos)
    have q : BitVec.ofNat width.bits (x * y) / BitVec.ofNat width.bits x =
        BitVec.ofNat width.bits (x * y % 2 ^ width.bits / x) :=
      BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt hxw, Nat.mod_eq_of_lt small])
    simp only [mt (ofNat_eq_iff x 0 hxw hpos).1 zero, ↓reduceIte, q,
      ofNat_eq_iff _ _ small hyw]
    rcases cases with ⟨lt, rfl⟩ | ⟨ge, rfl⟩
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero zero)];
      exact .inl ⟨x * y, rfl, lt, by simp, rfl⟩
    · have le := Nat.div_mul_le_self (x * y % 2 ^ width.bits) x
      exact
        .inr
          ⟨rfl, by
            simp [hbits, show x * y % 2 ^ width.bits / x ≠ y from fun eq => by
                  have := Nat.mod_lt (x * y) hpos;
                  rw [eq, Nat.mul_comm y x] at le; omega]⟩
  · have := Nat.mul_le_mul (show x ≤ 255 by omega) (show y ≤ 255 by omega)
    have hlim : ty.size width - 1 < 2 ^ width.bits := by omega
    refine
      ⟨_, Reaches.seqs_cons (Reaches.bin _ _ _ _ _) (Reaches.bin _ _ _ _ _),
        ⟨fun j lt => by simp (disch := omega) [ite_eq_right], rfl, ⟨rfl, rfl, rfl⟩, ?_⟩⟩
    simp (disch := omega) [ha, hb, Flat.BinOp.eval, BitVec.ofNat_mul_ofNat,
      Nat.mod_eq_of_lt (show x * y < 2 ^ width.bits by omega),
      Nat.mod_eq_of_lt hlim]
    rcases cases with ⟨lt, rfl⟩ | ⟨ge, rfl⟩
    · exact .inl ⟨x * y, rfl, lt, by simp [hbits]; omega, rfl⟩
    · exact .inr ⟨rfl, by simp [hbits]; omega⟩

/-- A `Result` of a narrow scalar takes `2 * width.bytes` bytes. -/
private theorem result_size (width : Width) (ty : Scalar) (ht : ¬(width.bytes < ty.bytes width)) :
    Ty.size width (.result .unit (.scalar ty)) = 2 * width.bytes := by
  rcases width.valid with hw | hw <;> cases width <;> simp at hw <;> subst hw <;> cases ty <;>
    simp_all [Ty.size, Ty.shape, TyList.shapes, Layout.enumShape, Layout.payloadOffset, Layout.maxAlign,
      Layout.maxSize, Layout.roundUp, Scalar.bytes, Width.bytes, Width.bits]

/-- The payload of a `Result` of a narrow scalar starts at offset `width.bytes`. -/
private theorem result_payload (width : Width) (ty : Scalar) (ht : ¬(width.bytes < ty.bytes width)) :
    Layout.payloadOffset width
        (TyList.shapes width (.cons (.scalar ty) (.cons .unit .nil))) =
      width.bytes := by
  rcases width.valid with hw | hw <;> cases width <;> simp at hw <;> subst hw <;> cases ty <;>
    simp_all [Layout.payloadOffset, TyList.shapes, Ty.shape, Layout.maxAlign, Scalar.bytes, Width.bytes,
      Width.bits, Layout.roundUp]

/-- The code after a narrow checked operation's computation writes the `Result`'s encoding. -/
private theorem checked_tail {width : Width} {ctx : Flat.Ctx width.bits}
    {fst : Flat.State width.bits} {homeOf : Path → Option PathHome}
    {r bad addr off : Nat} {acc tagW : Flat.Width} (checked : ty.hasChecked = true)
    (ht : ¬(width.bytes < ty.bytes width))
    (tagBytes : tagW.bytes = width.bytes)
    (accBytes : acc.bytes = ty.bytes width)
    (result :
      (∃ n,
          res = .ok (.scalar ty n) ∧
            n < ty.size width ∧
            fst.frame.slots bad = 0 ∧ fst.frame.slots r = BitVec.ofNat width.bits n) ∨
        (res = .err .unit ∧ fst.frame.slots bad ≠ 0))
    (fits : (fst.frame.slots addr).toNat + off + 2 * width.bytes ≤ 2 ^ width.bits)
    (writable : fst.mem.writable ((fst.frame.slots addr).toNat + off) (2 * width.bytes) = true) :
    ∃ enc,
      Ty.encodeIn width homeOf (.result .unit (.scalar ty)) res = some enc ∧
        Reaches ctx
          (seqs
            [seqs
                [.store tagW (.slot addr) (off + 0) (.imm 0),
                  .store tagW (.slot addr) (off + width.bytes) (.imm 0)],
              .ite (.slot bad) (.store tagW (.slot addr) off (.imm 1))
                (seqs
                  [.store tagW (.slot addr) off (.imm 0),
                    .store acc (.slot addr) (off + width.bytes) (.slot r)])])
          fst { fst with mem := fst.mem.writeBytes ((fst.frame.slots addr).toNat + off) enc } := by
  have word : ty.bytes width = width.bytes ∨ ty.bytes width = 1 := by
    rcases width.valid with hw | hw <;> cases width <;> simp at hw <;> subst hw <;>
      cases ty <;> simp_all [Scalar.hasChecked, Scalar.bytes, Width.bytes, Width.bits]
  have hwBytes : width.bytes = 4 ∨ width.bytes = 8 := by
    rcases width.valid with hw | hw <;> simp [Width.bytes, hw]
  generalize hbase : (fst.frame.slots addr).toNat = base at fits writable ⊢
  have store :
    ∀ (st : Flat.State width.bits) (acc : Flat.Width) (k : Nat) (src : Flat.Operand),
      st.frame = fst.frame →
        st.mem.regions = fst.mem.regions →
        k + acc.bytes ≤ 2 * width.bytes →
        Reaches ctx (.store acc (.slot addr) (off + k) src) st
          { st with mem := st.mem.writeNat (base + off + k) acc.bytes (src.eval st.frame).toNat } :=
    fun st acc k src fr rg le => by
    have : 0 < acc.bytes := by cases acc <;> decide
    simpa [Nat.add_assoc] using
      Reaches.store (ctx := ctx) (st := st) (base := .slot addr) (offset := off + k) (src := src)
        (width := acc) (effectiveAddr_ofNat (base := base) (by omega) (by simp [fr, hbase]))
        (by
          simpa [Memory.writable, rg, Nat.add_assoc] using
            writable_within writable (start := k) (len := acc.bytes) le)
  have z :=
    Reaches.seqs_cons (ss := [_]) (store fst tagW 0 (.imm 0) rfl rfl (by omega))
      (store _ tagW width.bytes (.imm 0) rfl rfl (by omega))
  have app := writeBytes_append fst.mem (base + off) (Memory.natBytes 0 width.bytes)
    (Memory.natBytes 0 width.bytes)
  simp only [Memory.natBytes_length] at app
  simp only [Operand.eval_imm, BitVec.toNat_ofNat, Nat.zero_mod, tagBytes, Nat.add_zero,
    Memory.writeNat, app] at z
  have pay := result_payload width ty ht
  have size :
    (Layout.enumShape width
          (TyList.shapes width (.cons (.scalar ty) (.cons .unit .nil)))).size =
      2 * width.bytes :=
    result_size width ty ht
  have zeroW : Memory.natBytes 0 width.bytes = Layout.zeros width.bytes := by
    rcases hwBytes with h | h <;> rw [h] <;> decide
  rcases width.valid with hw | hw
  · simp only [Width.bytes, hw] at tagBytes accBytes fits writable z pay size zeroW word ⊢
    rcases result with ⟨n, rfl, nlt, badZ, rW⟩ | ⟨rfl, badNe⟩
    · have nSmall : n < 2 ^ 32 := by
        cases ty <;> simp_all [Scalar.size, Scalar.hasChecked, Scalar.bytes, Width.bytes, hw] <;> omega
      refine
        ⟨Memory.natBytes 0 4 ++ Memory.natBytes n (ty.bytes width) ++
            Layout.zeros (4 - ty.bytes width),
          by
          simp [Ty.encodeIn, Ty.encode, TyList.encodeAtIn, Layout.enumBytes, nlt, pay, size,
            Memory.natBytes_length, Layout.zeros, Width.bytes, Scalar.bytes, hw, List.map_const'],
          ?_⟩
      have t :=
        Reaches.seqs_cons (ss := [_]) z
          (Reaches.ite_false (cond := .slot bad) (a := .store tagW (.slot addr) off (.imm 1))
            (by simpa using badZ)
            (Reaches.seqs_cons (ss := [_]) (store _ tagW 0 (.imm 0) rfl rfl (by simp [Width.bytes, hw, tagBytes]))
              (store _ acc 4 (.slot r) rfl rfl
                (by simp only [Width.bytes, hw, accBytes]; rcases word with h | h <;> simp [h, Width.bytes, hw]))))
      simp only [Operand.eval_imm, Operand.eval_slot, rW, BitVec.toNat_ofNat, Nat.zero_mod,
        Nat.mod_eq_of_lt nSmall, tagBytes, accBytes, Memory.writeNat, hw] at t
      rw [writeBytes_inside _ _ 0 _ _ (by simp [tagBytes]),
        writeBytes_inside _ _ 4 _ _ (by simp; rcases word with h | h <;> simp [h, Width.bytes, hw])] at t
      rcases word with h | h <;> simp only [h, hw] at t ⊢ <;>
        simpa [zeroW, Layout.zeros, List.drop_append] using t
    · refine
        ⟨Memory.natBytes 1 4 ++ Memory.natBytes 0 4, by
          simp [Ty.encodeIn, TyList.encodeAtIn, Layout.enumBytes, pay, size,
            Memory.natBytes, Layout.zeros, Width.bytes, Scalar.bytes, hw, List.map_const'],
          ?_⟩
      have t :=
        Reaches.seqs_cons (ss := [_]) z
          (Reaches.ite_true (cond := .slot bad) (b :=
            seqs [.store tagW (.slot addr) off (.imm 0),
              .store acc (.slot addr) (off + 4) (.slot r)])
            (by simpa using badNe) (store _ tagW 0 (.imm 1) rfl rfl (by simp [Width.bytes, hw, tagBytes])))
      simp only [Operand.eval_imm, BitVec.toNat_ofNat, show 1 % 2 ^ 32 = 1 by decide,
        tagBytes, Memory.writeNat, hw] at t
      rw [writeBytes_inside _ _ 0 _ _ (by simp [tagBytes])] at t; simpa using t
  · simp only [Width.bytes, hw] at tagBytes accBytes fits writable z pay size zeroW word ⊢
    rcases result with ⟨n, rfl, nlt, badZ, rW⟩ | ⟨rfl, badNe⟩
    · have nSmall : n < 2 ^ 64 := by
        cases ty <;> simp_all [Scalar.size, Scalar.hasChecked, Scalar.bytes, Width.bytes, hw] <;> omega
      refine
        ⟨Memory.natBytes 0 8 ++ Memory.natBytes n (ty.bytes width) ++
            Layout.zeros (8 - ty.bytes width),
          by
          simp [Ty.encodeIn, Ty.encode, TyList.encodeAtIn, Layout.enumBytes, nlt, pay, size,
            Memory.natBytes_length, Layout.zeros, Width.bytes, Scalar.bytes, hw, List.map_const'],
          ?_⟩
      have t :=
        Reaches.seqs_cons (ss := [_]) z
          (Reaches.ite_false (cond := .slot bad) (a := .store tagW (.slot addr) off (.imm 1))
            (by simpa using badZ)
            (Reaches.seqs_cons (ss := [_]) (store _ tagW 0 (.imm 0) rfl rfl (by simp [Width.bytes, hw, tagBytes]))
              (store _ acc 8 (.slot r) rfl rfl
                (by simp only [Width.bytes, hw, accBytes]; rcases word with h | h <;> simp [h, Width.bytes, hw]))))
      simp only [Operand.eval_imm, Operand.eval_slot, rW, BitVec.toNat_ofNat, Nat.zero_mod,
        Nat.mod_eq_of_lt nSmall, tagBytes, accBytes, Memory.writeNat, hw] at t
      rw [writeBytes_inside _ _ 0 _ _ (by simp [tagBytes]),
        writeBytes_inside _ _ 8 _ _ (by simp; rcases word with h | h <;> simp [h, Width.bytes, hw])] at t
      rcases word with h | h <;> simp only [h, hw] at t ⊢ <;>
        simpa [zeroW, Layout.zeros, List.drop_append] using t
    · refine
        ⟨Memory.natBytes 1 8 ++ Memory.natBytes 0 8, by
          simp [Ty.encodeIn, TyList.encodeAtIn, Layout.enumBytes, pay, size,
            Memory.natBytes, Layout.zeros, Width.bytes, Scalar.bytes, hw, List.map_const'],
          ?_⟩
      have t :=
        Reaches.seqs_cons (ss := [_]) z
          (Reaches.ite_true (cond := .slot bad) (b :=
            seqs [.store tagW (.slot addr) off (.imm 0),
              .store acc (.slot addr) (off + 8) (.slot r)])
            (by simpa using badNe) (store _ tagW 0 (.imm 1) rfl rfl (by simp [Width.bytes, hw, tagBytes])))
      simp only [Operand.eval_imm, BitVec.toNat_ofNat, show 1 % 2 ^ 64 = 1 by decide,
        tagBytes, Memory.writeNat, hw] at t
      rw [writeBytes_inside _ _ 0 _ _ (by simp [tagBytes])] at t; simpa using t

/-! ## Wide (`u64`) checked operations on 32-bit targets -/

private structure ComputedWide (rlo rhi bad : Nat) (fst fst' : Flat.State 32)
    (res : Val) : Prop where
  slots : ∀ j, j < rlo → fst'.frame.slots j = fst.frame.slots j
  dataAddr : fst'.frame.dataAddr = fst.frame.dataAddr
  rest : fst'.mem = fst.mem ∧ fst'.world = fst.world ∧ fst'.cost = fst.cost
  result :
    (∃ n,
        res = .ok (.u64 n) ∧ n < 2 ^ 64 ∧ fst'.frame.slots bad = 0 ∧
          fst'.frame.slots rlo = BitVec.ofNat 32 (n % 2 ^ 32) ∧
          fst'.frame.slots rhi = BitVec.ofNat 32 (n / 2 ^ 32)) ∨
      (res = .err .unit ∧ fst'.frame.slots bad ≠ 0)

private structure ComputeReadyWide (fst : Flat.State 32) (alo ahi blo bhi : Flat.Operand)
    (x y r : Nat) : Prop where
  halo : alo.eval fst.frame = BitVec.ofNat 32 (x % 2 ^ 32)
  hahi : ahi.eval fst.frame = BitVec.ofNat 32 (x / 2 ^ 32)
  hblo : blo.eval fst.frame = BitVec.ofNat 32 (y % 2 ^ 32)
  hbhi : bhi.eval fst.frame = BitVec.ofNat 32 (y / 2 ^ 32)
  aloB : ∀ j, alo = .slot j → j < r
  ahiB : ∀ j, ahi = .slot j → j < r
  bloB : ∀ j, blo = .slot j → j < r
  bhiB : ∀ j, bhi = .slot j → j < r
  hx : x < 2 ^ 64
  hy : y < 2 ^ 64

private theorem compute_add_wide {ctx : Flat.Ctx 32} {fst : Flat.State 32}
    {alo ahi blo bhi : Flat.Operand} {x y r : Nat} {res : Val}
    (ready : ComputeReadyWide fst alo ahi blo bhi x y r)
    (h : CheckedOp.apply .w32 .add .u64 x y = some res) :
    ∃ fst',
      Reaches ctx
          (seqs
            [.bin r .add alo blo, .bin (r + 3) .ult (.slot r) alo,
              .bin (r + 4) .add ahi bhi, .bin (r + 5) .ult (.slot (r + 4)) ahi,
              .bin (r + 1) .add (.slot (r + 4)) (.slot (r + 3)),
              .bin (r + 6) .ult (.slot (r + 1)) (.slot (r + 4)),
              .bin (r + 2) .bor (.slot (r + 5)) (.slot (r + 6))])
          fst fst' ∧
        ComputedWide r (r + 1) (r + 2) fst fst' res := by
  obtain ⟨halo, hahi, hblo, hbhi, aloB, ahiB, bloB, bhiB, hx, hy⟩ := ready
  obtain ⟨exact, cases, sum, -, -⟩ := checked_apply h (by simpa [Scalar.size] using hx)
  obtain rfl := sum rfl
  refine
    ⟨_,
      Reaches.seqs_cons (Reaches.bin _ _ _ _ _)
        (Reaches.seqs_cons (Reaches.bin _ _ _ _ _)
          (Reaches.seqs_cons (Reaches.bin _ _ _ _ _)
            (Reaches.seqs_cons (Reaches.bin _ _ _ _ _)
              (Reaches.seqs_cons (Reaches.bin _ _ _ _ _)
                (Reaches.seqs_cons (Reaches.bin _ _ _ _ _) (Reaches.bin _ _ _ _ _)))))),
      ⟨fun j lt => by simp (disch := omega) [ite_eq_right], rfl, ⟨rfl, rfl, rfl⟩, ?_⟩⟩
  simp (disch := omega) [Operand.eval_set_above aloB, Operand.eval_set_above ahiB,
    Operand.eval_set_above bloB, Operand.eval_set_above bhiB,
    halo, hahi, hblo, hbhi, Flat.BinOp.eval, BitVec.ofNat_add_ofNat]
  let x0 := x % 2 ^ 32; let x1 := x / 2 ^ 32
  let y0 := y % 2 ^ 32; let y1 := y / 2 ^ 32
  have hx_d : x = x0 + 2 ^ 32 * x1 := by omega
  have hy_d : y = y0 + 2 ^ 32 * y1 := by omega
  have hdiv_eq : (x + y) / 2 ^ 32 = x1 + y1 + (x0 + y0) / 2 ^ 32 := by
    rw [show x + y = x0 + y0 + 2 ^ 32 * (x1 + y1) by omega]
    rw [Nat.add_mul_div_left _ _ (by decide), Nat.add_comm]
  have hc1 : (if ((x0 + y0) % 2 ^ 32 < x0) then 1 else 0) =
      if 2 ^ 32 ≤ x0 + y0 then 1 else 0 := by
    split <;> split <;> omega
  have hch1 : (if ((x1 + y1) % 2 ^ 32 < x1) then 1 else 0) =
      if 2 ^ 32 ≤ x1 + y1 then 1 else 0 := by
    split <;> split <;> omega
  have hlo : BitVec.ofNat 32 (x0 + y0) = BitVec.ofNat 32 ((x + y) % 2 ^ 32) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]; omega
  have hhi_eq : BitVec.ofNat 32 (x1 + y1) +
      (if ((x0 + y0) % 2 ^ 32 < x0) then (1#32 : BitVec 32) else 0#32) =
      BitVec.ofNat 32 ((x + y) / 2 ^ 32) := by
    apply BitVec.eq_of_toNat_eq
    rcases (by omega : x0 + y0 < 2 ^ 32 ∨ 2 ^ 32 ≤ x0 + y0) with hlt | hge
    · have hif : ((x0 + y0) % 2 ^ 32 < x0) = False := propext ⟨fun h => by omega, False.elim⟩
      simp [hif, BitVec.toNat_add, BitVec.toNat_ofNat]
      dsimp only [x0, x1, y0, y1] at hlt ⊢; omega
    · have hif : ((x0 + y0) % 2 ^ 32 < x0) = True := propext ⟨fun _ => trivial, fun _ => by omega⟩
      simp [hif, BitVec.toNat_add, BitVec.toNat_ofNat]
      dsimp only [x0, x1, y0, y1] at hge ⊢; omega
  rcases cases with ⟨lt, rfl⟩ | ⟨ge, rfl⟩
  · simp only [Scalar.size, Width.bits, Width.w32] at lt
    refine .inl ⟨x + y, rfl, lt, ?_, hlo, ?_⟩
    · refine ⟨by omega, ?_⟩
      split <;> simp only [show (1#32 : BitVec 32).toNat = 1 by decide, show (0#32 : BitVec 32).toNat = 0 by decide] <;> omega
    · simpa [x0, x1, y0, y1] using hhi_eq
  · simp only [Scalar.size, Width.bits, Width.w32] at ge
    refine .inr ⟨rfl, ?_⟩
    intro hc1_0
    by_cases h1 : (x / 2 ^ 32 + y / 2 ^ 32) % 2 ^ 32 < x / 2 ^ 32
    · have : 2 ^ 32 ≤ x / 2 ^ 32 + y / 2 ^ 32 := by omega
      omega
    · have hlt_sum : (x + y) % 2 ^ 32 < x % 2 ^ 32 := by omega
      have hlt_sum' : (x + y) % 4294967296 < x % 4294967296 := hlt_sum
      simp only [hlt_sum', ↓reduceIte, show (1#32 : BitVec 32).toNat = 1 by decide]
      omega

private theorem compute_sub_wide {ctx : Flat.Ctx 32} {fst : Flat.State 32}
    {alo ahi blo bhi : Flat.Operand} {x y r : Nat} {res : Val}
    (ready : ComputeReadyWide fst alo ahi blo bhi x y r)
    (h : CheckedOp.apply .w32 .sub .u64 x y = some res) :
    ∃ fst',
      Reaches ctx
          (seqs
            [.bin (r + 3) .ult alo blo, .bin r .sub alo blo,
              .bin (r + 1) .sub ahi bhi, .bin (r + 1) .sub (.slot (r + 1)) (.slot (r + 3)),
              .bin (r + 4) .ult ahi bhi, .bin (r + 5) .eq ahi bhi,
              .bin (r + 6) .band (.slot (r + 5)) (.slot (r + 3)),
              .bin (r + 2) .bor (.slot (r + 4)) (.slot (r + 6))])
          fst fst' ∧
        ComputedWide r (r + 1) (r + 2) fst fst' res := by
  obtain ⟨halo, hahi, hblo, hbhi, aloB, ahiB, bloB, bhiB, hx, hy⟩ := ready
  obtain ⟨exact, cases, -, -, diff⟩ := checked_apply h (by simpa [Scalar.size] using hx)
  refine
    ⟨_,
      Reaches.seqs_cons (Reaches.bin _ _ _ _ _)
        (Reaches.seqs_cons (Reaches.bin _ _ _ _ _)
          (Reaches.seqs_cons (Reaches.bin _ _ _ _ _)
            (Reaches.seqs_cons (Reaches.bin _ _ _ _ _)
              (Reaches.seqs_cons (Reaches.bin _ _ _ _ _)
                (Reaches.seqs_cons (Reaches.bin _ _ _ _ _)
                  (Reaches.seqs_cons (Reaches.bin _ _ _ _ _) (Reaches.bin _ _ _ _ _))))))),
      ⟨fun j lt => by simp (disch := omega) [ite_eq_right], rfl, ⟨rfl, rfl, rfl⟩, ?_⟩⟩
  simp (disch := omega) [Operand.eval_set_above aloB, Operand.eval_set_above ahiB,
    Operand.eval_set_above bloB, Operand.eval_set_above bhiB,
    halo, hahi, hblo, hbhi, Flat.BinOp.eval,
    Nat.mod_eq_of_lt (show x % 2 ^ 32 < 2 ^ 32 from Nat.mod_lt _ (by decide)),
    Nat.mod_eq_of_lt (show y % 2 ^ 32 < 2 ^ 32 from Nat.mod_lt _ (by decide)),
    Nat.mod_eq_of_lt (show x / 2 ^ 32 < 2 ^ 32 by omega),
    Nat.mod_eq_of_lt (show y / 2 ^ 32 < 2 ^ 32 by omega),
    ofNat_eq_iff _ _ (show x / 2 ^ 32 < 2 ^ 32 by omega) (show y / 2 ^ 32 < 2 ^ 32 by omega)]
  rcases diff rfl with ⟨le, rfl⟩ | ⟨lt, rfl⟩
  · rcases cases with ⟨lt, rfl⟩ | ⟨ge, rfl⟩
    · have hle_div : y / 2 ^ 32 ≤ x / 2 ^ 32 := by omega
      have hbrw : x / 2 ^ 32 = y / 2 ^ 32 → ¬(x % 2 ^ 32 < y % 2 ^ 32) := fun heq => by omega
      have hbad : ((if x / 2 ^ 32 = y / 2 ^ 32 then (1 : BitVec 32) else 0) &&&
            (if x % 2 ^ 32 < y % 2 ^ 32 then (1 : BitVec 32) else 0)) = 0 := by
        by_cases heq : x / 2 ^ 32 = y / 2 ^ 32
        · simp [heq, hbrw heq]
        · simp [heq]
      refine .inl ⟨x - y, rfl, lt, ⟨hle_div, hbad⟩, ?_, ?_⟩
      · apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_sub, Nat.mod_eq_of_lt (show x % 2 ^ 32 < 2 ^ 32 by omega),
          Nat.mod_eq_of_lt (show y % 2 ^ 32 < 2 ^ 32 by omega)]
        omega
      · apply BitVec.eq_of_toNat_eq
        have h1 : (BitVec.ofNat 32 (x / 2 ^ 32) - BitVec.ofNat 32 (y / 2 ^ 32)).toNat =
            (2 ^ 32 + x / 2 ^ 32 - y / 2 ^ 32) % 2 ^ 32 := by
          simp [BitVec.toNat_sub, Nat.mod_eq_of_lt (show x / 2 ^ 32 < 2 ^ 32 by omega),
            Nat.mod_eq_of_lt (show y / 2 ^ 32 < 2 ^ 32 by omega)]
          omega
        rw [BitVec.toNat_sub, h1]
        by_cases hxb : x % 2 ^ 32 < y % 2 ^ 32
        · simp [hxb, BitVec.toNat_ofNat]; omega
        · simp [hxb, BitVec.toNat_ofNat]; omega
    · simp only [Scalar.size, Width.bits, Width.w32] at ge; omega
  · refine .inr ⟨rfl, ?_⟩
    have hlt_or : x / 2 ^ 32 < y / 2 ^ 32 ∨ (x / 2 ^ 32 = y / 2 ^ 32 ∧ x % 2 ^ 32 < y % 2 ^ 32) := by
      have hdiv_le : x / 2 ^ 32 ≤ y / 2 ^ 32 := Nat.div_le_div_right (by omega)
      by_cases hlt : x / 2 ^ 32 < y / 2 ^ 32
      · exact .inl hlt
      · have heq : x / 2 ^ 32 = y / 2 ^ 32 := by omega
        have hx_d : x = x % 2 ^ 32 + 2 ^ 32 * (x / 2 ^ 32) := by omega
        have hy_d : y = y % 2 ^ 32 + 2 ^ 32 * (y / 2 ^ 32) := by omega
        exact .inr ⟨heq, by omega⟩
    rcases hlt_or with hlt | ⟨heq, hbrw⟩
    · intro h0; omega
    · simp [show ¬(x / 2 ^ 32 < y / 2 ^ 32) by omega, heq, hbrw]

private theorem compute_mul_wide_arith {ctx : Flat.Ctx 32} {fst : Flat.State 32}
    {alo ahi blo bhi : Flat.Operand} {x y r : Nat}
    (halo : alo.eval fst.frame = BitVec.ofNat 32 (x % 2 ^ 32))
    (hahi : ahi.eval fst.frame = BitVec.ofNat 32 (x / 2 ^ 32))
    (hblo : blo.eval fst.frame = BitVec.ofNat 32 (y % 2 ^ 32))
    (hbhi : bhi.eval fst.frame = BitVec.ofNat 32 (y / 2 ^ 32))
    (aloB : ∀ j, alo = .slot j → j < r)
    (ahiB : ∀ j, ahi = .slot j → j < r)
    (bloB : ∀ j, blo = .slot j → j < r)
    (bhiB : ∀ j, bhi = .slot j → j < r)
    (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    let x0 := x % 2 ^ 32; let x1 := x / 2 ^ 32
    let y0 := y % 2 ^ 32; let y1 := y / 2 ^ 32
    let p0h := x0 * y0 / 2 ^ 32
    let p1l := x0 * y1 % 2 ^ 32
    let p2l := x1 * y0 % 2 ^ 32
    ∃ st9,
      Reaches ctx
        (seqs
          [.bin r .mul alo blo, .bin (r + 3) .mulhu alo blo,
            .bin (r + 4) .mul alo bhi, .bin (r + 5) .mulhu alo bhi,
            .bin (r + 6) .mul ahi blo, .bin (r + 7) .mulhu ahi blo,
            .bin (r + 8) .add (.slot (r + 3)) (.slot (r + 4)),
            .bin (r + 9) .ult (.slot (r + 8)) (.slot (r + 3)),
            .bin (r + 1) .add (.slot (r + 8)) (.slot (r + 6)),
            .bin (r + 10) .ult (.slot (r + 1)) (.slot (r + 8))])
        fst st9 ∧
      (∀ j < r, st9.frame.slots j = fst.frame.slots j) ∧
      st9.frame.dataAddr = fst.frame.dataAddr ∧ st9.mem = fst.mem ∧
      st9.world = fst.world ∧ st9.cost = fst.cost ∧
      st9.frame.slots r = BitVec.ofNat 32 (x0 * y0) ∧
      st9.frame.slots (r + 1) = BitVec.ofNat 32 ((p0h + p1l) % 2 ^ 32 + p2l) ∧
      st9.frame.slots (r + 5) = BitVec.ofNat 32 (x0 * y1 / 2 ^ 32) ∧
      st9.frame.slots (r + 7) = BitVec.ofNat 32 (x1 * y0 / 2 ^ 32) ∧
      st9.frame.slots (r + 9) = BitVec.ofNat 32 (if p0h + p1l ≥ 2 ^ 32 then 1 else 0) ∧
      st9.frame.slots (r + 10) = BitVec.ofNat 32 (if (p0h + p1l) % 2 ^ 32 + p2l ≥ 2 ^ 32 then 1 else 0) := by
  let x0 := x % 2 ^ 32; let x1 := x / 2 ^ 32
  let y0 := y % 2 ^ 32; let y1 := y / 2 ^ 32
  have hx0 : x0 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hy0 : y0 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hx1 : x1 < 2 ^ 32 := by omega
  have hy1 : y1 < 2 ^ 32 := by omega
  have eval_above : ∀ (f : Flat.Frame 32) (k : Nat) (v : Word 32), r ≤ k →
      (alo.eval (f.set k v) = alo.eval f ∧ ahi.eval (f.set k v) = ahi.eval f ∧
       blo.eval (f.set k v) = blo.eval f ∧ bhi.eval (f.set k v) = bhi.eval f) :=
    fun f k v hk => ⟨Operand.eval_set_above aloB hk f v, Operand.eval_set_above ahiB hk f v,
      Operand.eval_set_above bloB hk f v, Operand.eval_set_above bhiB hk f v⟩
  have hmulhu : ∀ (u v : Nat), u < 2 ^ 32 → v < 2 ^ 32 →
      Flat.BinOp.eval .mulhu (BitVec.ofNat 32 u) (BitVec.ofNat 32 v) = BitVec.ofNat 32 (u * v / 2 ^ 32) := by
    intro u v hu hv
    simp [Flat.BinOp.eval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv]
  let st0 : Flat.State 32 := { fst with frame := fst.frame.set r (BitVec.ofNat 32 (x0 * y0)) }
  have s0 : Reaches ctx (.bin r .mul alo blo) fst st0 :=
    Reaches.bin_to (ctx := ctx) (st := fst) (t := r) (op := .mul) (lhs := alo) (rhs := blo)
      (v := BitVec.ofNat 32 (x0 * y0)) (by simp [Flat.BinOp.eval, halo, hblo, BitVec.ofNat_mul_ofNat, x0, y0])
  let st1 : Flat.State 32 := { st0 with frame := st0.frame.set (r + 3) (BitVec.ofNat 32 (x0 * y0 / 2 ^ 32)) }
  have s1 : Reaches ctx (.bin (r + 3) .mulhu alo blo) st0 st1 :=
    Reaches.bin_to (ctx := ctx) (st := st0) (t := r + 3) (op := .mulhu) (lhs := alo) (rhs := blo)
      (v := BitVec.ofNat 32 (x0 * y0 / 2 ^ 32))
      (by simp [st0, (eval_above _ r _ (by omega)), halo, hblo, hmulhu _ _ hx0 hy0, x0, y0])
  let st2 : Flat.State 32 := { st1 with frame := st1.frame.set (r + 4) (BitVec.ofNat 32 (x0 * y1)) }
  have s2 : Reaches ctx (.bin (r + 4) .mul alo bhi) st1 st2 :=
    Reaches.bin_to (ctx := ctx) (st := st1) (t := r + 4) (op := .mul) (lhs := alo) (rhs := bhi)
      (v := BitVec.ofNat 32 (x0 * y1))
      (by simp [st1, st0, (eval_above _ (r+3) _ (by omega)), (eval_above _ r _ (by omega)), halo, hbhi,
        Flat.BinOp.eval, BitVec.ofNat_mul_ofNat, x0, y1])
  let st3 : Flat.State 32 := { st2 with frame := st2.frame.set (r + 5) (BitVec.ofNat 32 (x0 * y1 / 2 ^ 32)) }
  have s3 : Reaches ctx (.bin (r + 5) .mulhu alo bhi) st2 st3 :=
    Reaches.bin_to (ctx := ctx) (st := st2) (t := r + 5) (op := .mulhu) (lhs := alo) (rhs := bhi)
      (v := BitVec.ofNat 32 (x0 * y1 / 2 ^ 32))
      (by simp [st2, st1, st0, (eval_above _ (r+4) _ (by omega)), (eval_above _ (r+3) _ (by omega)),
        (eval_above _ r _ (by omega)), halo, hbhi, hmulhu _ _ hx0 hy1, x0, y1])
  let st4 : Flat.State 32 := { st3 with frame := st3.frame.set (r + 6) (BitVec.ofNat 32 (x1 * y0)) }
  have s4 : Reaches ctx (.bin (r + 6) .mul ahi blo) st3 st4 :=
    Reaches.bin_to (ctx := ctx) (st := st3) (t := r + 6) (op := .mul) (lhs := ahi) (rhs := blo)
      (v := BitVec.ofNat 32 (x1 * y0))
      (by simp [st3, st2, st1, st0, (eval_above _ (r+5) _ (by omega)), (eval_above _ (r+4) _ (by omega)),
        (eval_above _ (r+3) _ (by omega)), (eval_above _ r _ (by omega)), hahi, hblo,
        Flat.BinOp.eval, BitVec.ofNat_mul_ofNat, x1, y0])
  let st5 : Flat.State 32 := { st4 with frame := st4.frame.set (r + 7) (BitVec.ofNat 32 (x1 * y0 / 2 ^ 32)) }
  have s5 : Reaches ctx (.bin (r + 7) .mulhu ahi blo) st4 st5 :=
    Reaches.bin_to (ctx := ctx) (st := st4) (t := r + 7) (op := .mulhu) (lhs := ahi) (rhs := blo)
      (v := BitVec.ofNat 32 (x1 * y0 / 2 ^ 32))
      (by simp [st4, st3, st2, st1, st0, (eval_above _ (r+6) _ (by omega)), (eval_above _ (r+5) _ (by omega)),
        (eval_above _ (r+4) _ (by omega)), (eval_above _ (r+3) _ (by omega)),
        (eval_above _ r _ (by omega)), hahi, hblo, hmulhu _ _ hx1 hy0, x1, y0])
  let p0h := x0 * y0 / 2 ^ 32
  let p1l := x0 * y1 % 2 ^ 32
  let p2l := x1 * y0 % 2 ^ 32
  have hp0h : p0h < 2 ^ 32 := by have := Nat.mul_le_mul (by omega : x0 ≤ 2^32-1) (by omega : y0 ≤ 2^32-1); omega
  let st6 : Flat.State 32 := { st5 with frame := st5.frame.set (r + 8) (BitVec.ofNat 32 (p0h + x0 * y1)) }
  have s6 : Reaches ctx (.bin (r + 8) .add (.slot (r + 3)) (.slot (r + 4))) st5 st6 :=
    Reaches.bin_to (ctx := ctx) (st := st5) (t := r + 8) (op := .add) (lhs := .slot (r + 3)) (rhs := .slot (r + 4))
      (v := BitVec.ofNat 32 (p0h + x0 * y1))
      (by simp [st5, st4, st3, st2, st1, st0, Flat.BinOp.eval, Flat.Operand.eval, Frame.set_slots, BitVec.ofNat_add_ofNat, p0h])
  let st7 : Flat.State 32 := { st6 with frame := st6.frame.set (r + 9) (BitVec.ofNat 32 (if (p0h + p1l) ≥ 2 ^ 32 then 1 else 0)) }
  have s7 : Reaches ctx (.bin (r + 9) .ult (.slot (r + 8)) (.slot (r + 3))) st6 st7 :=
    Reaches.bin_to (ctx := ctx) (st := st6) (t := r + 9) (op := .ult) (lhs := .slot (r + 8)) (rhs := .slot (r + 3))
      (v := BitVec.ofNat 32 (if (p0h + p1l) ≥ 2 ^ 32 then 1 else 0))
      (by
        simp [st6, st5, st4, st3, st2, st1, st0, Flat.BinOp.eval, Flat.Operand.eval, Frame.set_slots, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hp0h]
        split <;> split <;> simp_all <;> omega)
  let st8 : Flat.State 32 := { st7 with frame := st7.frame.set (r + 1) (BitVec.ofNat 32 ((p0h + p1l) % 2 ^ 32 + p2l)) }
  have s8 : Reaches ctx (.bin (r + 1) .add (.slot (r + 8)) (.slot (r + 6))) st7 st8 :=
    Reaches.bin_to (ctx := ctx) (st := st7) (t := r + 1) (op := .add) (lhs := .slot (r + 8)) (rhs := .slot (r + 6))
      (v := BitVec.ofNat 32 ((p0h + p1l) % 2 ^ 32 + p2l))
      (by
        simp [st7, st6, st5, st4, st3, st2, st1, st0, Flat.BinOp.eval, Flat.Operand.eval, Frame.set_slots, BitVec.ofNat_add_ofNat]
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]; omega)
  let st9 : Flat.State 32 := { st8 with frame := st8.frame.set (r + 10) (BitVec.ofNat 32 (if ((p0h + p1l) % 2 ^ 32 + p2l) ≥ 2 ^ 32 then 1 else 0)) }
  have s9 : Reaches ctx (.bin (r + 10) .ult (.slot (r + 1)) (.slot (r + 8))) st8 st9 :=
    Reaches.bin_to (ctx := ctx) (st := st8) (t := r + 10) (op := .ult) (lhs := .slot (r + 1)) (rhs := .slot (r + 8))
      (v := BitVec.ofNat 32 (if ((p0h + p1l) % 2 ^ 32 + p2l) ≥ 2 ^ 32 then 1 else 0))
      (by
        simp [st8, st7, st6, st5, st4, st3, st2, st1, st0, Flat.BinOp.eval, Flat.Operand.eval, Frame.set_slots, BitVec.toNat_ofNat]
        have hmod_lt : (p0h + x0 * y1) % 2 ^ 32 = (p0h + p1l) % 2 ^ 32 := by omega
        rw [hmod_lt]
        by_cases h1 : (p0h + p1l) % 2 ^ 32 + p2l ≥ 2 ^ 32 <;> simp [h1] <;> omega)
  refine ⟨st9, s0.seq (s1.seq (s2.seq (s3.seq (s4.seq (s5.seq (s6.seq (s7.seq (s8.seq s9)))))))),
    fun j lt => by
      simp [st9, st8, st7, st6, st5, st4, st3, st2, st1, st0, Frame.set_slots,
        show j ≠ r by omega, show j ≠ r + 1 by omega, show j ≠ r + 3 by omega,
        show j ≠ r + 4 by omega, show j ≠ r + 5 by omega, show j ≠ r + 6 by omega,
        show j ≠ r + 7 by omega, show j ≠ r + 8 by omega, show j ≠ r + 9 by omega,
        show j ≠ r + 10 by omega],
    rfl, rfl, rfl, rfl,
    by simp only [st9, st8, st7, st6, st5, st4, st3, st2, st1, st0, Frame.set_slots, ↓reduceIte,
      show r ≠ r + 1 by omega, show r ≠ r + 3 by omega, show r ≠ r + 4 by omega,
      show r ≠ r + 5 by omega, show r ≠ r + 6 by omega, show r ≠ r + 7 by omega,
      show r ≠ r + 8 by omega, show r ≠ r + 9 by omega, show r ≠ r + 10 by omega]; rfl,
    by simp only [st9, st8, Frame.set_slots, ↓reduceIte, show r + 1 ≠ r + 10 by omega]; rfl,
    by simp only [st9, st8, st7, st6, st5, st4, st3, Frame.set_slots, ↓reduceIte,
      show r + 5 ≠ r + 6 by omega, show r + 5 ≠ r + 7 by omega, show r + 5 ≠ r + 8 by omega,
      show r + 5 ≠ r + 9 by omega, show r + 5 ≠ r + 10 by omega, show r + 5 ≠ r + 1 by omega]; rfl,
    by simp only [st9, st8, st7, st6, st5, Frame.set_slots, ↓reduceIte,
      show r + 7 ≠ r + 8 by omega, show r + 7 ≠ r + 9 by omega, show r + 7 ≠ r + 10 by omega,
      show r + 7 ≠ r + 1 by omega]; rfl,
    by simp only [st9, st8, st7, Frame.set_slots, ↓reduceIte,
      show r + 9 ≠ r + 1 by omega, show r + 9 ≠ r + 10 by omega]; rfl,
    by simp only [st9, Frame.set_slots, ↓reduceIte]; rfl⟩

private theorem compute_mul_wide_check {x y : Nat} {res : Val}
    (hx : x < 2 ^ 64) (hy : y < 2 ^ 64)
    (cases : x * y < 2 ^ 64 ∧ res = .ok (.scalar .u64 (x * y)) ∨
      2 ^ 64 ≤ x * y ∧ res = .err .unit) :
    let x0 := x % 2 ^ 32; let x1 := x / 2 ^ 32
    let y0 := y % 2 ^ 32; let y1 := y / 2 ^ 32
    let p0h := x0 * y0 / 2 ^ 32
    let p1l := x0 * y1 % 2 ^ 32; let p1h := x0 * y1 / 2 ^ 32
    let p2l := x1 * y0 % 2 ^ 32; let p2h := x1 * y0 / 2 ^ 32
    let b_both := if x1 ≠ 0 ∧ y1 ≠ 0 then 1 else 0
    let b_1h := if p1h ≠ 0 then 1 else 0
    let b_2h := if p2h ≠ 0 then 1 else 0
    let b_c1 := if p0h + p1l ≥ 2 ^ 32 then 1 else 0
    let b_c2 := if (p0h + p1l) % 2 ^ 32 + p2l ≥ 2 ^ 32 then 1 else 0
    (∃ n,
      res = .ok (.scalar .u64 n) ∧
        n < Scalar.size .w32 .u64 ∧
        BitVec.ofNat 32 (b_both ||| b_1h ||| b_2h ||| b_c1 ||| b_c2) = 0 ∧
        BitVec.ofNat 32 (x0 * y0) = BitVec.ofNat 32 (n % 2 ^ 32) ∧
        BitVec.ofNat 32 ((p0h + p1l) % 2 ^ 32 + p2l) = BitVec.ofNat 32 (n / 2 ^ 32)) ∨
    (res = .err .unit ∧ BitVec.ofNat 32 (b_both ||| b_1h ||| b_2h ||| b_c1 ||| b_c2) ≠ 0) := by
  intro x0 x1 y0 y1 p0h p1l p1h p2l p2h b_both b_1h b_2h b_c1 b_c2
  have hx_eq : x = x0 + 2 ^ 32 * x1 := by omega
  have hy_eq : y = y0 + 2 ^ 32 * y1 := by omega
  have hxy_decomp : x * y = x0 * y0 + 2 ^ 32 * (x0 * y1 + x1 * y0) + 2 ^ 64 * (x1 * y1) := by
    have hmul : (x0 + 2 ^ 32 * x1) * (y0 + 2 ^ 32 * y1) =
        x0 * y0 + 2 ^ 32 * (x0 * y1 + x1 * y0) + 2 ^ 64 * (x1 * y1) := by
      simp only [Nat.mul_add, Nat.add_mul]
      have ha : x0 * (2 ^ 32 * y1) = 2 ^ 32 * (x0 * y1) := by ac_rfl
      have hb : (2 ^ 32 * x1) * y0 = 2 ^ 32 * (x1 * y0) := by ac_rfl
      have hc : (2 ^ 32 * x1) * (2 ^ 32 * y1) = 2 ^ 64 * (x1 * y1) := by
        have h64 : 2 ^ 32 * 2 ^ 32 = 2 ^ 64 := by decide
        calc
          (2 ^ 32 * x1) * (2 ^ 32 * y1) = (2 ^ 32 * 2 ^ 32) * (x1 * y1) := by ac_rfl
          _ = 2 ^ 64 * (x1 * y1) := by rw [h64]
      rw [ha, hb, hc]; omega
    rw [← hx_eq, ← hy_eq] at hmul; exact hmul
  have hmul_lo : x0 * y0 % 2 ^ 32 = (x * y) % 2 ^ 32 := by
    rw [hxy_decomp, show (2 ^ 64 : Nat) = 2 ^ 32 * 2 ^ 32 by decide]; omega
  have hmul_hi_eq : p0h + p1l + p2l + 2 ^ 32 * (p1h + p2h + x1 * y1) = (x * y) / 2 ^ 32 := by
    rw [hxy_decomp]; omega
  rcases cases with ⟨lt, rfl⟩ | ⟨ge, rfl⟩
  · have hx1y1 : x1 * y1 = 0 := by omega
    have h1h : p1h = 0 := by omega
    have h2h : p2h = 0 := by omega
    have hsum_lt : p0h + p1l + p2l < 2 ^ 32 := by omega
    have hx1_or_y1 : x1 = 0 ∨ y1 = 0 := Nat.mul_eq_zero.1 hx1y1
    have h0_both : b_both = 0 := by rcases hx1_or_y1 with h0 | h0 <;> simp [b_both, h0]
    have h0_1h : b_1h = 0 := by simp [b_1h, h1h]
    have h0_2h : b_2h = 0 := by simp [b_2h, h2h]
    have h0_c1 : b_c1 = 0 := by simp [b_c1]; omega
    have h0_c2 : b_c2 = 0 := by simp [b_c2]; omega
    refine .inl ⟨x * y, rfl, (by simpa [Scalar.size, Width.bits, Width.w32] using lt),
      by simp [h0_both, h0_1h, h0_2h, h0_c1, h0_c2],
      by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, hmul_lo],
      by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]; rw [← hmul_hi_eq, h1h, h2h, hx1y1]; omega⟩
  · refine .inr ⟨rfl, ?_⟩
    have hc : x1 * y1 ≠ 0 ∨ p1h ≠ 0 ∨ p2h ≠ 0 ∨ 2 ^ 32 ≤ p0h + p1l ∨ 2 ^ 32 ≤ (p0h + p1l) % 2 ^ 32 + p2l := by
      rcases Nat.eq_zero_or_pos (x1 * y1) with hxy | hxy
      · rcases Nat.eq_zero_or_pos p1h with h1h | h1h
        · rcases Nat.eq_zero_or_pos p2h with h2h | h2h
          · by_cases hc1 : 2 ^ 32 ≤ p0h + p1l
            · exact .inr (.inr (.inr (.inl hc1)))
            · by_cases hc2 : 2 ^ 32 ≤ (p0h + p1l) % 2 ^ 32 + p2l
              · exact .inr (.inr (.inr (.inr hc2)))
              · exfalso
                have : x * y < 2 ^ 64 := by
                  have hx0y1 : x0 * y1 = p1l + 2 ^ 32 * p1h := by omega
                  have hx1y0 : x1 * y0 = p2l + 2 ^ 32 * p2h := by omega
                  have hx0y0 : x0 * y0 = x0 * y0 % 2 ^ 32 + 2 ^ 32 * p0h := by omega
                  rw [hxy_decomp, hx0y1, hx1y0, hx0y0, h1h, h2h, hxy]; omega
                omega
          · exact .inr (.inr (.inl (by omega)))
        · exact .inr (.inl (by omega))
      · exact .inl (by omega)
    intro h0
    have h0' := congrArg BitVec.toNat h0
    simp only [BitVec.toNat_ofNat, BitVec.toNat_zero] at h0'
    have hbor_le : b_both ||| b_1h ||| b_2h ||| b_c1 ||| b_c2 ≤ 1 := by
      dsimp only [b_both, b_1h, b_2h, b_c1, b_c2]
      rcases (by split <;> omega : (if x1 ≠ 0 ∧ y1 ≠ 0 then 1 else 0) = 0 ∨ (if x1 ≠ 0 ∧ y1 ≠ 0 then 1 else 0) = 1) with h1 | h1 <;>
      rcases (by split <;> omega : (if p1h ≠ 0 then 1 else 0) = 0 ∨ (if p1h ≠ 0 then 1 else 0) = 1) with h2 | h2 <;>
      rcases (by split <;> omega : (if p2h ≠ 0 then 1 else 0) = 0 ∨ (if p2h ≠ 0 then 1 else 0) = 1) with h3 | h3 <;>
      rcases (by split <;> omega : (if p0h + p1l ≥ 2 ^ 32 then 1 else 0) = 0 ∨ (if p0h + p1l ≥ 2 ^ 32 then 1 else 0) = 1) with h4 | h4 <;>
      rcases (by split <;> omega : (if (p0h + p1l) % 2 ^ 32 + p2l ≥ 2 ^ 32 then 1 else 0) = 0 ∨ (if (p0h + p1l) % 2 ^ 32 + p2l ≥ 2 ^ 32 then 1 else 0) = 1) with h5 | h5 <;>
      simp [h1, h2, h3, h4, h5]
    rw [Nat.mod_eq_of_lt (by omega : _ < 2 ^ 32)] at h0'
    have hb_or : ∀ a b c d e : Nat,
        (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) → (c = 0 ∨ c = 1) → (d = 0 ∨ d = 1) → (e = 0 ∨ e = 1) →
        a ||| b ||| c ||| d ||| e = 0 → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 := by
      intro a b c d e ha hb hc' hd he h
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc' with rfl | rfl <;>
        rcases hd with rfl | rfl <;> rcases he with rfl | rfl <;> simp at h ⊢
    have hzeros := hb_or b_both b_1h b_2h b_c1 b_c2
      (by dsimp only [b_both]; split <;> omega)
      (by dsimp only [b_1h]; split <;> omega)
      (by dsimp only [b_2h]; split <;> omega)
      (by dsimp only [b_c1]; split <;> omega)
      (by dsimp only [b_c2]; split <;> omega) h0'
    rcases hc with hxy | h1h | h2h | hc1 | hc2
    · have : b_both = 1 := by simp [b_both]; exact ⟨fun h => by simp [h] at hxy, fun h => by simp [h] at hxy⟩
      omega
    · have : b_1h = 1 := by simp [b_1h, h1h]
      omega
    · have : b_2h = 1 := by simp [b_2h, h2h]
      omega
    · have : b_c1 = 1 := by simp [b_c1]; omega
      omega
    · have : b_c2 = 1 := by simp [b_c2]; omega
      omega

private theorem compute_mul_wide {ctx : Flat.Ctx 32} {fst : Flat.State 32}
    {alo ahi blo bhi : Flat.Operand} {x y r : Nat} {res : Val}
    (ready : ComputeReadyWide fst alo ahi blo bhi x y r)
    (h : CheckedOp.apply .w32 .mul .u64 x y = some res) :
    ∃ fst',
      Reaches ctx
          (seqs
            [.bin r .mul alo blo, .bin (r + 3) .mulhu alo blo,
              .bin (r + 4) .mul alo bhi, .bin (r + 5) .mulhu alo bhi,
              .bin (r + 6) .mul ahi blo, .bin (r + 7) .mulhu ahi blo,
              .bin (r + 8) .add (.slot (r + 3)) (.slot (r + 4)),
              .bin (r + 9) .ult (.slot (r + 8)) (.slot (r + 3)),
              .bin (r + 1) .add (.slot (r + 8)) (.slot (r + 6)),
              .bin (r + 10) .ult (.slot (r + 1)) (.slot (r + 8)),
              .bin (r + 11) .ne ahi (.imm 0), .bin (r + 12) .ne bhi (.imm 0),
              .bin (r + 13) .band (.slot (r + 11)) (.slot (r + 12)),
              .bin (r + 14) .ne (.slot (r + 5)) (.imm 0),
              .bin (r + 15) .ne (.slot (r + 7)) (.imm 0),
              .bin (r + 2) .bor (.slot (r + 13)) (.slot (r + 14)),
              .bin (r + 2) .bor (.slot (r + 2)) (.slot (r + 15)),
              .bin (r + 2) .bor (.slot (r + 2)) (.slot (r + 9)),
              .bin (r + 2) .bor (.slot (r + 2)) (.slot (r + 10))])
          fst fst' ∧
        ComputedWide r (r + 1) (r + 2) fst fst' res := by
  obtain ⟨halo, hahi, hblo, hbhi, aloB, ahiB, bloB, bhiB, hx, hy⟩ := ready
  obtain ⟨exact, cases, -, prod, -⟩ := checked_apply h (by simpa [Scalar.size, Width.bits, Width.w32] using hx)
  obtain rfl := prod rfl
  let x0 := x % 2 ^ 32; let x1 := x / 2 ^ 32
  let y0 := y % 2 ^ 32; let y1 := y / 2 ^ 32
  have hx1 : x1 < 2 ^ 32 := by omega
  have hy1 : y1 < 2 ^ 32 := by omega
  let p0h := x0 * y0 / 2 ^ 32
  let p1l := x0 * y1 % 2 ^ 32; let p1h := x0 * y1 / 2 ^ 32
  let p2l := x1 * y0 % 2 ^ 32; let p2h := x1 * y0 / 2 ^ 32
  have hp1h : p1h < 2 ^ 32 := by have := Nat.mul_le_mul (by omega : x0 ≤ 2^32-1) (by omega : y1 ≤ 2^32-1); omega
  have hp2h : p2h < 2 ^ 32 := by have := Nat.mul_le_mul (by omega : x1 ≤ 2^32-1) (by omega : y0 ≤ 2^32-1); omega
  obtain ⟨st9, h_arith, h_pre9, h_da9, h_mem9, h_w9, h_c9, hr9, hr1_9, hr5_9, hr7_9, hr9_9, hr10_9⟩ :=
    compute_mul_wide_arith (ctx := ctx) halo hahi hblo hbhi aloB ahiB bloB bhiB hx hy
  have hahi9 : ahi.eval st9.frame = BitVec.ofNat 32 x1 := by
    cases ahi with
    | imm _ => exact hahi
    | slot s => simp only [Flat.Operand.eval] at hahi ⊢; rw [h_pre9 s (ahiB s rfl), hahi]
  have hbhi9 : bhi.eval st9.frame = BitVec.ofNat 32 y1 := by
    cases bhi with
    | imm _ => exact hbhi
    | slot s => simp only [Flat.Operand.eval] at hbhi ⊢; rw [h_pre9 s (bhiB s rfl), hbhi]
  have hne0 : ∀ u : Nat, u < 2 ^ 32 →
      Flat.BinOp.eval .ne (BitVec.ofNat 32 u) (BitVec.ofNat 32 0) = BitVec.ofNat 32 (if u ≠ 0 then 1 else 0) := by
    intro u hu
    simp [Flat.BinOp.eval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu]
    by_cases h : u = 0
    · simp [h]
    · simp [h]; intro heq; have := congrArg BitVec.toNat heq
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu] at this; exact h this
  let st10 : Flat.State 32 := { st9 with frame := st9.frame.set (r + 11) (BitVec.ofNat 32 (if x1 ≠ 0 then 1 else 0)) }
  have s10 : Reaches ctx (.bin (r + 11) .ne ahi (.imm 0)) st9 st10 :=
    Reaches.bin_to (by rw [hahi9]; exact hne0 x1 hx1)
  let st11 : Flat.State 32 := { st10 with frame := st10.frame.set (r + 12) (BitVec.ofNat 32 (if y1 ≠ 0 then 1 else 0)) }
  have s11 : Reaches ctx (.bin (r + 12) .ne bhi (.imm 0)) st10 st11 :=
    Reaches.bin_to (by
      rw [Operand.eval_set_above bhiB (by omega : r ≤ r + 11), hbhi9]; exact hne0 y1 hy1)
  let st12 : Flat.State 32 := { st11 with frame := st11.frame.set (r + 13) (BitVec.ofNat 32 (if x1 ≠ 0 ∧ y1 ≠ 0 then 1 else 0)) }
  have s12 : Reaches ctx (.bin (r + 13) .band (.slot (r + 11)) (.slot (r + 12))) st11 st12 :=
    Reaches.bin_to (by
      simp [st11, st10, Flat.BinOp.eval, Flat.Operand.eval, Frame.set_slots]
      by_cases hx1z : x1 = 0 <;> by_cases hy1z : y1 = 0 <;> simp [hx1z, hy1z])
  let st13 : Flat.State 32 := { st12 with frame := st12.frame.set (r + 14) (BitVec.ofNat 32 (if p1h ≠ 0 then 1 else 0)) }
  have s13 : Reaches ctx (.bin (r + 14) .ne (.slot (r + 5)) (.imm 0)) st12 st13 :=
    Reaches.bin_to (by
      simpa [st12, st11, st10, Flat.Operand.eval, Frame.set_slots, hr5_9] using hne0 p1h hp1h)
  let st14 : Flat.State 32 := { st13 with frame := st13.frame.set (r + 15) (BitVec.ofNat 32 (if p2h ≠ 0 then 1 else 0)) }
  have s14 : Reaches ctx (.bin (r + 15) .ne (.slot (r + 7)) (.imm 0)) st13 st14 :=
    Reaches.bin_to (by
      simpa [st13, st12, st11, st10, Flat.Operand.eval, Frame.set_slots, hr7_9] using hne0 p2h hp2h)
  let b_both := if x1 ≠ 0 ∧ y1 ≠ 0 then 1 else 0
  let b_1h := if p1h ≠ 0 then 1 else 0
  let b_2h := if p2h ≠ 0 then 1 else 0
  let b_c1 := if p0h + p1l ≥ 2 ^ 32 then 1 else 0
  let b_c2 := if (p0h + p1l) % 2 ^ 32 + p2l ≥ 2 ^ 32 then 1 else 0
  let st15 : Flat.State 32 := { st14 with frame := st14.frame.set (r + 2) (BitVec.ofNat 32 (b_both ||| b_1h)) }
  have s15 : Reaches ctx (.bin (r + 2) .bor (.slot (r + 13)) (.slot (r + 14))) st14 st15 :=
    Reaches.bin_to (by simp [st14, st13, st12, Flat.BinOp.eval, Flat.Operand.eval, Frame.set_slots, b_both, b_1h])
  let st16 : Flat.State 32 := { st15 with frame := st15.frame.set (r + 2) (BitVec.ofNat 32 (b_both ||| b_1h ||| b_2h)) }
  have s16 : Reaches ctx (.bin (r + 2) .bor (.slot (r + 2)) (.slot (r + 15))) st15 st16 :=
    Reaches.bin_to (by simp [st15, st14, Flat.BinOp.eval, Flat.Operand.eval, Frame.set_slots, b_2h])
  let st17 : Flat.State 32 := { st16 with frame := st16.frame.set (r + 2) (BitVec.ofNat 32 (b_both ||| b_1h ||| b_2h ||| b_c1)) }
  have s17 : Reaches ctx (.bin (r + 2) .bor (.slot (r + 2)) (.slot (r + 9))) st16 st17 :=
    Reaches.bin_to (by
      simp [st16, st15, st14, st13, st12, st11, st10, Flat.BinOp.eval, Flat.Operand.eval,
        Frame.set_slots, hr9_9, b_c1, p0h, p1l, x0, y0, y1, ← BitVec.ofNat_or])
  let st18 : Flat.State 32 := { st17 with frame := st17.frame.set (r + 2) (BitVec.ofNat 32 (b_both ||| b_1h ||| b_2h ||| b_c1 ||| b_c2)) }
  have s18 : Reaches ctx (.bin (r + 2) .bor (.slot (r + 2)) (.slot (r + 10))) st17 st18 :=
    Reaches.bin_to (by
      simp [st17, st16, st15, st14, st13, st12, st11, st10, Flat.BinOp.eval, Flat.Operand.eval,
        Frame.set_slots, hr10_9, b_c2, p0h, p1l, p2l, x0, x1, y0, y1, ← BitVec.ofNat_or])
  have h_tail : Reaches ctx
      (seqs [.bin (r + 11) .ne ahi (.imm 0), .bin (r + 12) .ne bhi (.imm 0),
        .bin (r + 13) .band (.slot (r + 11)) (.slot (r + 12)),
        .bin (r + 14) .ne (.slot (r + 5)) (.imm 0),
        .bin (r + 15) .ne (.slot (r + 7)) (.imm 0),
        .bin (r + 2) .bor (.slot (r + 13)) (.slot (r + 14)),
        .bin (r + 2) .bor (.slot (r + 2)) (.slot (r + 15)),
        .bin (r + 2) .bor (.slot (r + 2)) (.slot (r + 9)),
        .bin (r + 2) .bor (.slot (r + 2)) (.slot (r + 10))]) st9 st18 :=
    Reaches.seqs_cons s10 (Reaches.seqs_cons s11 (Reaches.seqs_cons s12 (Reaches.seqs_cons s13
      (Reaches.seqs_cons s14 (Reaches.seqs_cons s15 (Reaches.seqs_cons s16 (Reaches.seqs_cons s17
        (by simpa [seqs] using s18))))))))
  have hreach := Reaches.seqs_append h_arith h_tail
  have hpre : ∀ j < r, st18.frame.slots j = fst.frame.slots j := fun j lt => by
    simp [st18, st17, st16, st15, st14, st13, st12, st11, st10, Frame.set_slots,
      show j ≠ r + 2 by omega, show j ≠ r + 11 by omega, show j ≠ r + 12 by omega,
      show j ≠ r + 13 by omega, show j ≠ r + 14 by omega, show j ≠ r + 15 by omega, h_pre9 j lt]
  refine ⟨st18, by simpa [seqs] using hreach, ⟨hpre, h_da9, ⟨h_mem9, h_w9, h_c9⟩, ?_⟩⟩
  rw [show st18.frame.slots r = BitVec.ofNat 32 (x0 * y0) by
      simp only [st18, st17, st16, st15, st14, st13, st12, st11, st10, Frame.set_slots, ↓reduceIte,
        show r ≠ r + 2 by omega, show r ≠ r + 11 by omega, show r ≠ r + 12 by omega,
        show r ≠ r + 13 by omega, show r ≠ r + 14 by omega, show r ≠ r + 15 by omega, hr9]; rfl,
    show st18.frame.slots (r + 1) = BitVec.ofNat 32 ((p0h + p1l) % 2 ^ 32 + p2l) by
      simp only [st18, st17, st16, st15, st14, st13, st12, st11, st10, Frame.set_slots, ↓reduceIte,
        show r + 1 ≠ r + 2 by omega, show r + 1 ≠ r + 11 by omega, show r + 1 ≠ r + 12 by omega,
        show r + 1 ≠ r + 13 by omega, show r + 1 ≠ r + 14 by omega, show r + 1 ≠ r + 15 by omega, hr1_9]; rfl,
    show st18.frame.slots (r + 2) = BitVec.ofNat 32 (b_both ||| b_1h ||| b_2h ||| b_c1 ||| b_c2) by
      simp only [st18, Frame.set_slots, ↓reduceIte]]
  exact compute_mul_wide_check hx hy (by simpa [Scalar.size, Width.bits, Width.w32] using cases)

private theorem result_size_wide :
    Ty.size .w32 (.result .unit .u64) = 16 := by
  simp [Ty.size, Ty.shape, TyList.shapes, Layout.enumShape, Layout.payloadOffset, Layout.maxAlign,
    Layout.maxSize, Layout.roundUp, Scalar.bytes, Width.bytes, Width.bits, Width.w32]

private theorem result_payload_wide :
    Layout.payloadOffset .w32 (TyList.shapes .w32 (.cons .u64 (.cons .unit .nil))) = 8 := by
  simp [Layout.payloadOffset, TyList.shapes, Ty.shape, Layout.maxAlign, Scalar.bytes, Width.bytes,
    Width.bits, Width.w32, Layout.roundUp]

private theorem checked_tail_wide {ctx : Flat.Ctx 32} {fst : Flat.State 32}
    {homeOf : Path → Option PathHome} {rlo rhi bad addr off : Nat}
    (result :
      (∃ n,
          res = .ok (.u64 n) ∧ n < 2 ^ 64 ∧ fst.frame.slots bad = 0 ∧
            fst.frame.slots rlo = BitVec.ofNat 32 (n % 2 ^ 32) ∧
            fst.frame.slots rhi = BitVec.ofNat 32 (n / 2 ^ 32)) ∨
        (res = .err .unit ∧ fst.frame.slots bad ≠ 0))
    (fits : (fst.frame.slots addr).toNat + off + 16 ≤ 2 ^ 32)
    (writable : fst.mem.writable ((fst.frame.slots addr).toNat + off) 16 = true) :
    ∃ enc,
      Ty.encodeIn .w32 homeOf (.result .unit .u64) res = some enc ∧
        Reaches ctx
          (seqs
            [seqs
                [.store .w4 (.slot addr) (off + 0) (.imm 0),
                  .store .w4 (.slot addr) (off + 4) (.imm 0),
                  .store .w4 (.slot addr) (off + 8) (.imm 0),
                  .store .w4 (.slot addr) (off + 12) (.imm 0)],
              .ite (.slot bad) (.store .w4 (.slot addr) off (.imm 1))
                (seqs
                  [.store .w4 (.slot addr) off (.imm 0),
                    seqs
                      [.store .w4 (.slot addr) (off + 8 + 0) (.slot rlo),
                        .store .w4 (.slot addr) (off + 8 + 4) (.slot rhi)]])])
          fst { fst with mem := fst.mem.writeBytes ((fst.frame.slots addr).toNat + off) enc } := by
  generalize hbase : (fst.frame.slots addr).toNat = base at fits writable ⊢
  have store :
    ∀ (st : Flat.State 32) (k : Nat) (src : Flat.Operand),
      st.frame = fst.frame →
        st.mem.regions = fst.mem.regions →
        k + 4 ≤ 16 →
        Reaches ctx (.store .w4 (.slot addr) (off + k) src) st
          { st with mem := st.mem.writeNat (base + off + k) 4 (src.eval st.frame).toNat } :=
    fun st k src fr rg le => by
    simpa [Nat.add_assoc, Flat.Width.bytes] using
      Reaches.store (ctx := ctx) (st := st) (base := .slot addr) (offset := off + k) (src := src)
        (width := .w4) (effectiveAddr_ofNat (base := base) (by omega) (by simp [fr, hbase]))
        (by
          simpa [Memory.writable, rg, Nat.add_assoc, Flat.Width.bytes] using
            writable_within writable (start := k) (len := 4) le)
  have z :=
    Reaches.seqs_cons (ss := [_]) (store fst 0 (.imm 0) rfl rfl (by decide))
      (Reaches.seqs_cons (ss := [_]) (store _ 4 (.imm 0) rfl rfl (by decide))
        (Reaches.seqs_cons (ss := [_]) (store _ 8 (.imm 0) rfl rfl (by decide))
          (store _ 12 (.imm 0) rfl rfl (by decide))))
  have app1 := writeBytes_append fst.mem (base + off) (Memory.natBytes 0 4) (Memory.natBytes 0 4)
  have app2 := writeBytes_append fst.mem (base + off) (Memory.natBytes 0 4 ++ Memory.natBytes 0 4)
    (Memory.natBytes 0 4)
  have app3 := writeBytes_append fst.mem (base + off)
    (Memory.natBytes 0 4 ++ Memory.natBytes 0 4 ++ Memory.natBytes 0 4) (Memory.natBytes 0 4)
  simp only [Memory.natBytes_length, List.length_append] at app1 app2 app3
  simp only [Operand.eval_imm, BitVec.toNat_ofNat, Nat.zero_mod, Flat.Width.bytes, Nat.add_zero,
    Memory.writeNat, app1, app2, app3] at z
  have zero4 : Memory.natBytes 0 4 = Layout.zeros 4 := by decide
  have zero12 : Memory.natBytes 0 4 ++ Memory.natBytes 0 4 ++ Memory.natBytes 0 4 =
      Layout.zeros 12 := by decide
  rcases result with ⟨n, rfl, nlt, badZ, rloW, rhiW⟩ | ⟨rfl, badNe⟩
  · have hnat8 : Memory.natBytes n 8 = Memory.natBytes (n % 2 ^ 32) 4 ++ Memory.natBytes (n / 2 ^ 32) 4 := by
      apply List.ext_getElem
      · simp [Memory.natBytes_length]
      · intro i hi _
        simp only [Memory.natBytes_length] at hi
        have hmod_u8 : ∀ a b : Nat, a % 256 = b % 256 → UInt8.ofNat a = UInt8.ofNat b := by
          intro a b h
          apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
          simpa [BitVec.toNat_ofNat] using h
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (simp [Memory.natBytes, Nat.div_div_eq_div_mul];
           try (apply hmod_u8; omega))
    refine
      ⟨Memory.natBytes 0 4 ++ Layout.zeros 4 ++ Memory.natBytes n 8,
        by
        simp [Ty.encodeIn, Ty.encode, nlt, Scalar.size, result_payload_wide, result_size_wide,
          TyList.encodeAtIn, Layout.enumBytes, Memory.natBytes_length, Layout.zeros,
          Width.bytes, Width.bits, Width.w32, Scalar.bytes, List.map_const']
        rfl,
        ?_⟩
    let st_z : Flat.State 32 :=
      { fst with
        mem := fst.mem.writeBytes (base + off)
          (Memory.natBytes 0 4 ++ Memory.natBytes 0 4 ++ Memory.natBytes 0 4 ++ Memory.natBytes 0 4) }
    have t0 : Reaches ctx (.store .w4 (.slot addr) (off + 0) (.imm 0)) st_z
        { st_z with mem := st_z.mem.writeNat (base + off + 0) 4 0 } :=
      store st_z 0 (.imm 0) rfl (by simp [st_z, Memory.writeBytes]) (by decide)
    let st_0 := { st_z with mem := st_z.mem.writeNat (base + off + 0) 4 0 }
    have t1 : Reaches ctx (.store .w4 (.slot addr) (off + 8) (.slot rlo)) st_0
        { st_0 with mem := st_0.mem.writeNat (base + off + 8) 4 (fst.frame.slots rlo).toNat } :=
      store st_0 8 (.slot rlo) rfl (by simp [st_0, st_z, Memory.writeNat, Memory.writeBytes]) (by decide)
    let st_1 := { st_0 with mem := st_0.mem.writeNat (base + off + 8) 4 (fst.frame.slots rlo).toNat }
    have t2 : Reaches ctx (.store .w4 (.slot addr) (off + 12) (.slot rhi)) st_1
        { st_1 with mem := st_1.mem.writeNat (base + off + 12) 4 (fst.frame.slots rhi).toNat } :=
      store st_1 12 (.slot rhi) rfl (by simp [st_1, st_0, st_z, Memory.writeNat, Memory.writeBytes]) (by decide)
    have t :=
      Reaches.seqs_cons (ss := [_]) z
        (Reaches.ite_false (cond := .slot bad) (a := .store .w4 (.slot addr) off (.imm 1))
          (by simpa using badZ)
          (Reaches.seqs_cons (ss := [_]) (by simpa [st_z] using t0)
            (Reaches.seqs_cons (ss := [_]) (by simpa [st_z, st_0, Nat.add_assoc] using t1)
              (by simpa [st_z, st_0, st_1, seqs, Nat.add_assoc] using t2))))
    simp only [st_1, st_0, st_z, Operand.eval_imm, Operand.eval_slot, rloW, rhiW, BitVec.toNat_ofNat, Nat.zero_mod,
      Nat.mod_eq_of_lt (show n % 2 ^ 32 < 2 ^ 32 from Nat.mod_lt _ (by decide)),
      Nat.mod_eq_of_lt (show n / 2 ^ 32 < 2 ^ 32 by omega), Flat.Width.bytes, Memory.writeNat,
      ← Nat.add_assoc] at t
    have w0 := writeBytes_inside fst.mem (base + off) 0
      (Memory.natBytes 0 4 ++ Memory.natBytes 0 4 ++ Memory.natBytes 0 4 ++ Memory.natBytes 0 4)
      (Memory.natBytes 0 4) (by simp [Memory.natBytes_length])
    simp only [Nat.add_zero] at w0
    have w8 := writeBytes_inside fst.mem (base + off) 8
      (List.take 0 (Memory.natBytes 0 4 ++ Memory.natBytes 0 4 ++ Memory.natBytes 0 4 ++ Memory.natBytes 0 4) ++
        Memory.natBytes 0 4 ++
        List.drop (0 + (Memory.natBytes 0 4).length)
          (Memory.natBytes 0 4 ++ Memory.natBytes 0 4 ++ Memory.natBytes 0 4 ++ Memory.natBytes 0 4))
      (Memory.natBytes (n % 2 ^ 32) 4) (by simp [Memory.natBytes_length])
    have w12 := writeBytes_inside fst.mem (base + off) 12
      (List.take 8 (List.take 0 (Memory.natBytes 0 4 ++ Memory.natBytes 0 4 ++ Memory.natBytes 0 4 ++ Memory.natBytes 0 4) ++
          Memory.natBytes 0 4 ++
          List.drop (0 + (Memory.natBytes 0 4).length)
            (Memory.natBytes 0 4 ++ Memory.natBytes 0 4 ++ Memory.natBytes 0 4 ++ Memory.natBytes 0 4)) ++
        Memory.natBytes (n % 2 ^ 32) 4 ++
        List.drop (8 + (Memory.natBytes (n % 2 ^ 32) 4).length)
          (List.take 0 (Memory.natBytes 0 4 ++ Memory.natBytes 0 4 ++ Memory.natBytes 0 4 ++ Memory.natBytes 0 4) ++
            Memory.natBytes 0 4 ++
            List.drop (0 + (Memory.natBytes 0 4).length)
              (Memory.natBytes 0 4 ++ Memory.natBytes 0 4 ++ Memory.natBytes 0 4 ++ Memory.natBytes 0 4)))
      (Memory.natBytes (n / 2 ^ 32) 4) (by simp [Memory.natBytes_length])
    simp only [List.append_assoc] at w0 w8 w12
    rw [w0, w8, w12] at t
    rw [hnat8]
    simpa [seqs, zero4, Layout.zeros, Memory.natBytes_length, List.drop_append, List.take_append,
      List.drop_of_length_le (by simp [Memory.natBytes_length] : 8 ≥ (Memory.natBytes (n % 2 ^ 32) 4).length),
      List.append_assoc] using t
  · refine
      ⟨Memory.natBytes 1 4 ++ Layout.zeros 12,
        by
        simp [Ty.encodeIn, TyList.encodeAtIn, Layout.enumBytes, result_payload_wide, result_size_wide,
          Memory.natBytes, Layout.zeros, Width.bytes, Width.bits, Width.w32, Scalar.bytes, List.map_const']
        rfl,
        ?_⟩
    let st_z : Flat.State 32 :=
      { fst with
        mem := fst.mem.writeBytes (base + off)
          (Memory.natBytes 0 4 ++ Memory.natBytes 0 4 ++ Memory.natBytes 0 4 ++ Memory.natBytes 0 4) }
    have t0 : Reaches ctx (.store .w4 (.slot addr) (off + 0) (.imm 1)) st_z
        { st_z with mem := st_z.mem.writeNat (base + off + 0) 4 1 } :=
      store st_z 0 (.imm 1) rfl (by simp [st_z, Memory.writeBytes]) (by decide)
    have t :=
      Reaches.seqs_cons (ss := [_]) z
        (Reaches.ite_true (cond := .slot bad) (b :=
          seqs [.store .w4 (.slot addr) off (.imm 0),
            seqs [.store .w4 (.slot addr) (off + 8 + 0) (.slot rlo),
              .store .w4 (.slot addr) (off + 8 + 4) (.slot rhi)]])
          (by simpa using badNe) (by simpa [st_z] using t0))
    simp only [st_z, Operand.eval_imm, BitVec.toNat_ofNat, show 1 % 2 ^ 32 = 1 by decide,
      Flat.Width.bytes, Memory.writeNat] at t
    have w0 := writeBytes_inside fst.mem (base + off) 0
      (Memory.natBytes 0 4 ++ Memory.natBytes 0 4 ++ Memory.natBytes 0 4 ++ Memory.natBytes 0 4)
      (Memory.natBytes 1 4) (by simp [Memory.natBytes_length])
    simp only [Nat.add_zero, List.append_assoc] at w0
    rw [w0] at t
    rw [show Memory.natBytes 0 4 ++ (Memory.natBytes 0 4 ++ Memory.natBytes 0 4) = Layout.zeros 12 by decide] at t
    simpa [seqs, Layout.zeros, List.drop_append] using t

/-- A checked operation simulates, by the lemmas about its computation and `checked_tail`. -/
public theorem checked_sim (width : Width) (op : CheckedOp) (ty : Scalar) (lhs rhs : Atom) :
    ExpSim width (.checked op ty lhs rhs) := by
  intro run low chk st fst out before eval
  have lowered := before.lowered
  simp only [lowerExp_checked, lowerChecked, M.bind_ok] at lowered
  have chkTy : chk.ty = some (.result .unit (.scalar ty)) := by
    have h := before.typed; simp only [Check.typeOf, except_bind_ok] at h
    obtain ⟨_, -, _, -, eq⟩ := h
    split at eq <;>
      simp_all [pure, Except.pure, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
  simp only [Exp.eval, before.inv.runOk.coreWidth] at eval
  obtain ⟨x, y, hx, hy, eval⟩ := evalScalar_both eval
  obtain ⟨res, applied, rfl⟩ := Option.map_eq_some_iff.1 eval
  have start := before.start chkTy
  have ltx := start.inv.atom_lt (Atom.evalScalar_eval hx)
  have lty := start.inv.atom_lt (Atom.evalScalar_eval hy)
  have hc := CheckedOp.hasChecked_of_apply applied
  have notI32 : ty ≠ .i32 := by
    rintro rfl; simp [Scalar.hasChecked] at hc
  by_cases hwide : width.bytes < ty.bytes width
  · have hw32 : width = .w32 := by
      rcases width.valid with hw | hw
      · cases width; simp at hw; subst hw; rfl
      · exfalso; cases ty <;> simp [Scalar.bytes, Width.bytes, hw] at hwide
    have hty64 : ty = .u64 := by
      cases ty <;> simp_all [Scalar.hasChecked, Scalar.bytes, Width.bytes, Width.w32]
    subst hw32 hty64
    have hwideS : low.scope.width.bytes < Scalar.bytes low.scope.width .u64 := by
      rw [before.inv.scopeWidth]; exact hwide
    simp only [hwideS, ↓reduceIte, M.bind_ok] at lowered
    obtain ⟨⟨c₁, alo, ahi⟩, m₁, h₁, ⟨c₂, blo, bhi⟩, m₂, h₂, rest⟩ := lowered
    have h4lt8 : Width.w32.bytes < Scalar.bytes Width.w32 .u64 := by decide
    obtain ⟨fst₁, r₁, f₁, halo, hahi⟩ := atomWide_word start.inv h₁ (Atom.evalScalar_eval hx) h4lt8
    have g₁ := grows_atomWide _ _ _ _ _ h₁
    have inv₁ := (f₁.inv start.inv).realloc (start.inv.allocated.grow g₁)
    obtain ⟨fst₂, r₂, f₂, hblo, hbhi⟩ := atomWide_word inv₁ h₂ (Atom.evalScalar_eval hy) h4lt8
    have halo' : alo.eval fst₂.frame = BitVec.ofNat 32 (x % 2 ^ 32) := by
      have haloB : ∀ j, alo = .slot j → j < m₁.nextSlot :=
        fun j hj => atomWide_below start.inv (Atom.evalScalar_eval hx) h₁ j (by simp [hj, operandSlots])
      cases alo with
      | imm _ => simpa [Width.bits, Width.w32] using halo
      | slot j =>
        have hj := haloB j rfl
        have hslot := f₂.slots j hj
        dsimp only [Flat.Operand.eval] at halo ⊢
        rw [← hslot] at halo
        simpa [Width.bits, Width.w32] using halo
    have hahi' : ahi.eval fst₂.frame = BitVec.ofNat 32 (x / 2 ^ 32) := by
      have hahiB : ∀ j, ahi = .slot j → j < m₁.nextSlot :=
        fun j hj => atomWide_below start.inv (Atom.evalScalar_eval hx) h₁ j (by simp [hj, operandSlots])
      cases ahi with
      | imm _ => simpa [Width.bits, Width.w32] using hahi
      | slot j =>
        have hj := hahiB j rfl
        have hslot := f₂.slots j hj
        dsimp only [Flat.Operand.eval] at hahi ⊢
        rw [← hslot] at hahi
        simpa [Width.bits, Width.w32] using hahi
    have g₂ := grows_atomWide _ _ _ _ _ h₂
    have reach : ∀ s₁ s₂, Reaches run.flat s₁ fst₂ s₂ →
        Reaches run.flat (seqs [c₁, c₂, s₁]) { fst with cost := fst.cost + 1 } s₂ :=
      fun _ _ hs => r₁.seq (r₂.seq hs)
    have fresh : OnlyFresh low.before { fst with cost := fst.cost + 1 } fst₂ :=
      f₁.trans (f₂.mono g₁.slots)
    cases hd : low.dest with
    | none =>
      obtain ⟨code, after⟩ := M.pure_ok.1 (hd ▸ rest)
      exact
        code ▸
          hd ▸
          before.stores chkTy fresh ⟨g₁.trans g₂, after ▸ .refl _⟩ (by simp) fun _ =>
            ⟨fst₂, r₁.seq r₂, hd ▸ OnlyFresh.refl m₂ fst₂⟩
    | slot n | pair n | wide _ _ => simp [hd, memDest, M.bind_ok] at rest
    | mem addr off =>
      obtain ⟨_, _, ⟨rfl, rfl⟩, rlo, _, ⟨rfl, rfl⟩, rhi, _, ⟨rfl, rfl⟩, bad, _, ⟨rfl, rfl⟩, rest⟩ := by
        simpa only [hd, memDest, M.pure_ok, M.bind_ok, freshSlot_ok, before.inv.scopeWidth,
          result_size_wide, result_payload_wide] using rest
      have addrBelow : addr < m₂.nextSlot :=
        Nat.lt_of_lt_of_le ((hd ▸ start.dest).reads addr (by simp [destReads])) (g₁.trans g₂).slots
      have computeReady : ComputeReadyWide fst₂ alo ahi blo bhi x y m₂.nextSlot :=
        ⟨halo', hahi', by simpa [Width.bits, Width.w32] using hblo,
          by simpa [Width.bits, Width.w32] using hbhi,
          fun j h => Nat.lt_of_lt_of_le (atomWide_below start.inv.tick (Atom.evalScalar_eval hx) h₁ j (by simp [h, operandSlots])) g₂.slots,
          fun j h => Nat.lt_of_lt_of_le (atomWide_below start.inv.tick (Atom.evalScalar_eval hx) h₁ j (by simp [h, operandSlots])) g₂.slots,
          fun j h => atomWide_below (start.inv.realloc (start.inv.allocated.grow g₁)).tick (Atom.evalScalar_eval hy) h₂ j (by simp [h, operandSlots]),
          fun j h => atomWide_below (start.inv.realloc (start.inv.allocated.grow g₁)).tick (Atom.evalScalar_eval hy) h₂ j (by simp [h, operandSlots]),
          by simpa [Scalar.size] using ltx, by simpa [Scalar.size] using lty⟩
      cases op <;>
        simp only [M.pure_ok, M.bind_ok, zeroBytes, Width.bytes, Width.w32,
          show 16 ≤ unrollLimit by decide, ↓reduceIte,
          show pieces 4 16 = [(0, .w4), (4, .w4), (8, .w4), (12, .w4)] by decide,
          copy, List.map, Scalar.bytes, show (4 : Nat) < 8 by decide, ↓reduceIte] at rest
      all_goals
        obtain ⟨tagW, a₇, tagOk, cp, a₈, ⟨accW, a₉, accOk, rfl, rfl⟩, code, after⟩ := by
          simpa only [M.pure_ok, M.bind_ok, freshSlot_ok, and_assoc, exists_and_left, exists_eq_left,
            exists_eq_left'] using rest
        obtain ⟨tagBytes, rfl⟩ := accessOf_ok tagOk
        obtain ⟨accBytes, rfl⟩ := accessOf_ok accOk
        obtain rfl : tagW = .w4 := by cases tagW <;> simp [Flat.Width.bytes] at tagBytes <;> rfl
        obtain rfl : accW = .w4 := by cases accW <;> simp [Flat.Width.bytes] at accBytes <;> rfl
        obtain ⟨fst₃, compReach, computed⟩ :
          ∃ fst₃,
            Reaches run.flat _ fst₂ fst₃ ∧
              ComputedWide m₂.nextSlot (m₂.nextSlot + 1) (m₂.nextSlot + 2) fst₂ fst₃ res := by
          first
          | exact compute_add_wide computeReady applied
          | exact compute_sub_wide computeReady applied
          | exact compute_mul_wide computeReady applied
        refine
          code ▸
            hd ▸
            before.stores chkTy fresh
              ⟨g₁.trans g₂,
                after ▸
                  ⟨by
                    simp; omega, Nat.le_refl _, Nat.le_refl _, id, Nat.le_refl _, Nat.le_refl _⟩⟩
              (by simp) fun ready => ?_
        rw [hd] at ready ⊢
        obtain ⟨fits, writable⟩ :=
          DestOk.room ready (by rw [result_size_wide]; decide)
        rw [result_size_wide] at fits writable
        have addrSame := computed.slots addr addrBelow
        obtain ⟨memSame, worldSame, costSame⟩ := computed.rest
        obtain ⟨enc, encOk, tail⟩ :=
          checked_tail_wide (homeOf := homeIn run low.scope) (ctx := run.flat) computed.result
            (by rw [addrSame]; simpa [Width.bits, Width.w32] using fits)
            (by rw [addrSame, memSame]; exact writable)
        have eff : effectiveAddr (fst₂.frame.slots addr) off = (fst₂.frame.slots addr).toNat + off :=
          effectiveAddr_ofNat (by have fits' : (fst₂.frame.slots addr).toNat + off + 16 ≤ 2 ^ 32 := fits; omega) rfl
        exact
          ⟨_, reach _ _ (compReach.seq tail), enc, encOk, computed.slots, computed.dataAddr, by
            simp only [eff, addrSame, memSame]; rfl, worldSame, costSame⟩
  · have hwideS : ¬(low.scope.width.bytes < ty.bytes low.scope.width) := by
      rw [before.inv.scopeWidth]; exact hwide
    simp only [hwideS, ↓reduceIte, M.bind_ok] at lowered
    obtain ⟨⟨c₁, a⟩, m₁, h₁, ⟨c₂, b⟩, m₂, h₂, rest⟩ := lowered
    obtain ⟨fst₂, reach, reach₂, operands⟩ := operands_reach start.inv h₁ h₂ hx hy
    have g₁ := grows_atomOperand _ _ _ _ _ h₁; have g₂ := grows_atomOperand _ _ _ _ _ h₂
    cases hd : low.dest with
    | none =>
      obtain ⟨code, after⟩ := M.pure_ok.1 (hd ▸ rest)
      exact
        code ▸
          hd ▸
          before.stores chkTy operands.fresh ⟨g₁.trans g₂, after ▸ .refl _⟩ (by simp) fun _ =>
            ⟨fst₂, reach₂, hd ▸ OnlyFresh.refl m₂ fst₂⟩
    | slot n
    | pair n
    | wide _ _ => simp [hd, memDest, M.bind_ok] at rest
    | mem addr
      off =>
      obtain ⟨_, _, ⟨rfl, rfl⟩, r, a₃, ⟨rfl, rfl⟩, bad, a₄, ⟨rfl, rfl⟩, rest⟩ := by
        simpa only [hd, memDest, M.pure_ok, M.bind_ok, freshSlot_ok, before.inv.scopeWidth,
          result_size width ty hwide, result_payload width ty hwide] using rest
      have addrBelow : addr < m₂.nextSlot :=
        Nat.lt_of_lt_of_le ((hd ▸ start.dest).reads addr (by simp [destReads])) (g₁.trans g₂).slots
      have hSize : ty.size width = 2 ^ width.bits ∨ ty.size width ≤ 256 := by
        rcases width.valid with hw | hw <;> cases width <;> simp at hw <;> subst hw <;>
          cases ty <;> simp_all [Scalar.hasChecked, Scalar.size, Scalar.bytes, Width.bytes, Width.bits]
      have computeReady : ComputeReady width fst₂ a b x y m₂.nextSlot ty :=
        ⟨by simpa [Scalar.word_of_ne width notI32] using operands.first, by
          simpa [Scalar.word_of_ne width notI32] using operands.second, fun j h =>
          Nat.lt_of_lt_of_le (atomOperand_below start.inv (h ▸ h₁)) g₂.slots, fun j h =>
          atomOperand_below (start.inv.realloc (start.inv.allocated.grow g₁)) (h ▸ h₂), ltx, lty,
          hSize⟩
      cases op <;>
        simp only [M.pure_ok, M.bind_ok, zeroBytes,
          show 2 * width.bytes ≤ unrollLimit by
            rcases width.valid with hw | hw <;> simp [Width.bytes, hw, unrollLimit],
          ↓reduceIte, copy, List.map] at rest
      case' mul => split at rest
      all_goals
        obtain ⟨tagW, a₇, tagOk, cp, a₈, ⟨k, a₉, kOk, acc, a₁₀, accOk, rfl, rfl⟩, code, after⟩ := by
          simpa only [M.pure_ok, M.bind_ok, freshSlot_ok, and_assoc, exists_and_left, exists_eq_left,
            exists_eq_left'] using rest
        obtain ⟨tagBytes, rfl⟩ := accessOf_ok tagOk; obtain ⟨rfl, rfl⟩ := wordBytes_ok kOk
        obtain ⟨accBytes, rfl⟩ := accessOf_ok accOk
        obtain ⟨fst₃, compReach, computed⟩ :
          ∃ fst₃,
            Reaches run.flat _ fst₂ fst₃ ∧
              Computed width m₂.nextSlot (m₂.nextSlot + 1) fst₂ fst₃ res ty :=
          by
          first
          | exact compute_add computeReady applied
          | exact compute_sub computeReady applied
          | (rename_i hfull; simpa only [hfull, ↓reduceIte] using compute_mul computeReady applied)
        refine
          code ▸
            hd ▸
            before.stores chkTy operands.fresh
              ⟨g₁.trans g₂,
                after ▸
                  ⟨by
                    simp; omega, Nat.le_refl _, Nat.le_refl _, id, Nat.le_refl _, Nat.le_refl _⟩⟩
              (by simp) fun ready => ?_
        rw [hd] at ready ⊢
        obtain ⟨fits, writable⟩ :=
          DestOk.room ready (by rw [result_size width ty hwide]; rcases width.valid with hw | hw <;> simp [Width.bytes, hw])
        rw [result_size width ty hwide] at fits writable
        have addrSame := computed.slots addr addrBelow;
        obtain ⟨memSame, worldSame, costSame⟩ := computed.rest
        have hfits_lt : (fst₂.frame.slots addr).toNat < 2 ^ width.bits := BitVec.isLt _
        have htag_bytes : tagW.bytes = width.bytes := by
          rcases width.valid with hw | hw <;> simp [Width.bits, Width.bytes, hw] at tagBytes ⊢ <;>
            cases tagW <;> simp [Flat.Width.bytes] at tagBytes ⊢
        obtain ⟨enc, encOk, tail⟩ :=
          checked_tail (homeOf := homeIn run low.scope) (ctx := run.flat) (off := off) hc hwide tagBytes
            accBytes computed.result
            (by rw [addrSame]; rw [← htag_bytes] at fits; rcases width.valid with hw | hw <;>
                simp [Width.bits, Width.bytes, hw] at fits htag_bytes ⊢ <;> omega)
            (by rw [addrSame, memSame]; exact writable)
        have eff : effectiveAddr (fst₂.frame.slots addr) off = (fst₂.frame.slots addr).toNat + off :=
          effectiveAddr_ofNat (by rcases width.valid with hw | hw <;> simp [Width.bits, Width.bytes, hw] at fits ⊢ <;> omega) rfl
        have hpieces : pieces width.bytes (2 * width.bytes) = [(0, tagW), (width.bytes, tagW)] := by
          rcases width.valid with hw | hw <;> cases tagW <;>
            simp [Width.bits, Width.bytes, hw, Flat.Width.bytes] at tagBytes ⊢
          · decide
          · decide
        let fst₄ : Flat.State width.bits :=
          { fst₃ with mem := fst₃.mem.writeBytes ((fst₃.frame.slots addr).toNat + off) enc }
        have tail' :
            Reaches run.flat
              (seqs
                [seqs
                    ((pieces width.bytes (2 * width.bytes)).map fun p =>
                      .store p.2 (.slot addr) (off + p.1) (.imm 0)),
                  .ite (.slot (m₂.nextSlot + 1)) (.store tagW (.slot addr) off (.imm 1))
                    (seqs
                      [.store tagW (.slot addr) off (.imm 0),
                        .store acc (.slot addr) (off + width.bytes) (.slot m₂.nextSlot)])])
              fst₃ fst₄ := by
          rw [hpieces]; dsimp only [List.map]; exact tail
        exact
          ⟨fst₄, reach _ _ (compReach.seq tail'), enc, encOk, computed.slots, computed.dataAddr,
            by simp only [fst₄, eff, addrSame, memSame], worldSame, costSame⟩

end Millipede.Lower.Sim
