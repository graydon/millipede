module

public import Millipede.Target.Thumb.Encode

@[expose] public section

/-!
# The Thumb-2 decoder and the codec laws

`decode bs` reads the first halfword of `bs`. If its top five bits are `11101`, `11110` or
`11111`, the instruction is 32 bits long, and the decoder reads the second halfword and decodes
the number `hw1 * 2^16 + hw2` in two stages. First `parse` dispatches on the fixed bits and reads
the operand fields, ignoring bits that do not select the class. Then `decodeWide` re-encodes the
parsed instruction and accepts it only if it is a valid 32-bit instruction whose encoding is
exactly the number read. Every other halfword is a 16-bit instruction, which `decodeNarrow`
decodes strictly into the same instruction type. The 16-bit forms are the ones a compiler for
the subset commonly emits: shifts by an immediate, `adds` and `subs` of registers and of small
immediates, `movs`, `cmp`, `adds` and `subs` of an 8-bit immediate, the register operations
`ands`, `eors`, `lsls`, `lsrs`, `asrs`, `rsbs` of zero, `cmp`, `cmn`, `orrs` and `muls`, register
moves, `bx`, loads and stores with a register offset or a scaled immediate, `sp`-relative loads,
stores and additions, conditional and unconditional branches and `svc #0`. Outside an IT block,
which the model does not support, every 16-bit data-processing instruction sets the flags except
a register move and an addition to `sp`.

The laws say that decoding inverts encoding for every encodable instruction, and that a decoded
instruction never claims more bytes than it was given.
-/

namespace Millipede.Thumb

/-- A 4-bit register field read from a number. -/
abbrev rg (x : Nat) : Reg := BitVec.ofNat 4 x

/-- The lenient parser of a 32-bit encoding `w = hw1 * 2^16 + hw2`. -/
def parse (w : Nat) : Option Instr :=
  let op := w / 2097152 % 16
  let s := decide (w / 1048576 % 2 = 1)
  let n := rg (w / 65536)
  let d := rg (w / 256)
  let m := rg w
  let mod : BitVec 12 := BitVec.ofNat 12 (w / 67108864 % 2 * 2048 + w / 4096 % 8 * 256 + w % 256)
  if w / 134217728 = 30 then
    if w / 32768 % 2 = 0 then
      if w / 33554432 % 2 = 0 then
        if op = 2 ∧ w / 65536 % 16 = 15 then some (.movImm s d mod)
        else if op = 8 ∧ s ∧ w / 256 % 16 = 15 then some (.cmpImm true n mod)
        else if op = 13 ∧ s ∧ w / 256 % 16 = 15 then some (.cmpImm false n mod)
        else some (.dpImm (DpOp.ofBits op) s d n mod)
      else if w / 1048576 % 32 = 0 then some (.addw false d n mod)
      else if w / 1048576 % 32 = 10 then some (.addw true d n mod)
      else if w / 1048576 % 32 = 4 ∨ w / 1048576 % 32 = 12 then
        some (.movw (w / 1048576 % 32 = 12) d
          (BitVec.ofNat 16 (w / 65536 % 16 * 4096 + w / 67108864 % 2 * 2048 + w / 4096 % 8 * 256 +
            w % 256)))
      else none
    else
      let sb := w / 67108864 % 2
      let imm11 := w % 2048
      let j1 := w / 8192 % 2
      let j2 := w / 2048 % 2
      if w / 4096 % 2 = 1 then
        let imm : BitVec 24 := BitVec.ofNat 24 (sb * 8388608 + j1 * 4194304 + j2 * 2097152 +
          w / 65536 % 1024 * 2048 + imm11)
        if w / 16384 % 2 = 1 then some (.bl imm) else some (.b imm)
      else if w / 4194304 % 16 < 14 then
        some (.bcond (Cond.ofBits (w / 4194304 % 16)) (BitVec.ofNat 20 (sb * 524288 +
          j2 * 262144 + j1 * 131072 + w / 65536 % 64 * 2048 + imm11)))
      else none
  else if w / 33554432 = 117 then
    if op = 2 ∧ w / 65536 % 16 = 15 then
      some (.shImm (ShOp.ofBits (w / 16 % 4)) s d m (BitVec.ofNat 5 (w / 4096 % 8 * 4 + w / 64 % 4)))
    else if op = 8 ∧ s ∧ w / 256 % 16 = 15 then some (.cmpReg true n m)
    else if op = 13 ∧ s ∧ w / 256 % 16 = 15 then some (.cmpReg false n m)
    else some (.dpReg (DpOp.ofBits op) s d n m)
  else if w / 16777216 = 0xFA then some (.shReg (ShOp.ofBits (w / 2097152 % 4)) s d n m)
  else if w / 16777216 = 0xFB then
    if w / 1048576 % 8 = 0 then some (.mul false d n m)
    else if w / 1048576 % 8 = 1 then some (.div true d n m)
    else if w / 1048576 % 8 = 3 then some (.div false d n m)
    else none
  else if w / 16777216 = 0xF8 then
    if w / 8388608 % 2 = 1 then
      some (.ldst s (Width.ofBits (w / 2097152 % 4)) (rg (w / 4096)) n (BitVec.ofNat 12 w))
    else
      some (.ldstReg s (Width.ofBits (w / 2097152 % 4)) (rg (w / 4096)) n m (BitVec.ofNat 2 (w / 16)))
  else none

/-- Decode a 32-bit encoding, which is accepted only if it is the encoding of a valid 32-bit
instruction. -/
def decodeWide (w : Nat) : Option Instr :=
  (parse w).bind fun i => if i.valid && i.wide && encN i == w then some i else none

/-- The strict decoder of the 16-bit encodings of the subset. -/
def decodeNarrow (h : Nat) : Option Instr :=
  let lo (x : Nat) : Reg := BitVec.ofNat 4 (x % 8)
  let t := lo h
  let n := lo (h / 8)
  let m := lo (h / 64)
  if h / 2048 < 3 then
    some (.shImm (ShOp.ofBits (h / 2048)) true t n (BitVec.ofNat 5 (h / 64)))
  else if h / 2048 = 3 then
    let op := if h / 512 % 2 = 0 then DpOp.add else DpOp.sub
    if h / 1024 % 2 = 0 then some (.dpReg op true t n m)
    else some (.dpImm op true t n (BitVec.ofNat 12 (h / 64 % 8)))
  else if h / 8192 = 1 then
    let d := lo (h / 256)
    let imm : BitVec 12 := BitVec.ofNat 12 (h % 256)
    match h / 2048 % 4 with
    | 0 => some (.movImm true d imm)
    | 1 => some (.cmpImm false d imm)
    | 2 => some (.dpImm .add true d d imm)
    | _ => some (.dpImm .sub true d d imm)
  else if h / 1024 = 0x10 then
    match h / 64 % 16 with
    | 0 => some (.dpReg .and true t t n)
    | 1 => some (.dpReg .eor true t t n)
    | 2 => some (.shReg .lsl true t t n)
    | 3 => some (.shReg .lsr true t t n)
    | 4 => some (.shReg .asr true t t n)
    | 9 => some (.dpImm .rsb true t n 0)
    | 10 => some (.cmpReg false t n)
    | 11 => some (.cmpReg true t n)
    | 12 => some (.dpReg .orr true t t n)
    | 13 => some (.mul true t n t)
    | _ => none
  else if h / 256 = 0x46 then
    let d := h / 128 % 2 * 8 + h % 8
    if d ≠ 15 ∧ h / 8 % 16 ≠ 15 then some (.shImm .lsl false (rg d) (rg (h / 8)) 0) else none
  else if h / 128 = 0x8E ∧ h % 8 = 0 then
    if h / 8 % 16 ≠ 15 then some (.bx (rg (h / 8))) else none
  else if h / 4096 = 5 then
    let ld := decide (h / 2048 % 2 = 1)
    match h / 512 % 4 with
    | 0 => some (.ldstReg ld .w t n m 0)
    | 1 => some (.ldstReg ld .h t n m 0)
    | 2 => some (.ldstReg ld .b t n m 0)
    | _ => none
  else if h / 4096 = 6 then
    some (.ldst (decide (h / 2048 % 2 = 1)) .w t n (BitVec.ofNat 12 (h / 64 % 32 * 4)))
  else if h / 4096 = 7 then
    some (.ldst (decide (h / 2048 % 2 = 1)) .b t n (BitVec.ofNat 12 (h / 64 % 32)))
  else if h / 4096 = 8 then
    some (.ldst (decide (h / 2048 % 2 = 1)) .h t n (BitVec.ofNat 12 (h / 64 % 32 * 2)))
  else if h / 4096 = 9 then
    some (.ldst (decide (h / 2048 % 2 = 1)) .w (lo (h / 256)) 13 (BitVec.ofNat 12 (h % 256 * 4)))
  else if h / 2048 = 21 then
    some (.addw false (lo (h / 256)) 13 (BitVec.ofNat 12 (h % 256 * 4)))
  else if h / 256 = 0xB0 then
    some (.addw (h / 128 % 2 = 1) 13 13 (BitVec.ofNat 12 (h % 128 * 4)))
  else if h / 4096 = 13 then
    if h / 256 % 16 < 14 then
      some (.bcond (Cond.ofBits (h / 256 % 16)) ((BitVec.ofNat 8 h).signExtend 20))
    else if h = 0xDF00 then some .svc
    else none
  else if h / 2048 = 28 then some (.b ((BitVec.ofNat 11 h).signExtend 24 ||| 0x600000))
  else none

/-- The little-endian halfword of two bytes. -/
def half (b0 b1 : UInt8) : Nat := b0.toNat + 256 * b1.toNat

/-- Whether a first halfword begins a 32-bit encoding. -/
def isWide (h : Nat) : Bool := h / 2048 ≥ 29

/-- The decoder, which returns the instruction at the start of the bytes and its length, 2 or
4. -/
def decode : List UInt8 → Option (Instr × Nat)
  | b0 :: b1 :: rest =>
    if isWide (half b0 b1) then
      match rest with
      | b2 :: b3 :: _ => (decodeWide (half b0 b1 * 65536 + half b2 b3)).map (·, 4)
      | _ => none
    else (decodeNarrow (half b0 b1)).map (·, 2)
  | _ => none

/-! ## The split fields

Each split field is cut into its pieces before `omega` reads them back, since `omega` does not
relate several quotients of one number by itself. -/

theorem encMod_spec (imm : BitVec 12) : ∃ a b c, a < 256 ∧ b < 8 ∧ c < 2 ∧
    imm = BitVec.ofNat 12 (a + 256 * b + 2048 * c) ∧ encMod imm = c * 67108864 + b * 4096 + a :=
  ⟨imm.toNat % 256, imm.toNat / 256 % 8, imm.toNat / 2048, by omega, by omega,
    by have := imm.isLt; omega, BitVec.eq_of_toNat_eq (by simp; omega), by simp only [encMod]⟩

theorem sh_spec (sh : BitVec 5) : ∃ p q, p < 8 ∧ q < 4 ∧ sh = BitVec.ofNat 5 (4 * p + q) ∧
    sh.toNat / 4 = p ∧ sh.toNat % 4 = q :=
  ⟨sh.toNat / 4, sh.toNat % 4, by have := sh.isLt; omega, by omega,
    BitVec.eq_of_toNat_eq (by simp; omega), rfl, rfl⟩

theorem encW_spec (imm : BitVec 16) : ∃ a b c e, a < 256 ∧ b < 8 ∧ c < 2 ∧ e < 16 ∧
    imm = BitVec.ofNat 16 (a + 256 * b + 2048 * c + 4096 * e) ∧
    encW imm = e * 65536 + c * 67108864 + b * 4096 + a :=
  ⟨imm.toNat % 256, imm.toNat / 256 % 8, imm.toNat / 2048 % 2, imm.toNat / 4096, by omega,
    by omega, by omega, by have := imm.isLt; omega, BitVec.eq_of_toNat_eq (by simp; omega), by simp only [encW]⟩

theorem encBr_spec (imm : BitVec 24) : ∃ a b c e f, a < 2048 ∧ b < 1024 ∧ c < 2 ∧ e < 2 ∧ f < 2 ∧
    imm = BitVec.ofNat 24 (a + 2048 * b + 2097152 * c + 4194304 * e + 8388608 * f) ∧
    encBr imm = f * 67108864 + b * 65536 + e * 8192 + c * 2048 + a :=
  ⟨imm.toNat % 2048, imm.toNat / 2048 % 1024, imm.toNat / 2097152 % 2, imm.toNat / 4194304 % 2,
    imm.toNat / 8388608, by omega, by omega, by omega, by omega, by have := imm.isLt; omega,
    BitVec.eq_of_toNat_eq (by simp; omega), by simp only [encBr]⟩

theorem encBc_spec (imm : BitVec 20) : ∃ a b c e f, a < 2048 ∧ b < 64 ∧ c < 2 ∧ e < 2 ∧ f < 2 ∧
    imm = BitVec.ofNat 20 (a + 2048 * b + 131072 * c + 262144 * e + 524288 * f) ∧
    encBc imm = f * 67108864 + b * 65536 + c * 8192 + e * 2048 + a :=
  ⟨imm.toNat % 2048, imm.toNat / 2048 % 64, imm.toNat / 131072 % 2, imm.toNat / 262144 % 2,
    imm.toNat / 524288, by omega, by omega, by omega, by omega, by have := imm.isLt; omega,
    BitVec.eq_of_toNat_eq (by simp; omega), by simp only [encBc]⟩

end Millipede.Thumb

namespace Millipede.Thumb

theorem Reg.gen_iff (k : Reg) : k.gen = true ↔ k.toNat ≠ 13 ∧ k.toNat ≠ 15 := by
  simp only [Reg.gen, Bool.and_eq_true, bne_iff_ne, ne_eq, ← BitVec.toNat_inj]; rfl

theorem ofNat_congr {n x y : Nat} (h : x % 2 ^ n = y % 2 ^ n) : BitVec.ofNat n x = BitVec.ofNat n y :=
  BitVec.eq_of_toNat_eq (by simpa using h)

theorem ofNat_eq {n w : Nat} {x : BitVec n} (h : w % 2 ^ n = x.toNat) : BitVec.ofNat n w = x :=
  BitVec.eq_of_toNat_eq (by simpa using h)

theorem DpOp.ofBits_of_eq {x : Nat} {o : DpOp} (h : x = o.bits) : DpOp.ofBits x = o := by
  subst h; simp
theorem ShOp.ofBits_of_eq {x : Nat} {o : ShOp} (h : x = o.bits) : ShOp.ofBits x = o := by
  subst h; simp
theorem Width.ofBits_of_eq {x : Nat} {o : Width} (h : x = o.bits) : Width.ofBits x = o := by
  subst h; simp
theorem Cond.ofBits_of_eq {x : Nat} {o : Cond} (h : x = o.bits) : Cond.ofBits x = o := by
  subst h; simp

/-- Turn the validity of an instruction into facts about its register fields that `omega`
reads. -/
scoped macro "valid_tac" hv:ident : tactic => `(tactic| (
  simp only [Instr.valid, Reg.gen, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq,
    ne_eq, Bool.not_eq_true', Bool.not_eq_eq_eq_not, Bool.not_true, Bool.not_and,
    ← BitVec.toNat_inj, BitVec.reduceToNat, BitVec.toNat_ofNat, reduceCtorEq, false_or, or_false,
    true_and, and_true, false_and, and_false, Bool.false_eq_true, Bool.true_eq_false] at $hv:ident))

/-- Read the dispatch of `parse` on the encoding `w`, deciding each condition with `omega`, then
compare the fields. -/
scoped macro "parse_core" : tactic => `(tactic| (
  simp only [parse, decide_eq_true_eq]
  simp (disch := omega) only [ite_eq_left, ite_eq_right]
  simp only [Option.some.injEq, Instr.dpImm.injEq, Instr.dpReg.injEq, Instr.addw.injEq,
    Instr.movImm.injEq, Instr.movw.injEq, Instr.shImm.injEq, Instr.shReg.injEq,
    Instr.cmpImm.injEq, Instr.cmpReg.injEq, Instr.mul.injEq, Instr.div.injEq, Instr.ldst.injEq,
    Instr.ldstReg.injEq, Instr.b.injEq, Instr.bl.injEq, Instr.bcond.injEq, true_and, and_true]
  all_goals (try and_intros)
  all_goals first
    | (congr 1; omega)
    | (refine ofNat_eq ?_; simp only [Nat.reducePow]; omega)
    | (apply decide_eq_true; omega)
    | (apply decide_eq_false; omega)
    | (refine DpOp.ofBits_of_eq ?_; simp only [DpOp.bits]; omega)
    | (refine ShOp.ofBits_of_eq ?_; simp only [ShOp.bits]; omega)
    | (refine Width.ofBits_of_eq ?_; simp only [Width.bits]; omega)
    | (refine Cond.ofBits_of_eq ?_; simp only [Cond.bits]; omega)))

/-- Name the encoding `w`, given as a sum of fields, and read it back. A split immediate is
described by the equation `t`, which is cleared after use, since extra facts can make `omega`
give up. -/
scoped syntax "parse_tac" (ppSpace ident)? : tactic
macro_rules
  | `(tactic| parse_tac) => `(tactic| (
    generalize hw : encN _ = w
    simp only [encN, DpOp.bits, ShOp.bits, Width.bits, Cond.bits, Bool.toNat_true,
      Bool.toNat_false, Bool.not_true, Bool.not_false] at hw
    parse_core))
  | `(tactic| parse_tac $t:ident) => `(tactic| (
    generalize hw : encN _ = w
    simp only [encN, $t:ident, DpOp.bits, ShOp.bits, Width.bits, Cond.bits, Bool.toNat_true,
      Bool.toNat_false, Bool.not_true, Bool.not_false] at hw
    clear $t
    parse_core))

set_option maxHeartbeats 2000000 in
theorem parse_dpImm (op : DpOp) (s : Bool) (d n : Reg) (imm : BitVec 12)
    (hv : (Instr.dpImm op s d n imm).valid = true) :
    parse (encN (.dpImm op s d n imm)) = some (.dpImm op s d n imm) := by
  obtain ⟨a, b, c, ha, hb, hc, rfl, he⟩ := encMod_spec imm
  cases op <;> cases s <;> valid_tac hv <;> parse_tac he

set_option maxHeartbeats 2000000 in
theorem parse_dpReg (op : DpOp) (s : Bool) (d n m : Reg)
    (hv : (Instr.dpReg op s d n m).valid = true) :
    parse (encN (.dpReg op s d n m)) = some (.dpReg op s d n m) := by
  cases op <;> cases s <;> valid_tac hv <;> parse_tac

set_option maxHeartbeats 2000000 in
theorem parse_addw (sub : Bool) (d n : Reg) (imm : BitVec 12)
    (hv : (Instr.addw sub d n imm).valid = true) :
    parse (encN (.addw sub d n imm)) = some (.addw sub d n imm) := by
  obtain ⟨a, b, c, ha, hb, hc, rfl, he⟩ := encMod_spec imm
  cases sub <;> valid_tac hv <;> parse_tac he

set_option maxHeartbeats 2000000 in
theorem parse_movImm (s : Bool) (d : Reg) (imm : BitVec 12)
    (hv : (Instr.movImm s d imm).valid = true) :
    parse (encN (.movImm s d imm)) = some (.movImm s d imm) := by
  obtain ⟨a, b, c, ha, hb, hc, rfl, he⟩ := encMod_spec imm
  cases s <;> valid_tac hv <;> parse_tac he

set_option maxHeartbeats 2000000 in
theorem parse_movw (top : Bool) (d : Reg) (imm : BitVec 16)
    (hv : (Instr.movw top d imm).valid = true) :
    parse (encN (.movw top d imm)) = some (.movw top d imm) := by
  obtain ⟨a, b, c, e, ha, hb, hc, he', rfl, he⟩ := encW_spec imm
  cases top <;> valid_tac hv <;> parse_tac he

set_option maxHeartbeats 2000000 in
theorem parse_shImm (op : ShOp) (s : Bool) (d m : Reg) (sh : BitVec 5)
    (hv : (Instr.shImm op s d m sh).valid = true) :
    parse (encN (.shImm op s d m sh)) = some (.shImm op s d m sh) := by
  obtain ⟨p, q, hp, hq, rfl, e1, e2⟩ := sh_spec sh
  cases op <;> cases s <;> valid_tac hv <;>
    generalize hw : encN _ = w <;>
    simp only [encN, e1, e2, ShOp.bits, Bool.toNat_true, Bool.toNat_false] at hw <;>
    clear e1 e2 <;> parse_core

set_option maxHeartbeats 2000000 in
theorem parse_shReg (op : ShOp) (s : Bool) (d n m : Reg)
    (hv : (Instr.shReg op s d n m).valid = true) :
    parse (encN (.shReg op s d n m)) = some (.shReg op s d n m) := by
  cases op <;> cases s <;> valid_tac hv <;> parse_tac

set_option maxHeartbeats 2000000 in
theorem parse_cmpImm (neg : Bool) (n : Reg) (imm : BitVec 12)
    (hv : (Instr.cmpImm neg n imm).valid = true) :
    parse (encN (.cmpImm neg n imm)) = some (.cmpImm neg n imm) := by
  obtain ⟨a, b, c, ha, hb, hc, rfl, he⟩ := encMod_spec imm
  cases neg <;> valid_tac hv <;> parse_tac he

set_option maxHeartbeats 2000000 in
theorem parse_cmpReg (neg : Bool) (n m : Reg) (hv : (Instr.cmpReg neg n m).valid = true) :
    parse (encN (.cmpReg neg n m)) = some (.cmpReg neg n m) := by
  cases neg <;> valid_tac hv <;> parse_tac

set_option maxHeartbeats 2000000 in
theorem parse_mul (s : Bool) (d n m : Reg) (hv : (Instr.mul s d n m).valid = true) :
    parse (encN (.mul s d n m)) = some (.mul s d n m) := by
  cases s <;> valid_tac hv <;> parse_tac

set_option maxHeartbeats 2000000 in
theorem parse_div (sg : Bool) (d n m : Reg) (hv : (Instr.div sg d n m).valid = true) :
    parse (encN (.div sg d n m)) = some (.div sg d n m) := by
  cases sg <;> valid_tac hv <;> parse_tac

set_option maxHeartbeats 2000000 in
theorem parse_ldst (ld : Bool) (wd : Width) (t n : Reg) (imm : BitVec 12)
    (hv : (Instr.ldst ld wd t n imm).valid = true) :
    parse (encN (.ldst ld wd t n imm)) = some (.ldst ld wd t n imm) := by
  cases ld <;> cases wd <;> valid_tac hv <;> parse_tac

set_option maxHeartbeats 2000000 in
theorem parse_ldstReg (ld : Bool) (wd : Width) (t n m : Reg) (sh : BitVec 2)
    (hv : (Instr.ldstReg ld wd t n m sh).valid = true) :
    parse (encN (.ldstReg ld wd t n m sh)) = some (.ldstReg ld wd t n m sh) := by
  cases ld <;> cases wd <;> valid_tac hv <;> parse_tac

set_option maxHeartbeats 2000000 in
theorem parse_b (imm : BitVec 24) : parse (encN (.b imm)) = some (.b imm) ∧
    parse (encN (.bl imm)) = some (.bl imm) := by
  obtain ⟨a, b, c, e, f, ha, hb, hc, he', hf, rfl, he⟩ := encBr_spec imm
  constructor <;> parse_tac he

set_option maxHeartbeats 2000000 in
theorem parse_bcond (cd : Cond) (imm : BitVec 20) :
    parse (encN (.bcond cd imm)) = some (.bcond cd imm) := by
  obtain ⟨a, b, c, e, f, ha, hb, hc, he', hf, rfl, he⟩ := encBc_spec imm
  cases cd <;> parse_tac he

/-- The parser recovers every valid 32-bit instruction from its encoding. -/
theorem parse_encode {i : Instr} (hv : i.valid = true) (hw : i.wide = true) :
    parse (encN i) = some i := by
  cases i <;> simp only [Instr.wide, Bool.false_eq_true] at hw
  case dpImm => exact parse_dpImm _ _ _ _ _ hv
  case dpReg => exact parse_dpReg _ _ _ _ _ hv
  case addw => exact parse_addw _ _ _ _ hv
  case movImm => exact parse_movImm _ _ _ hv
  case movw => exact parse_movw _ _ _ hv
  case shImm => exact parse_shImm _ _ _ _ _ hv
  case shReg => exact parse_shReg _ _ _ _ _ hv
  case cmpImm => exact parse_cmpImm _ _ _ hv
  case cmpReg => exact parse_cmpReg _ _ _ hv
  case mul => exact parse_mul _ _ _ _ hv
  case div => exact parse_div _ _ _ _ hv
  case ldst => exact parse_ldst _ _ _ _ _ hv
  case ldstReg => exact parse_ldstReg _ _ _ _ _ _ hv
  case b => exact (parse_b _).1
  case bl => exact (parse_b _).2
  case bcond => exact parse_bcond _ _

theorem encMod_lt (imm : BitVec 12) : encMod imm < 2 ^ 27 := by
  obtain ⟨a, b, c, ha, hb, hc, -, he⟩ := encMod_spec imm; omega
theorem encW_lt (imm : BitVec 16) : encW imm < 2 ^ 27 := by
  obtain ⟨a, b, c, e, ha, hb, hc, he', -, h⟩ := encW_spec imm; omega
theorem encBr_lt (imm : BitVec 24) : encBr imm < 2 ^ 27 := by
  obtain ⟨a, b, c, e, f, ha, hb, hc, he', hf, -, h⟩ := encBr_spec imm; omega
theorem encBc_lt (imm : BitVec 20) : encBc imm < 2 ^ 27 := by
  obtain ⟨a, b, c, e, f, ha, hb, hc, he', hf, -, h⟩ := encBc_spec imm; omega
theorem DpOp.bits_le (o : DpOp) : o.bits ≤ 14 := by cases o <;> decide
theorem ShOp.bits_le (o : ShOp) : o.bits ≤ 2 := by cases o <;> decide
theorem Width.bits_le (o : Width) : o.bits ≤ 2 := by cases o <;> decide

/-- A 32-bit encoding lies between `0xE8000000` and `2^32`, so its first halfword begins a
32-bit instruction. -/
theorem encN_wide {i : Instr} (hw : i.wide = true) : 0xE8000000 ≤ encN i ∧ encN i < 2 ^ 32 := by
  cases i <;> simp only [Instr.wide, Bool.false_eq_true] at hw <;> simp only [encN]
  case dpImm op s _ _ imm => have := encMod_lt imm; have := op.bits_le; have := s.toNat_le; omega
  case dpReg op s _ _ _ => have := op.bits_le; have := s.toNat_le; omega
  case addw s _ _ imm => have := encMod_lt imm; have := s.toNat_le; omega
  case movImm s _ imm => have := encMod_lt imm; have := s.toNat_le; omega
  case movw s _ imm => have := encW_lt imm; have := s.toNat_le; omega
  case shImm op s _ _ _ => have := op.bits_le; have := s.toNat_le; omega
  case shReg op s _ _ _ => have := op.bits_le; have := s.toNat_le; omega
  case cmpImm s _ imm => have := encMod_lt imm; have := (!s).toNat_le; omega
  case cmpReg s _ _ => have := (!s).toNat_le; omega
  case mul => omega
  case div s _ _ _ => have := (!s).toNat_le; omega
  case ldst ld wd _ _ _ => have := wd.bits_le; have := ld.toNat_le; omega
  case ldstReg ld wd _ _ _ _ => have := wd.bits_le; have := ld.toNat_le; omega
  case b imm => have := encBr_lt imm; omega
  case bl imm => have := encBr_lt imm; omega
  case bcond c imm => have := encBc_lt imm; have := c.bits_lt; omega

/-- The two little-endian bytes of a halfword read back as it. -/
theorem natBytes_two (x : Nat) :
    natBytes 2 x = [UInt8.ofNat (x % 256), UInt8.ofNat (x / 256 % 256)] ∧
      half (UInt8.ofNat (x % 256)) (UInt8.ofNat (x / 256 % 256)) = x % 65536 :=
  ⟨rfl, by simp only [half, UInt8.toNat_ofNat']; omega⟩

theorem decodeNarrow_bx {m : Reg} (hm : m.toNat ≠ 15) : decodeNarrow (encN (.bx m)) = some (.bx m) := by
  generalize hw : encN _ = w
  simp only [encN] at hw
  simp only [decodeNarrow]
  simp (disch := omega) only [ite_eq_left, ite_eq_right]
  simp only [Option.some.injEq, Instr.bx.injEq]
  exact ofNat_eq (by simp only [Nat.reducePow]; omega)

/-- Decoding inverts encoding, for every encodable instruction and any trailing bytes. -/
theorem decode_encode {i : Instr} (hv : i.valid = true) (rest : List UInt8) :
    decode (bytes i ++ rest) = some (i, i.len) := by
  unfold bytes Instr.len
  cases hw : i.wide
  · cases i <;> simp only [Instr.wide, Bool.true_eq_false] at hw
    · rename_i m
      simp only [Instr.valid, bne_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.reduceToNat] at hv
      obtain ⟨h1, h2⟩ := natBytes_two (encN (.bx m))
      have he : encN (.bx m) = 0x4700 + m.toNat * 8 := rfl
      have hlt : encN (.bx m) < 65536 := by omega
      have hn : isWide (encN (.bx m)) = false := by
        simp only [isWide, decide_eq_false_iff_not]; omega
      simp only [Bool.false_eq_true, ite_false, h1, List.cons_append, List.nil_append, decode, h2,
        Nat.mod_eq_of_lt hlt, hn, decodeNarrow_bx hv, Option.map_some]
    · rfl
  · obtain ⟨hlo, hhi⟩ := encN_wide hw
    have hq : encN i / 65536 % 65536 = encN i / 65536 := Nat.mod_eq_of_lt (by omega)
    have hsplit : encN i / 65536 * 65536 + encN i % 65536 = encN i := by omega
    have hwide : isWide (encN i / 65536) = true := by
      simp only [isWide, Nat.div_div_eq_div_mul, decide_eq_true_eq]; omega
    obtain ⟨h1, h2⟩ := natBytes_two (encN i / 65536)
    obtain ⟨h3, h4⟩ := natBytes_two (encN i % 65536)
    simp only [ite_true, h1, h3, List.cons_append, List.nil_append, decode, h2, h4, hq,
      Nat.mod_mod, hwide, hsplit]
    simp [decodeWide, parse_encode hv hw, hv, hw]

/-- A decoded instruction uses 2 or 4 of the available bytes. -/
theorem decode_length {bs : List UInt8} {i : Instr} {n : Nat} (h : decode bs = some (i, n)) :
    0 < n ∧ n ≤ bs.length := by
  unfold decode at h
  split at h
  · split at h
    · split at h
      · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
        obtain ⟨_, -, -, rfl⟩ := h; simp
      · cases h
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨_, -, -, rfl⟩ := h; simp
  · cases h

end Millipede.Thumb
