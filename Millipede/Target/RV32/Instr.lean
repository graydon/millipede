module

public import Millipede.Target.RV64.Instr

@[expose] public section

/-!
# The modelled RV32 instruction subset

The RV32 subset holds the RV32I base integer instructions that compute, load, store, branch and
call, the M extension's multiplication and division, and `ecall`. These instructions have the
same encodings as their RV64 counterparts, so the model shares the RV64 operations, conditions,
access widths and register fields, and `toRV64` maps each RV32 instruction to the RV64
instruction with the same word. RV64 adds `addiw`, the doubleword accesses `ld` and `sd`, the
zero-extending word load `lwu` and shift amounts from 32 to 63, none of which RV32 has.

The constructors are those of RV64 without `addiw`, and a shift by an immediate carries a 5-bit
amount. An instruction is valid when it names no doubleword access and no `lwu`, and when every
register it names exists in the base configuration. The base RV32I has the 32 registers `x0` to
`x31`, while RV32E has only `x0` to `x15`, so an RV32E instruction that names `x16` to `x31` is
not valid and does not decode.
-/

namespace Millipede.RV32

open Millipede.RV64 (Reg AluOp MulOp ImmOp ShOp BrCond Width)

/-- The base configuration, RV32I with 32 registers or RV32E with 16. -/
inductive Base
  | i | e
deriving DecidableEq, Repr, Inhabited

/-- The number of registers of a base configuration. -/
def Base.nregs : Base → Nat
  | .i => 32 | .e => 16

/-- The modelled RV32 instructions. -/
inductive Instr
  | lui (d : Reg) (imm : BitVec 20)
  | auipc (d : Reg) (imm : BitVec 20)
  | opImm (op : ImmOp) (d s : Reg) (imm : BitVec 12)
  | shImm (op : ShOp) (d s : Reg) (sh : BitVec 5)
  | op (op : AluOp) (d s t : Reg)
  | mop (op : MulOp) (d s t : Reg)
  | load (wd : Width) (unsigned : Bool) (d s : Reg) (imm : BitVec 12)
  | store (wd : Width) (t s : Reg) (imm : BitVec 12)
  | jal (d : Reg) (imm : BitVec 20)
  | jalr (d s : Reg) (imm : BitVec 12)
  | branch (c : BrCond) (s t : Reg) (imm : BitVec 12)
  | ecall
deriving DecidableEq, Repr, Inhabited

namespace Instr

/-- Whether the instruction's access width exists on RV32, which fails for a doubleword access
and for `lwu`. -/
def widthOk : Instr → Bool
  | .load .d .. | .load .w true .. | .store .d .. => false
  | _ => true

/-- The registers an instruction names. -/
def regs : Instr → List Reg
  | .lui d _ | .auipc d _ | .jal d _ => [d]
  | .opImm _ d s _ | .shImm _ d s _ | .load _ _ d s _ | .jalr d s _ => [d, s]
  | .op _ d s t | .mop _ d s t => [d, s, t]
  | .store _ t s _ | .branch _ s t _ => [s, t]
  | .ecall => []

/-- Whether an instruction is valid in base configuration `b`. -/
def valid (b : Base) (i : Instr) : Bool := i.widthOk && i.regs.all (·.toNat < b.nregs)

/-- The RV64 instruction with the same encoding. -/
def toRV64 : Instr → RV64.Instr
  | .lui d imm => .lui d imm
  | .auipc d imm => .auipc d imm
  | .opImm o d s imm => .opImm o d s imm
  | .shImm o d s sh => .shImm o d s (sh.setWidth 6)
  | .op o d s t => .op o d s t
  | .mop o d s t => .mop o d s t
  | .load wd u d s imm => .load wd u d s imm
  | .store wd t s imm => .store wd t s imm
  | .jal d imm => .jal d imm
  | .jalr d s imm => .jalr d s imm
  | .branch c s t imm => .branch c s t imm
  | .ecall => .ecall

/-- The RV32 instruction with the same encoding as an RV64 instruction, if there is one. -/
def ofRV64 : RV64.Instr → Option Instr
  | .lui d imm => some (.lui d imm)
  | .auipc d imm => some (.auipc d imm)
  | .opImm o d s imm => some (.opImm o d s imm)
  | .shImm o d s sh => if sh.toNat < 32 then some (.shImm o d s (sh.setWidth 5)) else none
  | .addiw .. => none
  | .op o d s t => some (.op o d s t)
  | .mop o d s t => some (.mop o d s t)
  | .load wd u d s imm => some (.load wd u d s imm)
  | .store wd t s imm => some (.store wd t s imm)
  | .jal d imm => some (.jal d imm)
  | .jalr d s imm => some (.jalr d s imm)
  | .branch c s t imm => some (.branch c s t imm)
  | .ecall => some .ecall

theorem ofRV64_toRV64 (i : Instr) : ofRV64 i.toRV64 = some i := by
  cases i <;> simp only [toRV64, ofRV64]
  case shImm sh =>
    have := sh.isLt
    simp only [BitVec.toNat_setWidth, Nat.reducePow, Option.ite_none_right_eq_some,
      Option.some.injEq, Instr.shImm.injEq, true_and]
    exact ⟨by omega, BitVec.eq_of_toNat_eq (by simp)⟩

theorem toRV64_of_ofRV64 {j : RV64.Instr} {i : Instr} (h : ofRV64 j = some i) : i.toRV64 = j := by
  cases j <;> simp only [ofRV64, Option.some.injEq, reduceCtorEq] at h <;> try (subst h; rfl)
  case shImm sh =>
    simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨hl, rfl⟩ := h
    simp only [toRV64, RV64.Instr.shImm.injEq, true_and]
    exact BitVec.eq_of_toNat_eq (by simp; omega)

/-- A valid RV32 instruction is an encodable RV64 instruction. -/
theorem valid_toRV64 {b : Base} {i : Instr} (h : i.valid b = true) : i.toRV64.valid = true := by
  cases i <;> simp_all [valid, widthOk, toRV64, RV64.Instr.valid]
  case load wd u _ _ _ => cases wd <;> cases u <;> simp_all

end Instr

end Millipede.RV32
