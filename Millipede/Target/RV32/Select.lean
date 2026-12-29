module

public import Millipede.Target.RV32.Frame
public import Millipede.Target.RV32.Sem
public import Millipede.Target.RV.Select

/-!
# Instruction selection for RISC-V 32

Instantiates `Millipede.RV.Select` at `xlen = 32` with 3 base-`2^11` digits and 4-byte words.
-/

namespace Millipede.RV32

open Millipede.Lin (Loc)
open Millipede.Backend (SelKit)

@[expose]
public def movImm : Reg → Nat → List Instr :=
  RV.movImmWith 32 3

/-- The 32-bit `rol32` sequence. -/
@[expose]
public def rol32Code (target lhs rhs : Reg) : List Instr :=
  [.imm .addi .t4 lhs 0, .imm .addi .t5 .zero 31, .reg .and .t5 rhs .t5, .imm .addi .t6 .zero 32,
    .reg .sub .t6 .t6 .t5, .reg .sll .t5 .t4 .t5, .reg .srl .t6 .t4 .t6, .reg .or target .t5 .t6]

@[expose]
public def kit : SelKit Reg Instr :=
  RV.kitWith 32 3 .w4 4
    (fun ctx w =>
      match MemWidth.ofFlat? w with
      | some mw => .ok mw
      | none => ctx.refuse "an 8-byte memory access on RV32")
    rol32Code

@[expose]
public def select (fn : Lin.Fn (Loc Reg)) : Except String (List Instr) :=
  kit.select fn

end Millipede.RV32
