module

public import Millipede.Target.RV64.Frame
public import Millipede.Target.RV64.Sem
public import Millipede.Target.RV.Select

/-!
# Instruction selection for RISC-V 64

Instantiates `Millipede.RV.Select` at `xlen = 64` with 6 base-`2^11` digits and 8-byte words.
-/

namespace Millipede.RV64

open Millipede.Lin (Loc)
open Millipede.Backend (SelKit)

@[expose]
public def movImm : Reg → Nat → List Instr :=
  RV.movImmWith 64 6

/-- The 64-bit `rol32` sequence: mask `lhs` and the rotated result to 32 bits. -/
@[expose]
public def rol32Code (target lhs rhs : Reg) : List Instr :=
  [.imm .addi .t4 .zero 1, .slli .t4 .t4 32, .imm .addi .t4 .t4 (-1), .reg .and .t4 lhs .t4,
    .imm .addi .t5 .zero 31, .reg .and .t5 rhs .t5, .imm .addi .t6 .zero 32, .reg .sub .t6 .t6 .t5,
    .reg .sll .t5 .t4 .t5, .reg .srl .t6 .t4 .t6, .reg .or .t5 .t5 .t6, .imm .addi .t4 .zero 1,
    .slli .t4 .t4 32, .imm .addi .t4 .t4 (-1), .reg .and target .t5 .t4]

@[expose]
public def kit : SelKit Reg Instr :=
  RV.kitWith 64 6 .w8 8 (fun _ w => .ok w) rol32Code

@[expose]
public def select (fn : Lin.Fn (Loc Reg)) : Except String (List Instr) :=
  kit.select fn

end Millipede.RV64
