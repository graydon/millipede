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
open Millipede.Flat (BinOp Width)
open Millipede.Backend (MoveKit SelKit InReg wordOf)

public abbrev Spot :=
  RV.Spot

public abbrev Src :=
  RV.Src

public abbrev scratch0 :=
  RV.scratch0

public abbrev scratch1 :=
  RV.scratch1

public abbrev addrScratch :=
  RV.addrScratch

@[expose]
public def signedOf : Nat → Int :=
  RV.signedOf 64

public abbrev low12 :=
  RV.low12

@[expose]
public def digits11 : Nat → List Nat :=
  RV.digits11 6

@[expose]
public def movImm : Reg → Nat → List Instr :=
  RV.movImmWith 64 6

public abbrev Addressed :=
  RV.Addressed Width

@[expose]
public def addressFor : Reg → Nat → Addressed :=
  RV.addressForWith 64 6

@[expose]
public def loadSlot : Reg → Nat → List Instr :=
  RV.loadSlotWith 64 6 .w8

@[expose]
public def storeSlot : Reg → Nat → List Instr :=
  RV.storeSlotWith 64 6 .w8

@[expose]
public def moveSp : Bool → Nat → List Instr :=
  RV.moveSpWith 64 6

@[expose]
public def moveTo : Spot → Src → List Instr :=
  RV.moveToWith 64 6 .w8

@[expose]
public def toReg : Reg → Src → InReg Reg Instr :=
  RV.toRegWith 64 6 .w8

@[expose]
public def moves : MoveKit Reg Instr :=
  RV.movesWith 64 6 .w8

public abbrev resultReg :=
  RV.resultReg

@[expose]
public def finish : Spot → List Instr :=
  RV.finishWith 64 6 .w8

public abbrev SelCtx :=
  RV.SelCtx

public abbrev regOpOf :=
  RV.regOpOf

public abbrev divRemOpOf :=
  RV.divRemOpOf

@[expose]
public def addImmOf : BinOp → Src → Option Int :=
  RV.addImmOfWith 64

/-- The 64-bit `rol32` sequence: mask `lhs` and the rotated result to 32 bits. -/
@[expose]
public def rol32Code (target lhs rhs : Reg) : List Instr :=
  [.imm .addi .t4 .zero 1, .slli .t4 .t4 32, .imm .addi .t4 .t4 (-1), .reg .and .t4 lhs .t4,
    .imm .addi .t5 .zero 31, .reg .and .t5 rhs .t5, .imm .addi .t6 .zero 32, .reg .sub .t6 .t6 .t5,
    .reg .sll .t5 .t4 .t5, .reg .srl .t6 .t4 .t6, .reg .or .t5 .t5 .t6, .imm .addi .t4 .zero 1,
    .slli .t4 .t4 32, .imm .addi .t4 .t4 (-1), .reg .and target .t5 .t4]

@[expose]
public def binOpCode : BinOp → Reg → Reg → Reg → List Instr :=
  RV.binOpCodeWith rol32Code

@[expose]
public def selectBin : Spot → BinOp → Src → Src → List Instr :=
  RV.selectBinWith 64 6 .w8 rol32Code

public abbrev branchOf :=
  @RV.branchOf Width

@[expose]
public def selectFrameAddr : Spot → Nat → List Instr :=
  RV.selectFrameAddrWith 64 6 .w8

@[expose]
public def selectLoad : Spot → Width → Src → Nat → List Instr :=
  RV.selectLoadWith 64 6 .w8

@[expose]
public def selectStore : Width → Src → Nat → Src → List Instr :=
  RV.selectStoreWith 64 6 .w8

@[expose]
public def syscallSetup : SelCtx → List Src → Except String (List Instr) :=
  RV.syscallSetupWith 64 6 .w8

@[expose]
public def pushRecord : List Instr :=
  RV.pushRecordWith .w8 8

@[expose]
public def enter : Frame → List Instr :=
  RV.enterWith 64 6 .w8 8

@[expose]
public def leave : Frame → List Instr :=
  RV.leaveWith 64 6 .w8 8

@[expose]
public def kit : SelKit Reg Instr :=
  RV.kitWith 64 6 .w8 8 (fun _ w => .ok w) rol32Code

@[expose]
public def select (fn : Lin.Fn (Loc Reg)) : Except String (List Instr) :=
  kit.select fn

end Millipede.RV64
