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
open Millipede.Flat (BinOp Width)
open Millipede.Backend (MoveKit SelKit InReg wordOf)

public abbrev Spot :=
  RV.Spot

public abbrev Src :=
  RV.Src

/-- A 32-bit word as a natural number below `2^32`. -/
@[expose]
public def wordOf32 (value : Nat) : Nat :=
  wordOf value 32

public abbrev scratch0 :=
  RV.scratch0

public abbrev scratch1 :=
  RV.scratch1

public abbrev addrScratch :=
  RV.addrScratch

@[expose]
public def signedOf : Nat → Int :=
  RV.signedOf 32

public abbrev low12 :=
  RV.low12

@[expose]
public def digits11 : Nat → List Nat :=
  RV.digits11 3

@[expose]
public def movImm : Reg → Nat → List Instr :=
  RV.movImmWith 32 3

public abbrev Addressed :=
  RV.Addressed MemWidth

@[expose]
public def addressFor : Reg → Nat → Addressed :=
  RV.addressForWith 32 3

@[expose]
public def loadSlot : Reg → Nat → List Instr :=
  RV.loadSlotWith 32 3 .w4

@[expose]
public def storeSlot : Reg → Nat → List Instr :=
  RV.storeSlotWith 32 3 .w4

@[expose]
public def moveSp : Bool → Nat → List Instr :=
  RV.moveSpWith 32 3

@[expose]
public def moveTo : Spot → Src → List Instr :=
  RV.moveToWith 32 3 .w4

@[expose]
public def toReg : Reg → Src → InReg Reg Instr :=
  RV.toRegWith 32 3 .w4

@[expose]
public def moves : MoveKit Reg Instr :=
  RV.movesWith 32 3 .w4

public abbrev resultReg :=
  RV.resultReg

@[expose]
public def finish : Spot → List Instr :=
  RV.finishWith 32 3 .w4

public abbrev SelCtx :=
  RV.SelCtx

public abbrev regOpOf :=
  RV.regOpOf

public abbrev divRemOpOf :=
  RV.divRemOpOf

@[expose]
public def addImmOf : BinOp → Src → Option Int :=
  RV.addImmOfWith 32

/-- The 32-bit `rol32` sequence. -/
@[expose]
public def rol32Code (target lhs rhs : Reg) : List Instr :=
  [.imm .addi .t4 lhs 0, .imm .addi .t5 .zero 31, .reg .and .t5 rhs .t5, .imm .addi .t6 .zero 32,
    .reg .sub .t6 .t6 .t5, .reg .sll .t5 .t4 .t5, .reg .srl .t6 .t4 .t6, .reg .or target .t5 .t6]

@[expose]
public def binOpCode : BinOp → Reg → Reg → Reg → List Instr :=
  RV.binOpCodeWith rol32Code

@[expose]
public def selectBin : Spot → BinOp → Src → Src → List Instr :=
  RV.selectBinWith 32 3 .w4 rol32Code

public abbrev branchOf :=
  @RV.branchOf MemWidth

@[expose]
public def selectFrameAddr : Spot → Nat → List Instr :=
  RV.selectFrameAddrWith 32 3 .w4

@[expose]
public def selectLoad : Spot → MemWidth → Src → Nat → List Instr :=
  RV.selectLoadWith 32 3 .w4

@[expose]
public def selectStore : MemWidth → Src → Nat → Src → List Instr :=
  RV.selectStoreWith 32 3 .w4

@[expose]
public def syscallSetup : SelCtx → List Src → Except String (List Instr) :=
  RV.syscallSetupWith 32 3 .w4

@[expose]
public def pushRecord : List Instr :=
  RV.pushRecordWith .w4 4

@[expose]
public def enter : Frame → List Instr :=
  RV.enterWith 32 3 .w4 4

@[expose]
public def leave : Frame → List Instr :=
  RV.leaveWith 32 3 .w4 4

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
