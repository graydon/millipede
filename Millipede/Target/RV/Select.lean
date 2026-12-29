module

public import Millipede.Target.RV.Frame
public import Millipede.Target.RV.Sem
public import Millipede.Backend.SelectKit

/-!
# Shared instruction selection for RISC-V

Constants, frame-slot loads/stores, moves, binary-operation templates (including `divRemOpOf`),
and `SelKit` parameterized by XLEN (`xlen`, `nDigits`, `wordWidth`, `wordBytes`, `toWidth`).
-/

namespace Millipede.RV

open Millipede.Lin (Loc)
open Millipede.Flat (BinOp Width)
open Millipede.Backend (MoveKit SelKit InReg wordOf regMoves)

/-- Where a word lives while the selected code runs. -/
public abbrev Spot :=
  Backend.Spot Reg

/-- A `Src` is either a spot or an immediate taken modulo `2^xlen`. -/
public abbrev Src :=
  Backend.Src Spot

/-- `scratch0` is the first scratch register for operands or results not in a register, and breaks
move cycles. -/
@[expose]
public def scratch0 : Reg :=
  .t5

/-- `scratch1` is the second scratch register for a second operand or a move between two frame
words. -/
@[expose]
public def scratch1 : Reg :=
  .t6

/-- The scratch register that holds the address of a word beyond the reach of a 12-bit offset. -/
@[expose]
public def addrScratch : Reg :=
  .t4

/-! ## Constants and addresses -/

/-- An `xlen`-bit word read as a signed number. -/
@[expose]
public def signedOf (xlen : Nat) (word : Nat) : Int :=
  if word < 2 ^ (xlen - 1) then word else (word : Int) - 2 ^ xlen

/-- The low 12 bits of a number as the signed `addi` immediate, leaving a multiple of 4096. -/
@[expose]
public def low12 (value : Int) : Int :=
  (value + 2048) % 4096 - 2048

/-- The digits of a word in base `2^11`, the most significant first, without leading zeros. -/
@[expose]
public def digits11 (nDigits : Nat) (word : Nat) : List Nat :=
  ((List.range nDigits).reverse.map fun i => word / 2 ^ (11 * i) % 2 ^ 11).dropWhile (· == 0)

/-- `movImmWith` materializes a constant in a register using `addi` from `zero` when it fits a
signed 12-bit immediate, `lui` and `addi` when it fits a signed 32-bit number, and otherwise its
digits in base `2^11` shifted in with `slli` and added with `addi`. -/
@[expose]
public def movImmWith {W : Type} (xlen nDigits : Nat) (dst : Reg) (value : Nat) : List (Instr W) :=
  let word : Nat := wordOf value xlen
  let signed : Int := signedOf xlen word
  if -2048 ≤ signed ∧ signed < 2048 then [.imm .addi dst .zero signed]
  else
    if -2 ^ 31 ≤ signed ∧ signed < 2 ^ 31 - 2048 then
      let low : Int := low12 signed
      .lui dst ((signed - low) / 4096) :: (if low = 0 then [] else [.imm .addi dst dst low])
    else
      match digits11 nDigits word with
      | [] => [.imm .addi dst .zero 0]
      | first :: rest =>
        .imm .addi dst .zero (first : Int) ::
          rest.flatMap fun (digit : Nat) =>
            .slli dst dst 11 :: (if digit = 0 then [] else [.imm .addi dst dst (digit : Int)])

/-- `base + offset` as a base register and a 12-bit offset, with code for the base. This is data. -/
public structure Addressed (W : Type) where
  /-- the code that computes the base -/
  code : List (Instr W)
  /-- the base register -/
  base : Reg
  /-- the offset from the base -/
  offset : Int

/-- `addressForWith` addresses `base + offset`, computing the base into `t4` when the offset does
not fit 12 signed bits. -/
@[expose]
public def addressForWith {W : Type} (xlen nDigits : Nat) (base : Reg) (offset : Nat) :
    Addressed W :=
  if offset < 2048 then { code := [], base, offset }
  else
    {
      code :=
        movImmWith xlen nDigits addrScratch offset ++ [.reg .add addrScratch base addrScratch],
      base := addrScratch, offset := 0 }

/-- `loadSlotWith` loads the frame word at `offset` from `sp` into `dst`. -/
@[expose]
public def loadSlotWith {W : Type} (xlen nDigits : Nat) (wordWidth : W) (dst : Reg) (offset : Nat) :
    List (Instr W) :=
  let at_ := addressForWith xlen nDigits .sp offset
  at_.code ++ [.load wordWidth dst at_.base at_.offset]

/-- `storeSlotWith` stores `src` to the frame word at `offset` from `sp`. -/
@[expose]
public def storeSlotWith {W : Type} (xlen nDigits : Nat) (wordWidth : W) (src : Reg)
    (offset : Nat) : List (Instr W) :=
  let at_ := addressForWith xlen nDigits .sp offset
  at_.code ++ [.store wordWidth src at_.base at_.offset]

/-- `moveSpWith` adjusts `sp` by `bytes`, down when `down` holds, going through `t4` when `addi`
cannot encode the offset. -/
@[expose]
public def moveSpWith {W : Type} (xlen nDigits : Nat) (down : Bool) (bytes : Nat) :
    List (Instr W) :=
  if bytes = 0 then []
  else
    if bytes < 2048 then [.imm .addi .sp .sp (if down then -(bytes : Int) else bytes)]
    else
      movImmWith xlen nDigits addrScratch bytes ++
        [.reg (if down then .sub else .add) .sp .sp addrScratch]

/-! ## Moves -/

/-- `moveToWith` moves a word from `src` to `dst`, going through `t6` for memory-to-memory or
nonzero immediate-to-memory moves and emitting nothing for a self-move. -/
@[expose]
public def moveToWith {W : Type} (xlen nDigits : Nat) (wordWidth : W) (dst : Spot) (src : Src) :
    List (Instr W) :=
  match dst, src with
  | .reg d, .loc (.reg s) => if d = s then [] else [.imm .addi d s 0]
  | .reg d, .loc (.slot offset) => loadSlotWith xlen nDigits wordWidth d offset
  | .reg d, .imm value => movImmWith xlen nDigits d value
  | .slot offset, .loc (.reg s) => storeSlotWith xlen nDigits wordWidth s offset
  | .slot offset, .loc (.slot from_) =>
    if offset = from_ then []
    else
      loadSlotWith xlen nDigits wordWidth scratch1 from_ ++
        storeSlotWith xlen nDigits wordWidth scratch1 offset
  | .slot offset, .imm value =>
    if wordOf value xlen = 0 then storeSlotWith xlen nDigits wordWidth .zero offset
    else
      movImmWith xlen nDigits scratch1 value ++ storeSlotWith xlen nDigits wordWidth scratch1 offset

/-- `toRegWith` brings a source into a register, leaving register sources in place, using `zero` for
the constant 0, and loading any other source into `scratch`. -/
@[expose]
public def toRegWith {W : Type} (xlen nDigits : Nat) (wordWidth : W) (scratch : Reg) :
    Src → InReg Reg (Instr W)
  | .loc (.reg r) => { code := [], reg := r }
  | src@(.imm value) =>
    if wordOf value xlen = 0 then { code := [], reg := .zero }
    else { code := moveToWith xlen nDigits wordWidth (.reg scratch) src, reg := scratch }
  | src => { code := moveToWith xlen nDigits wordWidth (.reg scratch) src, reg := scratch }

/-- `movesWith` configures RISC-V word moves through `t6` into frame words. -/
@[expose]
public def movesWith {W : Type} (xlen nDigits : Nat) (wordWidth : W) : MoveKit Reg (Instr W) :=
  { conv := regConv, moveScratch := scratch1, moveTo := moveToWith xlen nDigits wordWidth }

/-- `resultReg` returns the destination's register when it is a register, or `t5` for a memory
destination. -/
@[expose]
public def resultReg : Spot → Reg
  | .reg r => r
  | .slot _ => scratch0

/-- `finishWith` stores the result held in `resultReg dst` back to `dst` at the end of a pattern. -/
@[expose]
public def finishWith {W : Type} (xlen nDigits : Nat) (wordWidth : W) (dst : Spot) :
    List (Instr W) :=
  moveToWith xlen nDigits wordWidth dst (.loc (.reg (resultReg dst)))

/-- What every pattern of one function needs to know. -/
public abbrev SelCtx :=
  Backend.SelCtx Reg

/-! ## Patterns -/

/-- The register operation of a Lin binary operation that is one machine instruction. -/
@[expose]
public def regOpOf : BinOp → Option RegOp
  | .add => some .add
  | .sub => some .sub
  | .mul => some .mul
  | .mulhu => some .mulhu
  | .band => some .and
  | .bor => some .or
  | .bxor => some .xor
  | .shl => some .sll
  | .shr => some .srl
  | .ult => some .sltu
  | .sar => some .sra
  | .slt => some .slt
  | _ => none

/-- The register operation of a Lin division or remainder, which needs a nonzero-divisor mask. -/
@[expose]
public def divRemOpOf : BinOp → Option RegOp
  | .udiv => some .divu
  | .urem => some .remu
  | .sdiv => some .div
  | .srem => some .rem
  | _ => none

/-- `addImmOfWith` returns the signed 12-bit `addi` immediate for adding or subtracting a small
constant `rhs`, or `none` when `addi` does not apply. -/
@[expose]
public def addImmOfWith (xlen : Nat) (op : BinOp) (rhs : Src) : Option Int :=
  match op, rhs with
  | .add, .imm value => if wordOf value xlen < 2048 then some (wordOf value xlen) else none
  | .sub, .imm value => if wordOf value xlen ≤ 2048 then some (-(wordOf value xlen : Int)) else none
  | _, _ => none

/-- The machine instructions of `target := lhs op rhs` with both operands in registers, given the
target's `rol32` sequence. -/
@[expose]
public def binOpCodeWith {W : Type} (rol32Code : Reg → Reg → Reg → List (Instr W)) (op : BinOp)
    (target lhs rhs : Reg) : List (Instr W) :=
  match regOpOf op with
  | some regOp => [.reg regOp target lhs rhs]
  | none =>
    match divRemOpOf op with
    | some drOp =>
      [.reg drOp scratch0 lhs rhs, .reg .sltu scratch1 .zero rhs,
        .reg .mul target scratch0 scratch1]
    | none =>
      match op with
      | .eq => [.reg .xor scratch0 lhs rhs, .imm .sltiu target scratch0 1]
      | .ne => [.reg .xor scratch0 lhs rhs, .reg .sltu target .zero scratch0]
      | .ule => [.reg .sltu target rhs lhs, .imm .xori target target 1]
      | .sle => [.reg .slt target rhs lhs, .imm .xori target target 1]
      | .rol32 => rol32Code target lhs rhs
      | _ => [.reg .sltu target lhs rhs]

/-- `selectBinWith` selects a binary operation by bringing its operands into registers, emitting the
operation, and moving the result to the destination, using `addi` for a small constant add or
subtract. -/
@[expose]
public def selectBinWith {W : Type} (xlen nDigits : Nat) (wordWidth : W)
    (rol32Code : Reg → Reg → Reg → List (Instr W)) (dst : Spot) (op : BinOp) (lhs rhs : Src) :
    List (Instr W) :=
  let lhsIn := toRegWith xlen nDigits wordWidth scratch0 lhs
  let target := resultReg dst
  match addImmOfWith xlen op rhs with
  | some imm =>
    lhsIn.code ++ [.imm .addi target lhsIn.reg imm] ++ finishWith xlen nDigits wordWidth dst
  | none =>
    let rhsIn := toRegWith xlen nDigits wordWidth scratch1 rhs
    lhsIn.code ++ rhsIn.code ++ binOpCodeWith rol32Code op target lhsIn.reg rhsIn.reg ++
      finishWith xlen nDigits wordWidth dst

/-- The branch of a Lin comparison of two registers to a label. -/
@[expose]
public def branchOf {W : Type} (cmp : Lin.Cmp) (lhs rhs : Reg) (l : Nat) : Instr W :=
  match cmp with
  | .eq => .branch .eq lhs rhs l
  | .ne => .branch .ne lhs rhs l
  | .ult => .branch .ltu lhs rhs l
  | .uge => .branch .geu lhs rhs l
  | .ugt => .branch .ltu rhs lhs l
  | .ule => .branch .geu rhs lhs l

/-- The pattern of `dst := sp + total`, the address of a word of the frame. -/
@[expose]
public def selectFrameAddrWith {W : Type} (xlen nDigits : Nat) (wordWidth : W) (dst : Spot)
    (total : Nat) : List (Instr W) :=
  let target := resultReg dst
  (if total < 2048 then [.imm .addi target .sp total]
    else movImmWith xlen nDigits scratch1 total ++ [.reg .add target .sp scratch1]) ++
    finishWith xlen nDigits wordWidth dst

/-- The pattern of a load of `width` bytes from `addr + offset`. -/
@[expose]
public def selectLoadWith {W : Type} (xlen nDigits : Nat) (wordWidth : W) (dst : Spot) (width : W)
    (addr : Src) (offset : Nat) : List (Instr W) :=
  let addrIn := toRegWith xlen nDigits wordWidth scratch0 addr
  let at_ := addressForWith xlen nDigits addrIn.reg offset
  addrIn.code ++ at_.code ++ [.load width (resultReg dst) at_.base at_.offset] ++
    finishWith xlen nDigits wordWidth dst

/-- The pattern of a store of the low `width` bytes of `src` to `addr + offset`. -/
@[expose]
public def selectStoreWith {W : Type} (xlen nDigits : Nat) (wordWidth : W) (width : W) (addr : Src)
    (offset : Nat) (src : Src) : List (Instr W) :=
  let srcIn := toRegWith xlen nDigits wordWidth scratch1 src
  let addrIn := toRegWith xlen nDigits wordWidth scratch0 addr
  let at_ := addressForWith xlen nDigits addrIn.reg offset
  srcIn.code ++ addrIn.code ++ at_.code ++ [.store width srcIn.reg at_.base at_.offset]

/-- The code that puts a system call's arguments in `a0` to `a5` and its RISC-V number in `a7`. -/
@[expose]
public def syscallSetupWith {W : Type} (xlen nDigits : Nat) (wordWidth : W) (ctx : SelCtx)
    (args : List Src) : Except String (List (Instr W)) := do
  let native ←
    match args.head? with
    | some (.imm number) =>
      match Backend.genericNumber number, linuxSyscallArity number with
      | some native, some arity =>
        if arity = args.length - 1 then
          pure native
        else
          ctx.refuse s!"system call {number} with {args.length - 1} arguments"
      | _, _ =>
        ctx.refuse s!"system call {number}, which the machine model does not support"
    | _ =>
      ctx.refuse "a system call whose number is not a constant"
  let argCode ←
    (movesWith xlen nDigits wordWidth).parallelMove scratch0 (regMoves syscallArgRegs (args.drop 1))
  return argCode ++ movImmWith xlen nDigits .a7 native

/-- `pushRecordWith` pushes the frame record of `s0` and `ra` and points `s0` at the caller's `sp`.
-/
@[expose]
public def pushRecordWith {W : Type} (wordWidth : W) (wordBytes : Nat) : List (Instr W) :=
  [.imm .addi .sp .sp (-16), .store wordWidth .s0 .sp 0, .store wordWidth .ra .sp wordBytes,
    .imm .addi .s0 .sp 16]

/-- `enterWith` emits the prologue head, pushing the frame record, pointing `s0` at the caller's
`sp`, reserving the rest of the frame, and saving written callee-saved registers at its top. -/
@[expose]
public def enterWith {W : Type} (xlen nDigits : Nat) (wordWidth : W) (wordBytes : Nat)
    (frame : Frame) : List (Instr W) :=
  pushRecordWith wordWidth wordBytes ++
    moveSpWith xlen nDigits true (frame.bodyBytes + wordBytes * frame.savedRegs.length) ++
    frame.savedRegs.zipIdx.flatMap
      (fun (r, i) => storeSlotWith xlen nDigits wordWidth r (frame.bodyBytes + wordBytes * i))

/-- `leaveWith` emits the epilogue before `ret`, restoring saved registers, releasing the frame, and
popping its record. -/
@[expose]
public def leaveWith {W : Type} (xlen nDigits : Nat) (wordWidth : W) (wordBytes : Nat)
    (frame : Frame) : List (Instr W) :=
  frame.savedRegs.zipIdx.flatMap
      (fun (r, i) => loadSlotWith xlen nDigits wordWidth r (frame.bodyBytes + wordBytes * i)) ++
    moveSpWith xlen nDigits false (frame.bodyBytes + wordBytes * frame.savedRegs.length) ++
    [.load wordWidth .s0 .sp 0, .load wordWidth .ra .sp wordBytes, .imm .addi .sp .sp 16]

/-- The pieces RISC-V gives selection. -/
@[expose]
public def kitWith {W : Type} (xlen nDigits : Nat) (wordWidth : W) (wordBytes : Nat)
    (toWidth : SelCtx → Width → Except String W) (rol32Code : Reg → Reg → Reg → List (Instr W)) :
    SelKit Reg (Instr W)
    where
  toMoveKit := movesWith xlen nDigits wordWidth
  wordBits := xlen
  regNum := Reg.num
  regCount := 32
  frameConv := frameConvWith wordBytes
  frameCheck _ _ := none
  temp := scratch0
  resultScratch := scratch0
  saveOrder := saveOrder
  bin _ _ := selectBinWith xlen nDigits wordWidth rol32Code
  frameAddr _ dst total := .ok (selectFrameAddrWith xlen nDigits wordWidth dst total)
  load ctx dst width addr offset := do
    let w ← toWidth ctx width
    return selectLoadWith xlen nDigits wordWidth dst w addr offset
  store ctx width addr offset src := do
    let w ← toWidth ctx width
    return selectStoreWith xlen nDigits wordWidth w addr offset src
  jnz src l :=
    let condIn := toRegWith xlen nDigits wordWidth scratch0 src
    condIn.code ++ [.branch .ne condIn.reg .zero l]
  jcmp cmp lhs rhs l :=
    let lhsIn := toRegWith xlen nDigits wordWidth scratch0 lhs
    let rhsIn := toRegWith xlen nDigits wordWidth scratch1 rhs
    lhsIn.code ++ rhsIn.code ++ [branchOf cmp lhsIn.reg rhsIn.reg l]
  label := .label
  jmp := .j
  call := .call
  syscallSetup := syscallSetupWith xlen nDigits wordWidth
  trap := .ecall
  trapPost := [.imm .addi scratch0 .a0 0]
  enter := enterWith xlen nDigits wordWidth wordBytes
  leave := leaveWith xlen nDigits wordWidth wordBytes
  ret := .ret

end Millipede.RV
