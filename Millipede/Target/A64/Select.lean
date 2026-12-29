module

public import Millipede.Target.A64.Frame
public import Millipede.Target.A64.Sem
public import Millipede.Backend.SelectKit

/-!
# Instruction selection for AArch64

`select` translates one allocated Lin function into AArch64 instructions, a fixed pattern per Lin
instruction, and refuses with a message a function outside the patterns, such as one whose frame
words lie beyond a load's offset from `sp`. The prologue, calls, system calls and returns are the
shared patterns of `Backend.SelKit`. The others bring operands into registers, `x16` and `x17`
for those not in one, compute in the destination's register or `x16`, and store a result bound
for memory. A constant takes `movz` and up to three `movk`, and `sp` moves in steps of at most
4080 bytes, the largest multiple of 16 that `add` and `sub` take.
-/

namespace Millipede.A64

open Millipede.Lin (Loc)
open Millipede.Flat (BinOp Width)
open Millipede.Backend (Move MoveKit SelKit InReg wordOf regMoves)

/-- Where a word lives while the selected code runs. -/
public abbrev Spot :=
  Backend.Spot Reg

/-- A source of a word: a spot, or an immediate taken modulo `2^64`. -/
public abbrev Src :=
  Backend.Src Spot

/-- The first scratch register: an operand or result not in a register; it breaks move cycles. -/
@[expose]
public def scratch0 : Reg :=
  .x16

/-- The second scratch register: a second operand, or a move between two frame words. -/
@[expose]
public def scratch1 : Reg :=
  .x17

/-- The 16 bits of a word at shift `shift`. -/
@[expose]
public def chunk (value shift : Nat) : Nat :=
  value / 2 ^ (16 * shift) % 2 ^ 16

/-- Build a constant: `movz` with its low 16 bits, then `movk` for each nonzero 16 bits. -/
@[expose]
public def movImm (dst : Reg) (value : Nat) : List Instr :=
  let word := wordOf value
  .movz dst (chunk word 0) 0 ::
    ([1, 2, 3].filter (chunk word · != 0)).map fun shift => .movk dst (chunk word shift) shift

/-- Move `sp` by `bytes`, down when `down` holds, in steps of at most 4080 bytes. -/
@[expose]
public def moveSp (down : Bool) (bytes : Nat) : List Instr :=
  let step : Nat → Instr := fun amount =>
    if down then .subImm .sp .sp amount else .addImm .sp .sp amount
  (List.replicate (bytes / 4080) (step 4080)) ++
    (if bytes % 4080 = 0 then [] else [step (bytes % 4080)])

/-- Move a word from `src` to `dst`. A move from memory to memory or of an immediate to memory
goes through `x17`, and a move of a spot to itself is no code. -/
@[expose]
public def moveTo (dst : Spot) (src : Src) : List Instr :=
  match dst, src with
  | .reg d, .loc (.reg s) => if d = s then [] else [.addImm d s 0]
  | .reg d, .loc (.slot offset) => [.ldr .w8 d .sp offset]
  | .reg d, .imm value => movImm d value
  | .slot offset, .loc (.reg s) => [.str .w8 s .sp offset]
  | .slot offset, .loc (.slot from_) =>
    if offset = from_ then [] else [.ldr .w8 scratch1 .sp from_, .str .w8 scratch1 .sp offset]
  | .slot offset, .imm value => movImm scratch1 value ++ [.str .w8 scratch1 .sp offset]

/-- Bring a source into a register: a register stays, and any other is loaded into `scratch`. -/
@[expose]
public def toReg (scratch : Reg) : Src → InReg Reg Instr
  | .loc (.reg r) => { code := [], reg := r }
  | src => { code := moveTo (.reg scratch) src, reg := scratch }

/-- How AArch64 moves words: through `x17` into a frame word. -/
@[expose]
public def moves : MoveKit Reg Instr :=
  { conv := regConv, moveScratch := scratch1, moveTo }

/-- The register a pattern computes in: the destination's, or `x16` for one in memory. -/
@[expose]
public def resultReg : Spot → Reg
  | .reg r => r
  | .slot _ => scratch0

/-- Store the result held in `resultReg dst` to the destination, the last step of a pattern. -/
@[expose]
public def finish (dst : Spot) : List Instr :=
  moveTo dst (.loc (.reg (resultReg dst)))

/-- What every pattern of one function needs to know. -/
public abbrev SelCtx :=
  Backend.SelCtx Reg

/-! ## Patterns -/

/-- The register operation of a Lin binary operation that has one. -/
@[expose]
public def regOpOf : BinOp → Option RegOp
  | .add => some .add
  | .sub => some .sub
  | .mul => some .mul
  | .mulhu => some .umulh
  | .udiv => some .udiv
  | .sdiv => some .sdiv
  | .band => some .and
  | .bor => some .orr
  | .bxor => some .eor
  | .shl => some .lslv
  | .shr => some .lsrv
  | .sar => some .asrv
  | _ => none

/-- The condition of a Lin comparison operation that has one. -/
@[expose]
public def condOfBinOp : BinOp → Option Cond
  | .eq => some .eq
  | .ne => some .ne
  | .ult => some .lo
  | .ule => some .ls
  | .slt => some .lt
  | .sle => some .le
  | _ => none

/-- The condition of a Lin comparison. -/
@[expose]
public def condOfCmp : Lin.Cmp → Cond
  | .eq => .eq
  | .ne => .ne
  | .ult => .lo
  | .ule => .ls
  | .ugt => .hi
  | .uge => .hs

/-- Compare a register with a source, in the immediate form for a small constant. -/
@[expose]
public def compare (lhs : Reg) (rhs : Src) : List Instr :=
  match rhs with
  | .imm value =>
    if wordOf value < 4096 then [.cmpImm lhs (wordOf value)]
    else movImm scratch1 value ++ [.cmp lhs scratch1]
  | _ =>
    let rhsIn := toReg scratch1 rhs;
    rhsIn.code ++ [.cmp lhs rhsIn.reg]

/-- `dst := lhs op rhs`, with the immediate form for adding or subtracting a small constant. -/
@[expose]
public def selectRegOp (op : RegOp) (dst : Spot) (lhs rhs : Src) : List Instr :=
  let lhsIn := toReg scratch0 lhs
  let target := resultReg dst
  let small : Option Nat :=
    match rhs with
    | .imm value => if wordOf value < 4096 then some (wordOf value) else none
    | _ => none
  match op, small with
  | .add, some imm => lhsIn.code ++ [.addImm target lhsIn.reg imm] ++ finish dst
  | .sub, some imm => lhsIn.code ++ [.subImm target lhsIn.reg imm] ++ finish dst
  | _, _ =>
    let rhsIn := toReg scratch1 rhs
    lhsIn.code ++ rhsIn.code ++ [.reg op target lhsIn.reg rhsIn.reg] ++ finish dst

/-- The division whose quotient gives a remainder: `sdiv` for `srem`, else `udiv`. -/
@[expose]
public def divOfRem : BinOp → RegOp
  | .srem => .sdiv
  | _ => .udiv

/-- `dst := lhs % rhs` by the division `div`, giving 0 when the divisor is 0 as Lin does. The
quotient goes to `x30`, which the frame record saves, the remainder is `lhs - quotient * rhs`, and
a divisor of 0 multiplies it by 0. -/
@[expose]
public def selectRem (div : RegOp) (dst : Spot) (lhs rhs : Src) : List Instr :=
  moveTo (.reg scratch0) lhs ++ moveTo (.reg scratch1) rhs ++
    [.reg div .x30 scratch0 scratch1, .msub scratch0 .x30 scratch1 scratch0, .cmpImm scratch1 0,
      .cset .x30 .ne, .reg .mul (resultReg dst) scratch0 .x30] ++
    finish dst

/-- `dst := rotl32 lhs rhs`, reducing the count modulo 32 and truncating to 32 bits. -/
@[expose]
public def selectRol32 (dst : Spot) (lhs rhs : Src) : List Instr :=
  moveTo (.reg scratch0) lhs ++ moveTo (.reg scratch1) rhs ++
    [.movz .x30 0xffff 0, .movk .x30 0xffff 1, .reg .and scratch0 scratch0 .x30, .movz .x30 31 0,
      .reg .and scratch1 scratch1 .x30, .movz .x30 32 0, .reg .sub .x30 .x30 scratch1,
      .reg .lsrv .x30 scratch0 .x30, .reg .lslv scratch0 scratch0 scratch1,
      .reg .orr scratch0 scratch0 .x30, .movz .x30 0xffff 0, .movk .x30 0xffff 1,
      .reg .and (resultReg dst) scratch0 .x30] ++
    finish dst

/-- `dst := lhs cmp rhs` as 0 or 1: compare, then set the result from the flags. -/
@[expose]
public def selectCset (cond : Cond) (dst : Spot) (lhs rhs : Src) : List Instr :=
  let lhsIn := toReg scratch0 lhs
  lhsIn.code ++ compare lhsIn.reg rhs ++ [.cset (resultReg dst) cond] ++ finish dst

/-- The pattern of a binary operation. -/
@[expose]
public def selectBin (dst : Spot) (op : BinOp) (lhs rhs : Src) : List Instr :=
  match regOpOf op, condOfBinOp op with
  | some regOp, _ => selectRegOp regOp dst lhs rhs
  | none, some cond => selectCset cond dst lhs rhs
  | none, none =>
    if op = .rol32 then selectRol32 dst lhs rhs else selectRem (divOfRem op) dst lhs rhs

/-- An address `base + offset` as a base register and an offset a load or store can encode, with
the code that computes the base. This is data. -/
public structure Addressed where
  /-- the code that computes the base -/
  code : List Instr
  /-- the base register -/
  base : Reg
  /-- the offset from the base -/
  offset : Nat

/-- Address `base + offset` for an access of `width` bytes, computing `base + offset` into `x16`
when the scaled offset field cannot hold the offset. A large offset goes through `x17`, because
the base may be `x16`. -/
@[expose]
public def addressFor (width : Width) (base : Reg) (offset : Nat) : Addressed :=
  if offset % width.bytes = 0 ∧ offset / width.bytes < 4096 then { code := [], base, offset }
  else
    if offset < 4096 then { code := [.addImm scratch0 base offset], base := scratch0, offset := 0 }
    else
      { code := movImm scratch1 offset ++ [.reg .add scratch0 base scratch1], base := scratch0,
        offset := 0 }

/-- The pattern of `dst := sp + total`, the address of a word of the frame. -/
@[expose]
public def selectFrameAddr (dst : Spot) (total : Nat) : List Instr :=
  let target := resultReg dst
  (if total < 4096 then [.addImm target .sp total]
    else movImm scratch1 total ++ [.addImm target .sp 0, .reg .add target target scratch1]) ++
    finish dst

/-- The pattern of a load of `width` bytes from `addr + offset`. -/
@[expose]
public def selectLoad (dst : Spot) (width : Width) (addr : Src) (offset : Nat) : List Instr :=
  let addrIn := toReg scratch0 addr
  let at_ := addressFor width addrIn.reg offset
  addrIn.code ++ at_.code ++ [.ldr width (resultReg dst) at_.base at_.offset] ++ finish dst

/-- The pattern of a store of the low `width` bytes of `src` to `addr + offset`. -/
@[expose]
public def selectStore (width : Width) (addr : Src) (offset : Nat) (src : Src) : List Instr :=
  let addrIn := toReg scratch0 addr
  let at_ := addressFor width addrIn.reg offset
  let srcIn := toReg scratch1 src
  addrIn.code ++ at_.code ++ srcIn.code ++ [.str width srcIn.reg at_.base at_.offset]

/-- Whether a register offset reaches `[base + index * 2^scale + offset]`, and with the index
shifted or not: the architecture takes no offset beside the index, and a shift of 0 or of the log2
of the width alone. -/
@[expose]
public def idxShift (width : Width) (scale offset : Nat) : Option Bool :=
  if offset ≠ 0 then none
  else if scale = 0 then some false else if 2 ^ scale = width.bytes then some true else none

/-- The code that computes `base + index * 2^scale` into `x16`, for an indexed access that a
register offset does not reach: the product first, then the base added to it. -/
@[expose]
public def addrIdx (base index : Src) (scale : Nat) : List Instr :=
  let indexIn := toReg scratch1 index
  let baseIn := toReg scratch1 base
  indexIn.code ++ movImm scratch0 (2 ^ scale) ++ [.reg .mul scratch0 indexIn.reg scratch0] ++
    baseIn.code ++
    [.reg .add scratch0 baseIn.reg scratch0]

/-- The pattern of a load of `width` bytes from `base + index * 2^scale + offset`: one `ldr` with
a register offset where it reaches, else the address computed into `x16`. -/
@[expose]
public def selectLoadIdx (dst : Spot) (width : Width) (base index : Src) (scale offset : Nat) :
    List Instr :=
  match idxShift width scale offset with
  | some scaled =>
    let baseIn := toReg scratch0 base
    let indexIn := toReg scratch1 index
    baseIn.code ++ indexIn.code ++ [.ldrIdx width (resultReg dst) baseIn.reg indexIn.reg scaled] ++
      finish dst
  | none =>
    let at_ := addressFor width scratch0 offset
    addrIdx base index scale ++ at_.code ++ [.ldr width (resultReg dst) at_.base at_.offset] ++
      finish dst

/-- The pattern of a store of the low `width` bytes of `src` to `base + index * 2^scale + offset`:
one `str` with a register offset where it reaches and the word is in a register, else the address
computed into `x16` and the word brought into `x17`. -/
@[expose]
public def selectStoreIdx (width : Width) (base index : Src) (scale offset : Nat) (src : Src) :
    List Instr :=
  match idxShift width scale offset, src with
  | some scaled, .loc (.reg r) =>
    let baseIn := toReg scratch0 base
    let indexIn := toReg scratch1 index
    baseIn.code ++ indexIn.code ++ [.strIdx width r baseIn.reg indexIn.reg scaled]
  | _, _ =>
    let at_ := addressFor width scratch0 offset
    let srcIn := toReg scratch1 src
    addrIdx base index scale ++ at_.code ++ srcIn.code ++ [.str width srcIn.reg at_.base at_.offset]

/-- The code that puts a system call's arguments in `x0` to `x5` and its AArch64 number in `x8`.
The number must be a constant that the model supports with as many arguments as the call passes. -/
@[expose]
public def syscallSetupWith (ctx : SelCtx) (args : List Src) : Except String (List Instr) := do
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
  let argCode ← moves.parallelMove scratch0 (regMoves syscallArgRegs (args.drop 1))
  return argCode ++ movImm .x8 native

/-- The epilogue but its return: restore the saved registers, release the frame and pop its
record. -/
@[expose]
public def leave (frame : Frame) : List Instr :=
  frame.savedRegs.zipIdx.flatMap (fun (r, i) => [.ldr .w8 r .sp (frame.bodyBytes + 8 * i)]) ++
    moveSp false (frame.bodyBytes + 8 * frame.savedRegs.length) ++
    [.ldr .w8 .x29 .sp 0, .ldr .w8 .x30 .sp 8, .addImm .sp .sp 16]

/-- The start of the prologue: push the frame record of `x29` and `x30` and point `x29` at it. -/
@[expose]
public def pushRecord : List Instr :=
  [.subImm .sp .sp 16, .str .w8 .x29 .sp 0, .str .w8 .x30 .sp 8, .addImm .x29 .sp 0]

/-- The head of the prologue: push the frame record, point `x29` at it, reserve the rest of the
frame and save the callee-saved registers the function writes at its top. -/
@[expose]
public def enter (frame : Frame) : List Instr :=
  pushRecord ++ moveSp true (frame.bodyBytes + 8 * frame.savedRegs.length) ++
    frame.savedRegs.zipIdx.flatMap (fun (r, i) => [.str .w8 r .sp (frame.bodyBytes + 8 * i)])

/-- The largest offset from `sp` that a load or store of a word of the frame can encode. -/
public def frameReach : Nat :=
  8 * 4095

/-- The pieces AArch64 gives selection. An indexed access takes a register offset where the
architecture has one. A system call puts its generic number in `x8` and traps
with `svc`, and a frame whose words lie beyond the reach of `sp` is refused. -/
@[expose]
public def kit : SelKit Reg Instr where
  toMoveKit := moves
  regNum := Reg.num
  regCount := 32
  frameConv := frameConv
  frameCheck frame params :=
    if frame.stackBytes + 8 * params > frameReach then
      some s!"a frame of {frame.stackBytes} bytes, whose words are out of reach of sp"
    else none
  temp := scratch0
  resultScratch := scratch0
  saveOrder := saveOrder
  bin _ _ := selectBin
  frameAddr _ dst total := .ok (selectFrameAddr dst total)
  load _ dst width addr offset := .ok (selectLoad dst width addr offset)
  store _ width addr offset src := .ok (selectStore width addr offset src)
  loadIdx _ dst width base index scale offset :=
    .ok (selectLoadIdx dst width base index scale offset)
  storeIdx _ width base index scale offset src :=
    .ok (selectStoreIdx width base index scale offset src)
  jnz src l :=
    let condIn := toReg scratch0 src;
    condIn.code ++ [.cmpImm condIn.reg 0, .bcond .ne l]
  jcmp cmp lhs rhs l :=
    let lhsIn := toReg scratch0 lhs
    lhsIn.code ++ compare lhsIn.reg rhs ++ [.bcond (condOfCmp cmp) l]
  label := .label
  jmp := .b
  call := .bl
  syscallSetup := syscallSetupWith
  trap := .svc
  trapPost := [.addImm scratch0 .x0 0]
  enter := enter
  leave := leave
  ret := .ret

/-- Select a Lin function. -/
@[expose]
public def select (fn : Lin.Fn (Loc Reg)) : Except String (List Instr) :=
  kit.select fn

end Millipede.A64
