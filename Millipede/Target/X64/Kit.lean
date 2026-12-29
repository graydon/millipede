module

public import Millipede.Target.X64.RegConv
public import Millipede.Target.X64.Syscall
public import Millipede.Backend.SelectKit

/-!
# Instruction selection for x86-64

The pieces x86-64 gives `Backend.SelKit`. A word of the frame is the memory operand
`[rsp + offset]`. A pattern computes in its destination's register when it can, and otherwise in
the scratch register `r11`, with `r10` holding a second operand not in a register. A division
and the high word of a product need `rax` and `rdx` and a shift by a register needs `rcx`, so
their patterns save those registers when they are live after the instruction, and a division by
zero jumps over the `div` or `idiv` to a label of its own.
-/

namespace Millipede.X64.Sel

open Millipede.Backend (MoveKit SelKit InReg wordOf regMoves)
open Millipede.Lin (Loc)
open Millipede.Flat (BinOp Width)

/-- Where a word lives while the selected code runs. -/
public abbrev Spot :=
  Backend.Spot Reg

/-- A source of a word: a spot, or an immediate taken modulo `2^64`. -/
public abbrev Src :=
  Backend.Src Spot

/-- What every pattern of one function needs to know. -/
public abbrev SelCtx :=
  Backend.SelCtx Reg

/-- The memory operand of the frame word at `offset` from `rsp`. -/
@[expose]
public def slotMem (offset : Nat) : Mem :=
  { base := .rsp, disp := offset }

/-- The 32-bit immediate an ALU instruction sign-extends to the word `value`, if any. -/
@[expose]
public def imm32Of (value : Nat) : Option Int :=
  let word := wordOf value
  if word < 2 ^ 31 then some word else if 2 ^ 64 - 2 ^ 31 ≤ word then some (word - 2 ^ 64) else none

/-- Move a word from `src` to `dst`. A move from memory to memory or of an immediate to memory
goes through `r11`, and a move of a spot to itself is no code. -/
@[expose]
public def moveTo (dst : Spot) (src : Src) : List Instr :=
  match dst, src with
  | .reg d, .loc (.reg s) => if d = s then [] else [.movRR d s]
  | .reg d, .loc (.slot offset) => [.load64 d (slotMem offset)]
  | .reg d, .imm value => [.movRI d (wordOf value)]
  | .slot offset, .loc (.reg s) => [.store64 (slotMem offset) s]
  | .slot offset, .loc (.slot from_) =>
    if offset = from_ then [] else [.load64 .r11 (slotMem from_), .store64 (slotMem offset) .r11]
  | .slot offset, .imm value => [.movRI .r11 (wordOf value), .store64 (slotMem offset) .r11]

/-- How x86-64 moves words: through `r11` into a frame word. -/
@[expose]
public def moves : MoveKit Reg Instr :=
  { conv := regConv, moveScratch := .r11, moveTo }

/-- Bring a source into a register: a register stays, and any other is loaded into `scratch`. -/
@[expose]
public def toReg (scratch : Reg) : Src → InReg Reg Instr
  | .loc (.reg r) => { code := [], reg := r }
  | src => { code := moveTo (.reg scratch) src, reg := scratch }

/-- The second operand of an ALU instruction: a register or a sign-extended 32-bit immediate. -/
public inductive AluSrc where
  | reg (r : Reg)
  | imm (value : Int)

/-- An ALU operand prepared from a source: the code that loads it and the operand. This is data. -/
public structure AluIn where
  /-- the code that loads the operand -/
  code : List Instr
  /-- the operand -/
  operand : AluSrc

/-- Prepare the second operand of an ALU instruction, loading it into `scratch` when it is in
memory or an immediate too wide for 32 bits. -/
@[expose]
public def toAluSrc (scratch : Reg) (src : Src) : AluIn :=
  match src with
  | .imm value =>
    match imm32Of value with
    | some imm => { code := [], operand := .imm imm }
    | none => { code := [.movRI scratch (wordOf value)], operand := .reg scratch }
  | _ =>
    let inReg := toReg scratch src;
    { code := inReg.code, operand := .reg inReg.reg }

/-- The ALU instruction `op dst, operand`. -/
@[expose]
public def aluInstr (op : AluOp) (dst : Reg) : AluSrc → Instr
  | .reg r => .aluRR op dst r
  | .imm value => .aluRI op dst value

/-- The register a pattern computes in: the destination's, or `r11` for one in memory. -/
@[expose]
public def resultReg : Spot → Reg
  | .reg r => r
  | .slot _ => .r11

/-- Store the result in `r11` to the destination, the last step of a pattern computing in `r11`. -/
@[expose]
public def finish (dst : Spot) : List Instr :=
  moveTo dst (.loc (.reg .r11))

/-! ## Binary operations -/

/-- The ALU operation of a Lin binary operation that has one. -/
@[expose]
public def aluOpOf : BinOp → Option AluOp
  | .add => some .add
  | .sub => some .sub
  | .band => some .and
  | .bor => some .or
  | .bxor => some .xor
  | _ => none

/-- The condition code of a Lin comparison operation that has one. -/
@[expose]
public def condOfBinOp : BinOp → Option Cond
  | .eq => some .e
  | .ne => some .ne
  | .ult => some .b
  | .ule => some .be
  | .slt => some .l
  | .sle => some .le
  | _ => none

/-- The condition code of a Lin comparison. -/
@[expose]
public def condOfCmp : Lin.Cmp → Cond
  | .eq => .e
  | .ne => .ne
  | .ult => .b
  | .ule => .be
  | .ugt => .a
  | .uge => .ae

/-- The register a two-operand pattern computes in: the destination's when it is a register that
`rhs` does not read, and otherwise `r11`. -/
@[expose]
public def inPlace (dst : Spot) (rhs : Src) : Reg :=
  match dst with
  | .reg d => if rhs.reads (.reg d) then .r11 else d
  | .slot _ => .r11

/-- `dst := lhs op rhs` for an ALU operation, computed in `inPlace dst rhs`. -/
@[expose]
public def selectAlu (op : AluOp) (dst : Spot) (lhs rhs : Src) : List Instr :=
  let target := inPlace dst rhs
  let rhsIn := toAluSrc .r10 rhs
  moveTo (.reg target) lhs ++ rhsIn.code ++ [aluInstr op target rhsIn.operand] ++
    moveTo dst (.loc (.reg target))

/-- `dst := lhs * rhs`, low 64 bits, computed in `inPlace dst rhs`. -/
@[expose]
public def selectMul (dst : Spot) (lhs rhs : Src) : List Instr :=
  let target := inPlace dst rhs
  let rhsIn := toReg .r10 rhs
  moveTo (.reg target) lhs ++ rhsIn.code ++ [.imulRR target rhsIn.reg] ++
    moveTo dst (.loc (.reg target))

/-- `dst := lhs cmp rhs` as 0 or 1: compare, then set the destination's register, or `r11` for a
destination in memory, from the flags. -/
@[expose]
public def selectSetcc (cond : Cond) (dst : Spot) (lhs rhs : Src) : List Instr :=
  let lhsIn := toReg .r11 lhs
  let rhsIn := toAluSrc .r10 rhs
  lhsIn.code ++ rhsIn.code ++
    [aluInstr .cmp lhsIn.reg rhsIn.operand, .setcc cond (resultReg dst)] ++
    moveTo dst (.loc (.reg (resultReg dst)))

/-- `dst := lhs shift rhs`. A shift by an immediate takes the count modulo 64 and shifts in the
destination's register. A shift by a register count needs the count in `cl`, so `rcx` is kept in
`r10` meanwhile when `keepRcx` says it is needed afterwards. -/
@[expose]
public def selectShift (keepRcx : Bool) (op : ShiftOp) (dst : Spot) (lhs rhs : Src) : List Instr :=
  match rhs with
  | .imm count =>
    moveTo (.reg (resultReg dst)) lhs ++ [.shiftI op (resultReg dst) (count % 64)] ++
      moveTo dst (.loc (.reg (resultReg dst)))
  | _ =>
    moveTo (.reg .r11) lhs ++ (if keepRcx then [.movRR .r10 .rcx] else []) ++
      moveTo (.reg .rcx) rhs ++
      [.shiftCL op .r11] ++
      (if keepRcx then [.movRR .rcx .r10] else []) ++
      finish dst

/-- `dst := rotl32 lhs rhs`. An immediate nonzero count modulo 32 compiles to one 32-bit `rol`
instruction, which zero-extends; a zero or variable count clears the upper 32 bits explicitly. -/
@[expose]
public def selectRotl32 (keepRcx : Bool) (dst : Spot) (lhs rhs : Src) : List Instr :=
  match rhs with
  | .imm count =>
    let res := resultReg dst
    let k := count % 32
    moveTo (.reg res) lhs ++ [if k = 0 then .movRR32 res res else .rotl32I res k] ++
      moveTo dst (.loc (.reg res))
  | _ =>
    moveTo (.reg .r11) lhs ++ (if keepRcx then [.movRR .r10 .rcx] else []) ++
      moveTo (.reg .rcx) rhs ++
      [.rotl32CL .r11, .movRR32 .r11 .r11] ++
      (if keepRcx then [.movRR .rcx .r10] else []) ++
      finish dst

/-- The offset of the save slot of a register of `saveOrder`. -/
@[expose]
public def saveOffset (ctx : SelCtx) (r : Reg) : Nat :=
  ctx.frame.saveOffset (saveOrder.idxOf r)

/-- The ones of `rax` and `rdx` that are live after the instruction at `pc`, which a pattern that
uses them as `div` and `mul` do keeps in their save slots meanwhile. -/
@[expose]
public def wideKept (ctx : SelCtx) (pc : Nat) (dst : Spot) : List Reg :=
  [Reg.rax, .rdx].filter (ctx.keeps pc dst)

/-- The start of a pattern on `rax` and `rdx`: `rhs` into `r11`, the kept registers to their save
slots, then `lhs` into `rax`. -/
@[expose]
public def wideStart (ctx : SelCtx) (pc : Nat) (dst : Spot) (lhs rhs : Src) : List Instr :=
  moveTo (.reg .r11) rhs ++
    (wideKept ctx pc dst).map (fun r => .store64 (slotMem (saveOffset ctx r)) r) ++
    moveTo (.reg .rax) lhs

/-- The kept registers of a pattern on `rax` and `rdx` loaded back from their save slots. -/
@[expose]
public def wideRestore (ctx : SelCtx) (pc : Nat) (dst : Spot) : List Instr :=
  (wideKept ctx pc dst).map (fun r => .load64 r (slotMem (saveOffset ctx r)))

/-- The code that turns a signed division by -1 into a division by 1 of the negated dividend, on
which `idiv` cannot fault: it sets `rdx` to -1 when the divisor in `r11` is -1 and to 1 otherwise,
and multiplies the dividend in `rax` and the divisor by it. -/
@[expose]
public def signFix : List Instr :=
  [.aluRI .cmp .r11 (-1), .setcc .e .rdx, .aluRR .add .rdx .rdx, .notR .rdx, .aluRI .add .rdx 2,
    .imulRR .rax .rdx, .imulRR .r11 .rdx]

/-- `dst := lhs / rhs` or `lhs % rhs`, signed when `signed` holds, giving 0 when the divisor is 0
as Lin does. The divisor goes to `r11` and the dividend to `rax`, and a signed division runs
`signFix` first. When the divisor is 0 the division is jumped over, and `r11` already holds the
result. -/
@[expose]
public def selectDiv (ctx : SelCtx) (pc : Nat) (signed remainder : Bool) (dst : Spot)
    (lhs rhs : Src) : List Instr :=
  let label : Nat := ctx.freshBase + pc
  (wideStart ctx pc dst lhs rhs ++ if signed then signFix else []) ++
    [.testRR .r11 .r11, .jcc .e label, if signed then .idiv .r11 else .div .r11,
      .movRR .r11 (if remainder then .rdx else .rax), .label label] ++
    wideRestore ctx pc dst ++
    finish dst

/-- `dst :=` the high word of the unsigned product `lhs * rhs`. The multiplier goes to `r11` and
the multiplicand to `rax`, and `mul` leaves the product in `rdx:rax`. -/
@[expose]
public def selectMulHi (ctx : SelCtx) (pc : Nat) (dst : Spot) (lhs rhs : Src) : List Instr :=
  wideStart ctx pc dst lhs rhs ++ [.mulR .r11, .movRR .r11 .rdx] ++ wideRestore ctx pc dst ++
    finish dst

/-- The exponent `k` when `src` is an immediate whose word is `2^k`. -/
@[expose]
public def powerOfTwo : Src → Option Nat
  | .imm value => if wordOf value = 2 ^ (wordOf value).log2 then some (wordOf value).log2 else none
  | .loc _ => none

/-- The pattern of a binary operation at `pc`. A multiplication, division or remainder by an
immediate power of two `2^k` is a shift by `k` or a mask of `k` bits, as a C compiler selects it,
because a `div` takes tens of cycles. -/
@[expose]
public def selectBin (ctx : SelCtx) (pc : Nat) (dst : Spot) (op : BinOp) (lhs rhs : Src) :
    List Instr :=
  match op with
  | .add | .sub | .band | .bor | .bxor => selectAlu ((aluOpOf op).getD .add) dst lhs rhs
  | .mul =>
    match powerOfTwo rhs with
    | some k => selectShift false .shl dst lhs (.imm k)
    | none => selectMul dst lhs rhs
  | .mulhu => selectMulHi ctx pc dst lhs rhs
  | .udiv =>
    match powerOfTwo rhs with
    | some k => selectShift false .shr dst lhs (.imm k)
    | none => selectDiv ctx pc false false dst lhs rhs
  | .urem =>
    match powerOfTwo rhs with
    | some k => selectAlu .and dst lhs (.imm (2 ^ k - 1))
    | none => selectDiv ctx pc false true dst lhs rhs
  | .sdiv => selectDiv ctx pc true false dst lhs rhs
  | .srem => selectDiv ctx pc true true dst lhs rhs
  | .shl => selectShift (ctx.keeps pc dst .rcx) .shl dst lhs rhs
  | .shr => selectShift (ctx.keeps pc dst .rcx) .shr dst lhs rhs
  | .sar => selectShift (ctx.keeps pc dst .rcx) .sar dst lhs rhs
  | .rol32 => selectRotl32 (ctx.keeps pc dst .rcx) dst lhs rhs
  | .eq | .ne | .ult | .ule | .slt | .sle => selectSetcc ((condOfBinOp op).getD .e) dst lhs rhs

/-! ## Shorter patterns -/

/-- Whether a source is the immediate `2^32 - 1`, the mask of a word's low half. -/
@[expose]
public def isLow32Mask : Src → Bool
  | .imm value => wordOf value == 2 ^ 32 - 1
  | .loc _ => false

/-- `dst := src & 0xffffffff` as the 32-bit move, which zero-extends, in the destination's
register or `r11`. -/
@[expose]
public def selectLow32 (dst : Spot) (src : Src) : List Instr :=
  let srcIn := toReg (resultReg dst) src
  srcIn.code ++ [.movRR32 (resultReg dst) srcIn.reg] ++ moveTo dst (.loc (.reg (resultReg dst)))

/-- Whether a binary operation is a commutative ALU operation. -/
@[expose]
public def commutesAlu : BinOp → Bool
  | .add | .band | .bor | .bxor => true
  | _ => false

/-- A pattern shorter than `selectBin`'s for some operations, as a C compiler selects them: a mask
of the low half is the 32-bit move, a multiplication by a power of two on the left is a shift, and
a commutative operation whose right operand is the destination's register swaps its operands, so
that it computes in place. -/
@[expose]
public def selectQuick (dst : Spot) (op : BinOp) (lhs rhs : Src) : Option (List Instr) :=
  if op = .band ∧ isLow32Mask rhs then some (selectLow32 dst lhs)
  else
    if op = .band ∧ isLow32Mask lhs then some (selectLow32 dst rhs)
    else
      if op = .mul then (powerOfTwo lhs).map fun k => selectShift false .shl dst rhs (.imm k)
      else
        if commutesAlu op ∧ rhs.reads dst then some (selectAlu ((aluOpOf op).getD .add) dst rhs lhs)
        else none

/-- The pattern of a binary operation at `pc`: `selectQuick`'s when it has one, and otherwise
`selectBin`'s. -/
@[expose]
public def selectBinQuick (ctx : SelCtx) (pc : Nat) (dst : Spot) (op : BinOp) (lhs rhs : Src) :
    List Instr :=
  (selectQuick dst op lhs rhs).getD (selectBin ctx pc dst op lhs rhs)

/-! ## Memory, jumps and system calls -/

/-- The displacement of a memory operand from a Lin offset, which must be below `2^31` so that the
machine's sign-extended displacement adds the same number. -/
@[expose]
public def disp (ctx : SelCtx) (offset : Nat) : Except String Int :=
  if offset < 2 ^ 31 then .ok offset else ctx.refuse s!"an offset of {offset} bytes"

/-- The zero-extending load of a width into a register. -/
@[expose]
public def loadInstr (width : Width) (dst : Reg) (src : Mem) : Instr :=
  match width with
  | .w1 => .load8 dst src
  | .w2 => .load16 dst src
  | .w4 => .load32 dst src
  | .w8 => .load64 dst src

/-- The store of the low bytes of a register at a width. -/
@[expose]
public def storeInstr (width : Width) (dst : Mem) (src : Reg) : Instr :=
  match width with
  | .w1 => .store8 dst src
  | .w2 => .store16 dst src
  | .w4 => .store32 dst src
  | .w8 => .store64 dst src

/-- The pattern of `dst := rsp + total`, the address of a word of the frame. -/
@[expose]
public def selectFrameAddr (ctx : SelCtx) (dst : Spot) (total : Nat) : Except String (List Instr) :=
  do
  let disp ← disp ctx total
  return [.lea (resultReg dst) { base := .rsp, disp }] ++ moveTo dst (.loc (.reg (resultReg dst)))

/-- The pattern of a load of `width` bytes from `addr + offset`. -/
@[expose]
public def selectLoad (ctx : SelCtx) (dst : Spot) (width : Width) (addr : Src) (offset : Nat) :
    Except String (List Instr) := do
  let disp ← disp ctx offset
  let addrIn := toReg .r11 addr
  return addrIn.code ++ [loadInstr width (resultReg dst) { base := addrIn.reg, disp }] ++
      moveTo dst (.loc (.reg (resultReg dst)))

/-- The pattern of a store of the low `width` bytes of `src` to `addr + offset`. -/
@[expose]
public def selectStore (ctx : SelCtx) (width : Width) (addr : Src) (offset : Nat) (src : Src) :
    Except String (List Instr) := do
  let disp ← disp ctx offset
  let addrIn := toReg .r11 addr
  let srcIn := toReg .r10 src
  return addrIn.code ++ srcIn.code ++ [storeInstr width { base := addrIn.reg, disp } srcIn.reg]

/-- The memory operand `[base + index * 2^scale + disp]` of an indexed access, with the base in
`r11` or its register and the index in `r10` or its register. -/
@[expose]
public def idxMem (base index : Src) (scale : Nat) (disp : Int) : Mem :=
  { base := (toReg .r11 base).reg, disp, index := some ((toReg .r10 index).reg, scale) }

/-- The pattern of a load of `width` bytes from `base + index * 2^scale + offset`, one
instruction when both are in registers. -/
@[expose]
public def selectLoadIdx (ctx : SelCtx) (dst : Spot) (width : Width) (base index : Src)
    (scale offset : Nat) : Except String (List Instr) := do
  let disp ← disp ctx offset
  return (toReg .r11 base).code ++ (toReg .r10 index).code ++
      [loadInstr width (resultReg dst) (idxMem base index scale disp)] ++
      moveTo dst (.loc (.reg (resultReg dst)))

/-- The pattern of a store of the low `width` bytes of `src` to `base + index * 2^scale + offset`:
one store to `[base + index * 2^scale + disp]` when the word is in a register. Otherwise the
address goes to `r11` with `lea`, which frees `r10` for the word, and the store is then
`selectStore`'s. -/
@[expose]
public def selectStoreIdx (ctx : SelCtx) (width : Width) (base index : Src) (scale offset : Nat)
    (src : Src) : Except String (List Instr) := do
  let disp ← disp ctx offset
  match src with
  | .loc (.reg r) =>
    return (toReg .r11 base).code ++ (toReg .r10 index).code ++
        [storeInstr width (idxMem base index scale disp) r]
  | _ =>
    return (toReg .r11 base).code ++ (toReg .r10 index).code ++
        [.lea .r11 (idxMem base index scale 0)] ++
        (toReg .r10 src).code ++
        [storeInstr width { base := .r11, disp } (toReg .r10 src).reg]

/-- The copy of a system call's fourth argument from `rcx`, where the parallel move of
`syscallSetup` puts it, into `r10`, when the call has one. -/
@[expose]
public def r10Copy (args : List Src) : List Instr :=
  if 4 < args.length then moveTo (.reg .r10) (.loc (.reg .rcx)) else []

/-- The code that puts a system call's number in `rax` and its arguments in `rdi`, `rsi`, `rdx`,
`r10`, `r8` and `r9`. The number must be a constant that the machine model supports with as many
arguments as the call passes. One parallel move through `r11` moves the words into the registers
of `syscallStageRegs`, which hold the fourth argument in `rcx` rather than in `r10`, a scratch
register that a parallel move may not name, and `r10Copy` then copies it into `r10`. -/
@[expose]
public def syscallSetup (ctx : SelCtx) (args : List Src) : Except String (List Instr) := do
  match args.head? with
  | some (.imm number) =>
    if linuxSyscallArity number ≠ some (args.length - 1) then
      ctx.refuse
          s!"system call {number} with {args.length - 1} arguments, which the machine \
        model does not support"
  | _ =>
    ctx.refuse "a system call whose number is not a constant"
  let argCode ← moves.parallelMove .r11 (regMoves syscallStageRegs args)
  return argCode ++ r10Copy args

/-- The head of the prologue: keep the frame-pointer chain, push the callee-saved registers the
function writes, and reserve the rest of the frame. -/
@[expose]
public def enter (frame : Frame) : List Instr :=
  [.push .rbp, .movRR .rbp .rsp] ++ frame.savedRegs.map .push ++
    (if frame.bodyBytes = 0 then [] else [.aluRI .sub .rsp frame.bodyBytes])

/-- The epilogue but its return: release the frame and restore the saved registers and `rbp`. -/
@[expose]
public def leave (frame : Frame) : List Instr :=
  (if frame.bodyBytes = 0 then [] else [.aluRI .add .rsp frame.bodyBytes]) ++
    frame.savedRegs.reverse.map .pop ++
    [.pop .rbp]

/-- The pieces x86-64 gives selection. A frame or a parameter word beyond the reach of a 32-bit
displacement from `rsp` is refused. -/
@[expose]
public def kit : SelKit Reg Instr where
  toMoveKit := moves
  regNum := Reg.num
  regCount := 16
  frameConv := frameConv
  frameCheck frame params :=
    if frame.stackBytes ≥ 2 ^ 31 then some s!"a frame of {frame.stackBytes} bytes"
    else
      if frame.stackBytes + 8 * params ≥ 2 ^ 31 then
        some s!"{params} parameter words, whose stack words are out of reach"
      else none
  temp := .r10
  resultScratch := .r11
  saveOrder := saveOrder
  bin := selectBinQuick
  frameAddr := selectFrameAddr
  load := selectLoad
  store := selectStore
  loadIdx := selectLoadIdx
  storeIdx := selectStoreIdx
  jnz src l :=
    let condIn := toReg .r11 src;
    condIn.code ++ [.testRR condIn.reg condIn.reg, .jcc .ne l]
  jcmp cmp lhs rhs l :=
    let lhsIn := toReg .r11 lhs
    let rhsIn := toAluSrc .r10 rhs
    lhsIn.code ++ rhsIn.code ++ [aluInstr .cmp lhsIn.reg rhsIn.operand, .jcc (condOfCmp cmp) l]
  label := .label
  jmp := .jmp
  call := .call
  syscallSetup := syscallSetup
  trap := .syscall
  trapPost := [.movRR .r11 .rax]
  enter := enter
  leave := leave
  ret := .ret

end Millipede.X64.Sel

namespace Millipede.X64

/-- Select a Lin function after register allocation: the prologue of its frame, then the pattern
of each instruction, or a refusal that names the construct it cannot select. -/
@[expose]
public def select (fn : Lin.Fn (Lin.Loc Reg)) : Except String (List Instr) :=
  Sel.kit.select fn

end Millipede.X64
