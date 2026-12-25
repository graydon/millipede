module

public import Millipede.Target.RV32.Frame
public import Millipede.Target.RV32.Sem
public import Millipede.Backend.SelectKit

/-!
# Instruction selection for RISC-V 32

`select` translates one allocated Lin function into RISC-V 32 instructions, a fixed pattern per
Lin instruction, and refuses with a message a function outside the patterns. The prologue, calls,
system calls and returns are the shared patterns of `Backend.SelKit`. The others bring operands
into registers, `t5` and `t6` for those not in one and `zero` for 0, compute in the destination's
register or `t5`, and store a result bound for memory.

A frame word at an offset of 2048 or more is addressed through `t4`, set to `sp` plus the offset.
Lin divides by zero to 0, where `divu` gives all ones and `remu` the dividend, so those patterns
multiply the machine's result by whether the divisor is nonzero.
-/

namespace Millipede.RV32

open Millipede.Lin (Loc)
open Millipede.Flat (BinOp Width)
open Millipede.Backend (MoveKit SelKit InReg wordOf regMoves)

/-- Where a word lives while the selected code runs. -/
public abbrev Spot :=
  Backend.Spot Reg

/-- A source of a word: a spot, or an immediate taken modulo `2^32`. -/
public abbrev Src :=
  Backend.Src Spot

/-- A 32-bit word as a natural number below `2^32`. -/
@[expose] public def wordOf32 (value : Nat) : Nat :=
  wordOf value 32

/-- The first scratch register: an operand or result not in a register; it breaks move cycles. -/
@[expose] public def scratch0 : Reg :=
  .t5

/-- The second scratch register: a second operand, or a move between two frame words. -/
@[expose] public def scratch1 : Reg :=
  .t6

/-- The scratch register that holds the address of a word beyond the reach of a 12-bit offset. -/
@[expose] public def addrScratch : Reg :=
  .t4

/-! ## Constants and addresses -/

/-- A 32-bit word read as a signed number. -/
@[expose] public def signedOf (word : Nat) : Int :=
  if word < 2 ^ 31 then word else (word : Int) - 2 ^ 32

/-- The low 12 bits of a number as the signed `addi` immediate, leaving a multiple of 4096. -/
@[expose] public def low12 (value : Int) : Int :=
  (value + 2048) % 4096 - 2048

/-- The digits of a 32-bit word in base `2^11`, the most significant first, without leading zeros. -/
@[expose] public def digits11 (word : Nat) : List Nat :=
  ((List.range 3).reverse.map fun i => word / 2 ^ (11 * i) % 2 ^ 11).dropWhile (· == 0)

/-- Build a constant in a register: `addi` from `zero` when it fits a signed 12-bit immediate,
`lui` and `addi` when it fits below `2^31 - 2048`, and otherwise its digits in base `2^11`,
each shifted in with `slli` and added with `addi`. -/
@[expose] public def movImm (dst : Reg) (value : Nat) : List Instr :=
  let word : Nat := wordOf32 value
  let signed : Int := signedOf word
  if -2048 ≤ signed ∧ signed < 2048 then [.imm .addi dst .zero signed]
  else
    if -2 ^ 31 ≤ signed ∧ signed < 2 ^ 31 - 2048 then
      let low : Int := low12 signed
      .lui dst ((signed - low) / 4096) :: (if low = 0 then [] else [.imm .addi dst dst low])
    else
      match digits11 word with
      | [] => [.imm .addi dst .zero 0]
      | first :: rest =>
        .imm .addi dst .zero (first : Int) ::
          rest.flatMap fun (digit : Nat) =>
            .slli dst dst 11 :: (if digit = 0 then [] else [.imm .addi dst dst (digit : Int)])

/-- `base + offset` as a base register and a 12-bit offset, with code for the base. This is data. -/
public structure Addressed where
  /-- the code that computes the base -/
  code : List Instr
  /-- the base register -/
  base : Reg
  /-- the offset from the base -/
  offset : Int

/-- Address `base + offset`, computing it into `t4` when the offset does not fit 12 signed bits. -/
@[expose] public def addressFor (base : Reg) (offset : Nat) : Addressed :=
  if offset < 2048 then { code := [], base, offset }
  else
    { code := movImm addrScratch offset ++ [.reg .add addrScratch base addrScratch],
      base := addrScratch, offset := 0 }

/-- Load the word of the frame at `offset` from `sp` into `dst`. -/
@[expose] public def loadSlot (dst : Reg) (offset : Nat) : List Instr :=
  let at_ := addressFor .sp offset
  at_.code ++ [.load .w4 dst at_.base at_.offset]

/-- Store `src` to the word of the frame at `offset` from `sp`. -/
@[expose] public def storeSlot (src : Reg) (offset : Nat) : List Instr :=
  let at_ := addressFor .sp offset
  at_.code ++ [.store .w4 src at_.base at_.offset]

/-- Move `sp` by `bytes`, down when `down` holds, through `t4` when `addi` cannot. -/
@[expose] public def moveSp (down : Bool) (bytes : Nat) : List Instr :=
  if bytes = 0 then []
  else
    if bytes < 2048 then [.imm .addi .sp .sp (if down then -(bytes : Int) else bytes)]
    else movImm addrScratch bytes ++ [.reg (if down then .sub else .add) .sp .sp addrScratch]

/-! ## Moves -/

/-- Move a word from `src` to `dst`. A move from memory to memory or of a nonzero immediate to
memory goes through `t6`, and a move of a spot to itself is no code. -/
@[expose] public def moveTo (dst : Spot) (src : Src) : List Instr :=
  match dst, src with
  | .reg d, .loc (.reg s) => if d = s then [] else [.imm .addi d s 0]
  | .reg d, .loc (.slot offset) => loadSlot d offset
  | .reg d, .imm value => movImm d value
  | .slot offset, .loc (.reg s) => storeSlot s offset
  | .slot offset, .loc (.slot from_) =>
    if offset = from_ then [] else loadSlot scratch1 from_ ++ storeSlot scratch1 offset
  | .slot offset, .imm value =>
    if wordOf32 value = 0 then storeSlot .zero offset
    else movImm scratch1 value ++ storeSlot scratch1 offset

/-- Bring a source into a register: a register source stays where it is, the constant 0 is
`zero`, and any other source is loaded into `scratch`. -/
@[expose] public def toReg (scratch : Reg) : Src → InReg Reg Instr
  | .loc (.reg r) => { code := [], reg := r }
  | src@(.imm value) =>
    if wordOf32 value = 0 then { code := [], reg := .zero }
    else { code := moveTo (.reg scratch) src, reg := scratch }
  | src => { code := moveTo (.reg scratch) src, reg := scratch }

/-- How RISC-V 32 moves words: through `t6` into a frame word. -/
@[expose] public def moves : MoveKit Reg Instr :=
  { conv := regConv, moveScratch := scratch1, moveTo }

/-- The register a pattern computes in: the destination's, or `t5` for one in memory. -/
@[expose] public def resultReg : Spot → Reg
  | .reg r => r
  | .slot _ => scratch0

/-- Store the result held in `resultReg dst` to the destination, the last step of a pattern. -/
@[expose] public def finish (dst : Spot) : List Instr :=
  moveTo dst (.loc (.reg (resultReg dst)))

/-- What every pattern of one function needs to know. -/
public abbrev SelCtx :=
  Backend.SelCtx Reg

/-! ## Patterns -/

/-- The register operation of a Lin binary operation that is one machine instruction. -/
@[expose] public def regOpOf : BinOp → Option RegOp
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

/-- The immediate that adds the constant `rhs` for `op`, when there is one: the constant itself
for an addition and its negation for a subtraction, when `addi` can take it. -/
@[expose] public def addImmOf (op : BinOp) (rhs : Src) : Option Int :=
  match op, rhs with
  | .add, .imm value => if wordOf32 value < 2048 then some (wordOf32 value) else none
  | .sub, .imm value => if wordOf32 value ≤ 2048 then some (-(wordOf32 value : Int)) else none
  | _, _ => none

/-- The machine instructions of `target := lhs op rhs` with both operands in registers. -/
@[expose] public def binOpCode (op : BinOp) (target lhs rhs : Reg) : List Instr :=
  match regOpOf op with
  | some regOp => [.reg regOp target lhs rhs]
  | none =>
    match op with
    | .udiv =>
      [.reg .divu scratch0 lhs rhs, .reg .sltu scratch1 .zero rhs,
        .reg .mul target scratch0 scratch1]
    | .urem =>
      [.reg .remu scratch0 lhs rhs, .reg .sltu scratch1 .zero rhs,
        .reg .mul target scratch0 scratch1]
    | .sdiv =>
      [.reg .div scratch0 lhs rhs, .reg .sltu scratch1 .zero rhs,
        .reg .mul target scratch0 scratch1]
    | .srem =>
      [.reg .rem scratch0 lhs rhs, .reg .sltu scratch1 .zero rhs,
        .reg .mul target scratch0 scratch1]
    | .eq => [.reg .xor scratch0 lhs rhs, .imm .sltiu target scratch0 1]
    | .ne => [.reg .xor scratch0 lhs rhs, .reg .sltu target .zero scratch0]
    | .ule => [.reg .sltu target rhs lhs, .imm .xori target target 1]
    | .sle => [.reg .slt target rhs lhs, .imm .xori target target 1]
    | .rol32 =>
      [.imm .addi .t4 lhs 0, .imm .addi .t5 .zero 31, .reg .and .t5 rhs .t5,
        .imm .addi .t6 .zero 32, .reg .sub .t6 .t6 .t5, .reg .sll .t5 .t4 .t5,
        .reg .srl .t6 .t4 .t6, .reg .or target .t5 .t6]
    | _ => [.reg .sltu target lhs rhs]

/-- The pattern of a binary operation: the operands into registers, the operation, and the result
to the destination. An addition or subtraction of a small constant takes `addi`. -/
@[expose] public def selectBin (dst : Spot) (op : BinOp) (lhs rhs : Src) : List Instr :=
  let lhsIn := toReg scratch0 lhs
  let target := resultReg dst
  match addImmOf op rhs with
  | some imm => lhsIn.code ++ [.imm .addi target lhsIn.reg imm] ++ finish dst
  | none =>
    let rhsIn := toReg scratch1 rhs
    lhsIn.code ++ rhsIn.code ++ binOpCode op target lhsIn.reg rhsIn.reg ++ finish dst

/-- The branch of a Lin comparison of two registers to a label. -/
@[expose] public def branchOf (cmp : Lin.Cmp) (lhs rhs : Reg) (l : Nat) : Instr :=
  match cmp with
  | .eq => .branch .eq lhs rhs l
  | .ne => .branch .ne lhs rhs l
  | .ult => .branch .ltu lhs rhs l
  | .uge => .branch .geu lhs rhs l
  | .ugt => .branch .ltu rhs lhs l
  | .ule => .branch .geu rhs lhs l

/-- The pattern of `dst := sp + total`, the address of a word of the frame. -/
@[expose] public def selectFrameAddr (dst : Spot) (total : Nat) : List Instr :=
  let target := resultReg dst
  (if total < 2048 then [.imm .addi target .sp total]
    else movImm scratch1 total ++ [.reg .add target .sp scratch1]) ++
    finish dst

/-- The pattern of a load of `width` bytes from `addr + offset`. -/
@[expose] public def selectLoad (dst : Spot) (width : MemWidth) (addr : Src) (offset : Nat) :
    List Instr :=
  let addrIn := toReg scratch0 addr
  let at_ := addressFor addrIn.reg offset
  addrIn.code ++ at_.code ++ [.load width (resultReg dst) at_.base at_.offset] ++ finish dst

/-- The pattern of a store of the low `width` bytes of `src` to `addr + offset`. -/
@[expose] public def selectStore (width : MemWidth) (addr : Src) (offset : Nat) (src : Src) :
    List Instr :=
  let srcIn := toReg scratch1 src
  let addrIn := toReg scratch0 addr
  let at_ := addressFor addrIn.reg offset
  srcIn.code ++ addrIn.code ++ at_.code ++ [.store width srcIn.reg at_.base at_.offset]

/-- The code that puts a system call's arguments in `a0` to `a5` and its RISC-V number in `a7`.
The number must be a constant that the model supports with as many arguments as the call passes. -/
@[expose] public def syscallSetup (ctx : SelCtx) (args : List Src) : Except String (List Instr) := do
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
  return argCode ++ movImm .a7 native

/-- The start of the prologue: push the frame record of `s0` and `ra` and point `s0` at the caller's `sp`. -/
@[expose] public def pushRecord : List Instr :=
  [.imm .addi .sp .sp (-16), .store .w4 .s0 .sp 0, .store .w4 .ra .sp 4, .imm .addi .s0 .sp 16]

/-- The head of the prologue: push the frame record, point `s0` at the caller's `sp`, reserve the
rest of the frame and save the callee-saved registers the function writes at its top. -/
@[expose] public def enter (frame : Frame) : List Instr :=
  pushRecord ++ moveSp true (frame.bodyBytes + 4 * frame.savedRegs.length) ++
    frame.savedRegs.zipIdx.flatMap (fun (r, i) => storeSlot r (frame.bodyBytes + 4 * i))

/-- The epilogue but its return: restore the saved registers, release the frame and pop its
record. -/
@[expose] public def leave (frame : Frame) : List Instr :=
  frame.savedRegs.zipIdx.flatMap (fun (r, i) => loadSlot r (frame.bodyBytes + 4 * i)) ++
    moveSp false (frame.bodyBytes + 4 * frame.savedRegs.length) ++
    [.load .w4 .s0 .sp 0, .load .w4 .ra .sp 4, .imm .addi .sp .sp 16]

/-- The pieces RISC-V 32 gives selection. A system call puts its generic number in `a7` and traps
with `ecall`. -/
@[expose] public def kit : SelKit Reg Instr where
  toMoveKit := moves
  regNum := Reg.num
  regCount := 32
  frameConv := frameConv
  frameCheck _ _ := none
  temp := scratch0
  resultScratch := scratch0
  saveOrder := saveOrder
  bin _ _ := selectBin
  frameAddr _ dst total := .ok (selectFrameAddr dst total)
  load ctx dst width addr offset :=
    match MemWidth.ofFlat? width with
    | some mw => .ok (selectLoad dst mw addr offset)
    | none => ctx.refuse "an 8-byte load on rv32"
  store ctx width addr offset src :=
    match MemWidth.ofFlat? width with
    | some mw => .ok (selectStore mw addr offset src)
    | none => ctx.refuse "an 8-byte store on rv32"
  jnz src l :=
    let condIn := toReg scratch0 src;
    condIn.code ++ [.branch .ne condIn.reg .zero l]
  jcmp cmp lhs rhs l :=
    let lhsIn := toReg scratch0 lhs
    let rhsIn := toReg scratch1 rhs
    lhsIn.code ++ rhsIn.code ++ [branchOf cmp lhsIn.reg rhsIn.reg l]
  label := .label
  jmp := .j
  call := .call
  syscallSetup := syscallSetup
  trap := .ecall
  trapPost := [.imm .addi scratch0 .a0 0]
  enter := enter
  leave := leave
  ret := .ret
  wordBits := 32

/-- Select a Lin function. -/
@[expose] public def select (fn : Lin.Fn (Loc Reg)) : Except String (List Instr) :=
  kit.select fn

end Millipede.RV32
