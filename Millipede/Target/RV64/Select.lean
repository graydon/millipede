module

public import Millipede.Target.RV64.Frame
public import Millipede.Target.RV64.Sem
public import Millipede.Backend.ParallelMove
public import Millipede.Backend.Pipeline

/-!
# Instruction selection for RISC-V 64

`select` translates one Lin function after register allocation into RISC-V instructions. It lays
out the frame with `Frame.ofFn`, emits the prologue, and then gives each Lin instruction a
machine sequence from a fixed set of patterns. It refuses a function with a message that names
the construct when the function falls outside the patterns, such as a location that register
allocation may not assign or a call with more than two result words.

A Lin location becomes a spot, which is a register or a word of the frame at an offset from
`sp`. A pattern brings its operands into registers, the scratch registers `t5` and `t6` for those
that are not in one and `zero` for the constant 0, computes in the register of its destination or
in `t5`, and stores a result whose destination is in memory. Calls, system calls, returns and the
function's entry move several words at once with `Backend.parallelMoveGo`, breaking each cycle of
moves with `t5`.

Loads, stores and `addi` take a signed 12-bit offset, so a word of the frame at an offset of 2048
or more is addressed through `t4`, which the pattern sets to `sp` plus the offset just before the
access, and `sp` moves by such an amount through `t4` too. A constant is built in a register with
one `addi` when it fits 12 bits, `lui` and `addi` when it fits 32, and otherwise eleven bits at a
time with `slli` and `addi`.

Lin divides by zero to 0, where `divu` gives all ones and `remu` the dividend, so the patterns of
division and remainder multiply the machine's result by whether the divisor is nonzero.
-/

@[expose] public section

namespace Millipede.RV64

open Millipede.Lin (Loc)
open Millipede.Flat (BinOp Width)
open Millipede.Backend (Move parallelMoveGo allDistinct)

/-- Where a word lives while the selected code runs: a register, or the word of the frame at an
offset from `sp`. -/
inductive Spot where
  | reg (r : Reg)
  | slot (offset : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- A source of a word: a spot, or an immediate taken modulo `2^64`. -/
abbrev Src := Backend.Src Spot

/-- The first scratch register, which holds an operand or result that is not in a register and
breaks a cycle of moves. -/
def scratch0 : Reg := .t5

/-- The second scratch register, which holds a second operand and carries a move between two
words of the frame. -/
def scratch1 : Reg := .t6

/-- The scratch register that holds the address of a word beyond the reach of a 12-bit offset. -/
def addrScratch : Reg := .t4

/-! ## Constants and addresses -/

/-- An immediate as a 64-bit word. -/
def wordOf (value : Nat) : Nat := value % 2 ^ 64

/-- A 64-bit word read as a signed number. -/
def signedOf (word : Nat) : Int := if word < 2 ^ 63 then word else (word : Int) - 2 ^ 64

/-- The low 12 bits of a number as the signed immediate `addi` adds, so that the rest is a
multiple of 4096. -/
def low12 (value : Int) : Int := (value + 2048) % 4096 - 2048

/-- The digits of a word in base `2^11`, the most significant first, without leading zeros. -/
def digits11 (word : Nat) : List Nat :=
  ((List.range 6).reverse.map fun i => word / 2 ^ (11 * i) % 2 ^ 11).dropWhile (· == 0)

/-- Build a constant in a register: `addi` from `zero` when it fits a signed 12-bit immediate,
`lui` and `addi` when it fits a signed 32-bit number, and otherwise its digits in base `2^11`,
each shifted in with `slli` and added with `addi`. -/
def movImm (dst : Reg) (value : Nat) : List Instr :=
  let word : Nat := wordOf value
  let signed : Int := signedOf word
  if -2048 ≤ signed ∧ signed < 2048 then [.imm .addi dst .zero signed]
  else if -2 ^ 31 ≤ signed ∧ signed < 2 ^ 31 - 2048 then
    let low : Int := low12 signed
    .lui dst ((signed - low) / 4096) :: (if low = 0 then [] else [.imm .addi dst dst low])
  else
    match digits11 word with
    | [] => [.imm .addi dst .zero 0]
    | first :: rest =>
      .imm .addi dst .zero (first : Int) :: rest.flatMap fun (digit : Nat) =>
        .slli dst dst 11 :: (if digit = 0 then [] else [.imm .addi dst dst (digit : Int)])

/-- An address `base + offset` as a base register and a 12-bit offset, with the code that computes
the base. This is data. -/
structure Addressed where
  /-- the code that computes the base -/
  code : List Instr
  /-- the base register -/
  base : Reg
  /-- the offset from the base -/
  offset : Int

/-- Address `base + offset`, computing `base + offset` into `t4` when the offset does not fit a
signed 12-bit immediate. -/
def addressFor (base : Reg) (offset : Nat) : Addressed :=
  if offset < 2048 then { code := [], base, offset }
  else { code := movImm addrScratch offset ++ [.reg .add addrScratch base addrScratch],
         base := addrScratch, offset := 0 }

/-- Load the word of the frame at `offset` from `sp` into `dst`. -/
def loadSlot (dst : Reg) (offset : Nat) : List Instr :=
  let at_ := addressFor .sp offset
  at_.code ++ [.load .w8 dst at_.base at_.offset]

/-- Store `src` to the word of the frame at `offset` from `sp`. -/
def storeSlot (src : Reg) (offset : Nat) : List Instr :=
  let at_ := addressFor .sp offset
  at_.code ++ [.store .w8 src at_.base at_.offset]

/-- Move `sp` by `bytes`, down when `down` holds, through `t4` when `addi` cannot take the
amount. -/
def moveSp (down : Bool) (bytes : Nat) : List Instr :=
  if bytes = 0 then []
  else if bytes < 2048 then [.imm .addi .sp .sp (if down then -(bytes : Int) else bytes)]
  else movImm addrScratch bytes ++ [.reg (if down then .sub else .add) .sp .sp addrScratch]

/-! ## Moves -/

/-- Move a word from `src` to `dst`. A move from memory to memory or of a nonzero immediate to
memory goes through `t6`, and a move of a spot to itself is no code. -/
def moveTo (dst : Spot) (src : Src) : List Instr :=
  match dst, src with
  | .reg d, .loc (.reg s) => if d = s then [] else [.imm .addi d s 0]
  | .reg d, .loc (.slot offset) => loadSlot d offset
  | .reg d, .imm value => movImm d value
  | .slot offset, .loc (.reg s) => storeSlot s offset
  | .slot offset, .loc (.slot from_) =>
    if offset = from_ then [] else loadSlot scratch1 from_ ++ storeSlot scratch1 offset
  | .slot offset, .imm value =>
    if wordOf value = 0 then storeSlot .zero offset
    else movImm scratch1 value ++ storeSlot scratch1 offset

/-- A source brought into a register: the code that loads it and the register that then holds
it. This is data. -/
structure InReg where
  /-- the code that loads the source -/
  code : List Instr
  /-- the register that holds the source after the code -/
  reg : Reg

/-- Bring a source into a register: a register source stays where it is, the constant 0 is
`zero`, and any other source is loaded into `scratch`. -/
def toReg (scratch : Reg) : Src → InReg
  | .loc (.reg r) => { code := [], reg := r }
  | src@(.imm value) =>
    if wordOf value = 0 then { code := [], reg := .zero }
    else { code := moveTo (.reg scratch) src, reg := scratch }
  | src => { code := moveTo (.reg scratch) src, reg := scratch }

/-- The register a pattern computes a result in: the destination's register, or `t5` when the
destination is in memory. -/
def resultReg : Spot → Reg
  | .reg r => r
  | .slot _ => scratch0

/-- Store the result held in `resultReg dst` to the destination, which is the last step of a
pattern. -/
def finish (dst : Spot) : List Instr := moveTo dst (.loc (.reg (resultReg dst)))

/-- The machine code of a sequence of moves. -/
def movesCode (moves : List (Move Spot)) : List Instr :=
  moves.flatMap fun move => moveTo move.dst move.src

/-- Whether a spot is one of the scratch registers. -/
def Spot.isScratch : Spot → Bool
  | .reg r => scratchRegs.contains r
  | .slot _ => false

/-- Make a set of moves at once, as `Backend.parallelMoveGo` orders them, with `t5` breaking
cycles and `t6` carrying moves between words of the frame, after dropping the moves of a spot to
itself. It refuses moves with a repeated destination or that name a scratch register. -/
def parallelMove (moves : List (Move Spot)) : Except String (List Instr) :=
  let moves := moves.filter fun move => !move.src.reads move.dst
  if !allDistinct (moves.map (·.dst)) then .error "select: two moves write one location"
  else if moves.any (fun move => move.dst.isScratch ||
      match move.src with | .loc spot => spot.isScratch | .imm _ => false) then
    .error "select: a move names a scratch register"
  else movesCode <$> parallelMoveGo (.reg scratch0) (2 * moves.length + 1) moves

/-! ## The context of selection -/

/-- What every pattern of one function needs to know. This is data computed once per function. -/
structure SelCtx where
  /-- the function's name, for messages -/
  name : String
  /-- the frame -/
  frame : Frame

/-- The spot of a Lin location: its register, or its spill slot in the frame. -/
def SelCtx.spot (ctx : SelCtx) : Loc Reg → Spot
  | .reg r => .reg r
  | .stack n => .slot (ctx.frame.spillOffset n)

/-- The source of a Lin operand. -/
def SelCtx.src (ctx : SelCtx) : Lin.Operand (Loc Reg) → Src
  | .loc l => .loc (ctx.spot l)
  | .imm value => .imm value

/-- A refusal that names the function. -/
def SelCtx.refuse {α : Type} (ctx : SelCtx) (what : String) : Except String α :=
  .error s!"select: function {ctx.name}: {what}"

/-! ## Patterns -/

/-- The register operation of a Lin binary operation that is one machine instruction. -/
def regOpOf : BinOp → Option RegOp
  | .add => some .add | .sub => some .sub | .mul => some .mul | .band => some .and
  | .bor => some .or | .bxor => some .xor | .shl => some .sll | .shr => some .srl
  | .ult => some .sltu
  | _ => none

/-- The immediate that adds the constant `rhs` for `op`, when there is one: the constant itself
for an addition and its negation for a subtraction, when `addi` can take it. -/
def addImmOf (op : BinOp) (rhs : Src) : Option Int :=
  match op, rhs with
  | .add, .imm value => if wordOf value < 2048 then some (wordOf value) else none
  | .sub, .imm value => if wordOf value ≤ 2048 then some (-(wordOf value : Int)) else none
  | _, _ => none

/-- The machine instructions of `target := lhs op rhs` with both operands in registers. -/
def binOpCode (op : BinOp) (target lhs rhs : Reg) : List Instr :=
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
    | .eq => [.reg .xor scratch0 lhs rhs, .imm .sltiu target scratch0 1]
    | .ne => [.reg .xor scratch0 lhs rhs, .reg .sltu target .zero scratch0]
    | .ule => [.reg .sltu target rhs lhs, .imm .xori target target 1]
    | _ => [.reg .sltu target lhs rhs]

/-- The pattern of a binary operation: the operands into registers, the operation into the
result register, and the result to the destination. An addition or subtraction of a small
constant takes `addi`. -/
def selectBin (dst : Spot) (op : BinOp) (lhs rhs : Src) : List Instr :=
  let lhsIn := toReg scratch0 lhs
  let target := resultReg dst
  match addImmOf op rhs with
  | some imm => lhsIn.code ++ [.imm .addi target lhsIn.reg imm] ++ finish dst
  | none =>
    let rhsIn := toReg scratch1 rhs
    lhsIn.code ++ rhsIn.code ++ binOpCode op target lhsIn.reg rhsIn.reg ++ finish dst

/-- The branch of a Lin comparison of two registers to a label. -/
def branchOf (cmp : Lin.Cmp) (lhs rhs : Reg) (l : Nat) : Instr :=
  match cmp with
  | .eq => .branch .eq lhs rhs l
  | .ne => .branch .ne lhs rhs l
  | .ult => .branch .ltu lhs rhs l
  | .uge => .branch .geu lhs rhs l
  | .ugt => .branch .ltu rhs lhs l
  | .ule => .branch .geu rhs lhs l

/-- The moves that place call arguments: the first eight in the argument registers, in order. -/
def regArgMoves (args : List Src) : List (Move Spot) :=
  (argRegs.zip args).map fun (r, src) => { dst := .reg r, src }

/-- Store the call arguments after the eighth to the outgoing argument words at the bottom of the
frame. Every source is read before any argument register is written. -/
def stackArgCode (args : List Src) : List Instr :=
  ((args.drop argRegs.length).zipIdx).flatMap fun (src, i) => moveTo (.slot (8 * i)) src

/-- The pattern of a call: the stack arguments, the register arguments as one parallel move, the
call, and the results from `a0` and `a1` as another. -/
def selectCall (ctx : SelCtx) (sym : String) (args : List Src) (dsts : List Spot) :
    Except String (List Instr) := do
  if dsts.length > resultRegs.length then
    ctx.refuse s!"a call of {sym} with {dsts.length} result words"
  if !allDistinct dsts then ctx.refuse s!"a call of {sym} that names a result location twice"
  let argCode ← parallelMove (regArgMoves args)
  let resultCode ← parallelMove ((dsts.zip resultRegs).map fun (dst, r) => { dst, src := .loc (.reg r) })
  return stackArgCode args ++ argCode ++ [.call sym] ++ resultCode

/-- The pattern of a system call, whose number must be a constant that the machine model supports
with as many arguments as the call passes. The registers of `saveOrder` other than the
destination are kept in their save slots, the arguments move to `a0` and on as one parallel move,
the generic number goes to `a7`, and after the `ecall` the result goes to `t5` while the saved
registers come back. -/
def selectSyscall (ctx : SelCtx) (args : List Src) (dst : Spot) : Except String (List Instr) := do
  let number ← match args.head? with
    | some (.imm number) =>
      match Backend.genericNumber number, linuxSyscallArity number with
      | some native, some arity =>
        if arity = args.length - 1 then pure native
        else ctx.refuse s!"system call {number} with {args.length - 1} arguments"
      | _, _ => ctx.refuse s!"system call {number}, which the machine model does not support"
    | _ => ctx.refuse "a system call whose number is not a constant"
  let kept : List Reg := saveOrder.filter fun r => dst != .reg r
  let saveSlot (r : Reg) : Nat := ctx.frame.saveOffset (saveOrder.idxOf r)
  let argCode ← parallelMove ((syscallArgRegs.zip (args.drop 1)).map fun (r, src) =>
    { dst := .reg r, src })
  return kept.flatMap (fun r => storeSlot r (saveSlot r)) ++ argCode ++ movImm .a7 number ++
    [.ecall, .imm .addi scratch0 .a0 0] ++ kept.flatMap (fun r => loadSlot r (saveSlot r)) ++
    moveTo dst (.loc (.reg scratch0))

/-- The epilogue: restore the saved registers, release the frame, restore the frame record and
return. -/
def epilogue (frame : Frame) : List Instr :=
  frame.savedRegs.zipIdx.flatMap (fun (r, i) => loadSlot r (frame.bodyBytes + 8 * i)) ++
    moveSp false (frame.bodyBytes + 8 * frame.savedRegs.length) ++
    [.load .w8 .s0 .sp 0, .load .w8 .ra .sp 8, .imm .addi .sp .sp 16, .ret]

/-- The pattern of a return: the result words to `a0` and `a1` as one parallel move, then the
epilogue. -/
def selectRet (ctx : SelCtx) (vals : List Src) : Except String (List Instr) := do
  if vals.length > resultRegs.length then ctx.refuse s!"a return of {vals.length} words"
  let code ← parallelMove ((resultRegs.zip vals).map fun (r, src) => { dst := .reg r, src })
  return code ++ epilogue ctx.frame

/-- The pattern of one Lin instruction. -/
def selectInstr (ctx : SelCtx) : Lin.Instr (Loc Reg) → Except String (List Instr)
  | .mov dst src => .ok (moveTo (ctx.spot dst) (ctx.src src))
  | .bin dst op lhs rhs => .ok (selectBin (ctx.spot dst) op (ctx.src lhs) (ctx.src rhs))
  | .frameAddr dst offset =>
    let dst := ctx.spot dst
    let total : Nat := ctx.frame.dataOffset + offset
    let target := resultReg dst
    .ok ((if total < 2048 then [.imm .addi target .sp total]
      else movImm scratch1 total ++ [.reg .add target .sp scratch1]) ++ finish dst)
  | .load dst width addr offset =>
    let dst := ctx.spot dst
    let addrIn := toReg scratch0 (ctx.src addr)
    let at_ := addressFor addrIn.reg offset
    .ok (addrIn.code ++ at_.code ++ [.load width (resultReg dst) at_.base at_.offset] ++ finish dst)
  | .store width addr offset src =>
    let srcIn := toReg scratch1 (ctx.src src)
    let addrIn := toReg scratch0 (ctx.src addr)
    let at_ := addressFor addrIn.reg offset
    .ok (srcIn.code ++ addrIn.code ++ at_.code ++ [.store width srcIn.reg at_.base at_.offset])
  | .call sym args dsts => selectCall ctx sym (args.map ctx.src) (dsts.map ctx.spot)
  | .syscall args dst => selectSyscall ctx (args.map ctx.src) (ctx.spot dst)
  | .label l => .ok [.label l]
  | .jmp l => .ok [.j l]
  | .jnz cond l =>
    match ctx.src cond with
    | .imm value => .ok (if wordOf value = 0 then [] else [.j l])
    | src => let condIn := toReg scratch0 src; .ok (condIn.code ++ [.branch .ne condIn.reg .zero l])
  | .jcmp cmp lhs rhs l =>
    let lhsIn := toReg scratch0 (ctx.src lhs)
    let rhsIn := toReg scratch1 (ctx.src rhs)
    .ok (lhsIn.code ++ rhsIn.code ++ [branchOf cmp lhsIn.reg rhsIn.reg l])
  | .ret vals => selectRet ctx (vals.map ctx.src)
  | .tick _ => .ok []

/-! ## Functions -/

/-- The sources the parameter words arrive in under the convention: the first eight in the
argument registers, the rest in the caller's outgoing argument words above the frame record. -/
def paramSources (frame : Frame) (count : Nat) : List Src :=
  (List.range count).map fun i =>
    if h : i < argRegs.length then .loc (.reg argRegs[i])
    else .loc (.slot (frame.incomingOffset (i - argRegs.length)))

/-- The prologue: push the frame record and point `s0` above it, reserve the frame, save the
callee-saved registers the function writes at its top, and move the parameter words to their Lin
locations at once. -/
def prologue (ctx : SelCtx) (params : List Spot) : Except String (List Instr) := do
  if !allDistinct params then ctx.refuse "a parameter location named twice"
  let moves : List (Move Spot) := (params.zip (paramSources ctx.frame params.length)).map
    fun (dst, src) => { dst, src }
  let paramCode ← parallelMove moves
  let frame := ctx.frame
  return [.imm .addi .sp .sp (-16), .store .w8 .s0 .sp 0, .store .w8 .ra .sp 8,
      .imm .addi .s0 .sp 16] ++
    moveSp true (frame.bodyBytes + 8 * frame.savedRegs.length) ++
    frame.savedRegs.zipIdx.flatMap (fun (r, i) => storeSlot r (frame.bodyBytes + 8 * i)) ++
    paramCode

/-- Whether a location is one selection accepts: a register that allocation may assign, or a
spill slot of the frame. -/
def locOk (fn : Lin.Fn (Loc Reg)) : Loc Reg → Bool
  | .reg r => allocatable.contains r
  | .stack n => n < fn.stackSlots

/-- Select a Lin function: check its locations, lay out its frame, and emit its prologue and the
pattern of each instruction. -/
def select (fn : Lin.Fn (Loc Reg)) : Except String (List Instr) := do
  let frame := Frame.ofFn fn
  let ctx : SelCtx := { name := fn.name, frame }
  if let some loc := (Backend.locsOf fn).find? (!locOk fn ·) then
    ctx.refuse s!"the location {repr loc}, which is reserved or outside the spill slots"
  if fn.results > resultRegs.length then
    ctx.refuse s!"{fn.results} result words, where at most two return in registers"
  let prologueCode ← prologue ctx (fn.params.map ctx.spot)
  let bodyCode ← fn.code.mapM (selectInstr ctx)
  return prologueCode ++ bodyCode.flatten

end Millipede.RV64
