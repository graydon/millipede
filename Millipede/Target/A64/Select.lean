module

public import Millipede.Target.A64.Frame
public import Millipede.Target.A64.Syscall
public import Millipede.Backend.ParallelMove
public import Millipede.Backend.Pipeline

/-!
# Instruction selection for AArch64

`select` translates one Lin function after register allocation into AArch64 instructions. It lays
out the frame with `Frame.ofFn`, emits the prologue, and then gives each Lin instruction a
machine sequence from a fixed set of patterns. It refuses a function with a message that names
the construct when the function falls outside the patterns, such as a location that register
allocation may not assign, a call with more than two result words, or a frame whose words lie
beyond the reach of a load's offset from `sp`.

A Lin location becomes a spot, which is a register or a word of the frame at an offset from
`sp`. A pattern brings its operands into registers, the scratch registers `x16` and `x17` for
those that are not in one, computes in the register of its destination or in `x16`, and stores a
result whose destination is in memory. Calls, system calls, returns and the function's entry
move several words at once with `Backend.parallelMoveGo`, breaking each cycle of moves with
`x16`. A constant is built in a register with `movz` and up to three `movk`.

Every word of the frame is a multiple of eight bytes from `sp`, and `sp` is a multiple of 16, so
every access through `sp` is aligned. The stack pointer moves in steps of at most 4080 bytes, the
largest multiple of 16 that `add` and `sub` take as an immediate.
-/

@[expose] public section

namespace Millipede.A64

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
def scratch0 : Reg := .x16

/-- The second scratch register, which holds a second operand and carries a move between two
words of the frame. -/
def scratch1 : Reg := .x17

/-- An immediate as a 64-bit word. -/
def wordOf (value : Nat) : Nat := value % 2 ^ 64

/-- The 16 bits of a word at shift `shift`. -/
def chunk (value shift : Nat) : Nat := value / 2 ^ (16 * shift) % 2 ^ 16

/-- Build a constant in a register: `movz` with its low 16 bits, then `movk` for each other
16 bits that are not zero. -/
def movImm (dst : Reg) (value : Nat) : List Instr :=
  let word := wordOf value
  .movz dst (chunk word 0) 0 ::
    ([1, 2, 3].filter (chunk word · != 0)).map fun shift => .movk dst (chunk word shift) shift

/-- Move `sp` by `bytes`, down when `down` holds, in steps of at most 4080 bytes. -/
def moveSp (down : Bool) (bytes : Nat) : List Instr :=
  let step : Nat → Instr := fun amount => if down then .subImm .sp .sp amount else .addImm .sp .sp amount
  (List.replicate (bytes / 4080) (step 4080)) ++ (if bytes % 4080 = 0 then [] else [step (bytes % 4080)])

/-- Move a word from `src` to `dst`. A move from memory to memory or of an immediate to memory
goes through `x17`, and a move of a spot to itself is no code. -/
def moveTo (dst : Spot) (src : Src) : List Instr :=
  match dst, src with
  | .reg d, .loc (.reg s) => if d = s then [] else [.addImm d s 0]
  | .reg d, .loc (.slot offset) => [.ldr .w8 d .sp offset]
  | .reg d, .imm value => movImm d value
  | .slot offset, .loc (.reg s) => [.str .w8 s .sp offset]
  | .slot offset, .loc (.slot from_) =>
    if offset = from_ then [] else [.ldr .w8 scratch1 .sp from_, .str .w8 scratch1 .sp offset]
  | .slot offset, .imm value => movImm scratch1 value ++ [.str .w8 scratch1 .sp offset]

/-- A source brought into a register: the code that loads it and the register that then holds
it. This is data. -/
structure InReg where
  /-- the code that loads the source -/
  code : List Instr
  /-- the register that holds the source after the code -/
  reg : Reg

/-- Bring a source into a register: a register source stays where it is, and any other source is
loaded into `scratch`. -/
def toReg (scratch : Reg) : Src → InReg
  | .loc (.reg r) => { code := [], reg := r }
  | src => { code := moveTo (.reg scratch) src, reg := scratch }

/-- The register a pattern computes a result in: the destination's register, or `x16` when the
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
  | .reg r => r == scratch0 || r == scratch1
  | .slot _ => false

/-- Make a set of moves at once, as `Backend.parallelMoveGo` orders them, with `x16` breaking
cycles and `x17` carrying moves between words of the frame, after dropping the moves of a spot to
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

/-- The register operation of a Lin binary operation that has one. -/
def regOpOf : BinOp → Option RegOp
  | .add => some .add | .sub => some .sub | .mul => some .mul | .udiv => some .udiv
  | .band => some .and | .bor => some .orr | .bxor => some .eor | .shl => some .lslv
  | .shr => some .lsrv
  | _ => none

/-- The condition of a Lin comparison operation that has one. -/
def condOfBinOp : BinOp → Option Cond
  | .eq => some .eq | .ne => some .ne | .ult => some .lo | .ule => some .ls
  | _ => none

/-- The condition of a Lin comparison. -/
def condOfCmp : Lin.Cmp → Cond
  | .eq => .eq | .ne => .ne | .ult => .lo | .ule => .ls | .ugt => .hi | .uge => .hs

/-- Compare a register with a source, with the immediate form when the source is a small
constant. -/
def compare (lhs : Reg) (rhs : Src) : List Instr :=
  match rhs with
  | .imm value => if wordOf value < 4096 then [.cmpImm lhs (wordOf value)]
    else movImm scratch1 value ++ [.cmp lhs scratch1]
  | _ => let rhsIn := toReg scratch1 rhs; rhsIn.code ++ [.cmp lhs rhsIn.reg]

/-- `dst := lhs op rhs` for a register operation. An addition or subtraction of a small constant
takes the immediate form. -/
def selectRegOp (op : RegOp) (dst : Spot) (lhs rhs : Src) : List Instr :=
  let lhsIn := toReg scratch0 lhs
  let target := resultReg dst
  let small : Option Nat := match rhs with
    | .imm value => if wordOf value < 4096 then some (wordOf value) else none
    | _ => none
  match op, small with
  | .add, some imm => lhsIn.code ++ [.addImm target lhsIn.reg imm] ++ finish dst
  | .sub, some imm => lhsIn.code ++ [.subImm target lhsIn.reg imm] ++ finish dst
  | _, _ =>
    let rhsIn := toReg scratch1 rhs
    lhsIn.code ++ rhsIn.code ++ [.reg op target lhsIn.reg rhsIn.reg] ++ finish dst

/-- `dst := lhs % rhs`, unsigned, giving 0 when the divisor is 0 as Lin does. The quotient goes to
`x30`, which the frame record saves, the remainder is `lhs - quotient * rhs`, and a divisor of 0
multiplies it by 0. -/
def selectRem (dst : Spot) (lhs rhs : Src) : List Instr :=
  moveTo (.reg scratch0) lhs ++ moveTo (.reg scratch1) rhs ++
    [.reg .udiv .x30 scratch0 scratch1, .msub scratch0 .x30 scratch1 scratch0,
     .cmpImm scratch1 0, .cset .x30 .ne, .reg .mul (resultReg dst) scratch0 .x30] ++ finish dst

/-- `dst := lhs cmp rhs` as 0 or 1: compare, then set the result from the flags. -/
def selectCset (cond : Cond) (dst : Spot) (lhs rhs : Src) : List Instr :=
  let lhsIn := toReg scratch0 lhs
  lhsIn.code ++ compare lhsIn.reg rhs ++ [.cset (resultReg dst) cond] ++ finish dst

/-- The pattern of a binary operation. -/
def selectBin (dst : Spot) (op : BinOp) (lhs rhs : Src) : List Instr :=
  match regOpOf op, condOfBinOp op with
  | some regOp, _ => selectRegOp regOp dst lhs rhs
  | none, some cond => selectCset cond dst lhs rhs
  | none, none => selectRem dst lhs rhs

/-- An address `base + offset` for an access of `width` bytes: the base register and an offset
the load or store can encode, with the code that computes the base when the offset cannot be
encoded. This is data. -/
structure Addressed where
  /-- the code that computes the base -/
  code : List Instr
  /-- the base register -/
  base : Reg
  /-- the offset from the base -/
  offset : Nat

/-- Address `base + offset` for an access of `width` bytes, computing `base + offset` into `x16`
when the scaled offset field cannot hold the offset. -/
def addressFor (width : Width) (base : Reg) (offset : Nat) : Addressed :=
  if offset % width.bytes = 0 ∧ offset / width.bytes < 4096 then { code := [], base, offset }
  else if offset < 4096 then { code := [.addImm scratch0 base offset], base := scratch0, offset := 0 }
  else { code := movImm scratch0 offset ++ [.reg .add scratch0 base scratch0], base := scratch0,
         offset := 0 }

/-- The moves that place call arguments: the first eight in the argument registers, in order. -/
def regArgMoves (args : List Src) : List (Move Spot) :=
  (argRegs.zip args).map fun (r, src) => { dst := .reg r, src }

/-- Store the call arguments after the eighth to the outgoing argument words at the bottom of the
frame, through `x17`. Every source is read before any argument register is written. -/
def stackArgCode (args : List Src) : List Instr :=
  ((args.drop argRegs.length).zipIdx).flatMap fun (src, i) => moveTo (.slot (8 * i)) src

/-- The pattern of a call: the stack arguments, the register arguments as one parallel move, the
call, and the results from `x0` and `x1` as another. -/
def selectCall (ctx : SelCtx) (sym : String) (args : List Src) (dsts : List Spot) :
    Except String (List Instr) := do
  if dsts.length > resultRegs.length then
    ctx.refuse s!"a call of {sym} with {dsts.length} result words"
  if !allDistinct dsts then ctx.refuse s!"a call of {sym} that names a result location twice"
  let argCode ← parallelMove (regArgMoves args)
  let resultCode ← parallelMove ((dsts.zip resultRegs).map fun (dst, r) => { dst, src := .loc (.reg r) })
  return stackArgCode args ++ argCode ++ [.bl sym] ++ resultCode

/-- The pattern of a system call, whose number must be a constant that the machine model supports
with as many arguments as the call passes. The registers of `saveOrder` other than the
destination are kept in their save slots, the arguments move to `x0` and on as one parallel move,
the AArch64 number goes to `x8`, and after the `svc` the result goes to `x16` while the saved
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
  return kept.map (fun r => .str .w8 r .sp (saveSlot r)) ++ argCode ++ movImm .x8 number ++
    [.svc, .addImm scratch0 .x0 0] ++ kept.map (fun r => .ldr .w8 r .sp (saveSlot r)) ++
    moveTo dst (.loc (.reg scratch0))

/-- The epilogue: restore the saved registers, release the frame, restore the frame record and
return. -/
def epilogue (frame : Frame) : List Instr :=
  frame.savedRegs.zipIdx.map (fun (r, i) => .ldr .w8 r .sp (frame.bodyBytes + 8 * i)) ++
    moveSp false (frame.bodyBytes + 8 * frame.savedRegs.length) ++
    [.ldr .w8 .x29 .sp 0, .ldr .w8 .x30 .sp 8, .addImm .sp .sp 16, .ret]

/-- The pattern of a return: the result words to `x0` and `x1` as one parallel move, then the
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
    .ok ((if total < 4096 then [.addImm target .sp total]
      else movImm scratch1 total ++ [.addImm target .sp 0, .reg .add target target scratch1]) ++
      finish dst)
  | .load dst width addr offset =>
    let dst := ctx.spot dst
    let addrIn := toReg scratch0 (ctx.src addr)
    let at_ := addressFor width addrIn.reg offset
    .ok (addrIn.code ++ at_.code ++ [.ldr width (resultReg dst) at_.base at_.offset] ++ finish dst)
  | .store width addr offset src =>
    let addrIn := toReg scratch0 (ctx.src addr)
    let at_ := addressFor width addrIn.reg offset
    let srcIn := toReg scratch1 (ctx.src src)
    .ok (addrIn.code ++ at_.code ++ srcIn.code ++ [.str width srcIn.reg at_.base at_.offset])
  | .call sym args dsts => selectCall ctx sym (args.map ctx.src) (dsts.map ctx.spot)
  | .syscall args dst => selectSyscall ctx (args.map ctx.src) (ctx.spot dst)
  | .label l => .ok [.label l]
  | .jmp l => .ok [.b l]
  | .jnz cond l =>
    match ctx.src cond with
    | .imm value => .ok (if wordOf value = 0 then [] else [.b l])
    | src => let condIn := toReg scratch0 src; .ok (condIn.code ++ [.cmpImm condIn.reg 0, .bcond .ne l])
  | .jcmp cmp lhs rhs l =>
    let lhsIn := toReg scratch0 (ctx.src lhs)
    .ok (lhsIn.code ++ compare lhsIn.reg (ctx.src rhs) ++ [.bcond (condOfCmp cmp) l])
  | .ret vals => selectRet ctx (vals.map ctx.src)
  | .tick _ => .ok []

/-! ## Functions -/

/-- The sources the parameter words arrive in under AAPCS64: the first eight in the argument
registers, the rest in the caller's outgoing argument words above the frame record. -/
def paramSources (frame : Frame) (count : Nat) : List Src :=
  (List.range count).map fun i =>
    if h : i < argRegs.length then .loc (.reg argRegs[i])
    else .loc (.slot (frame.incomingOffset (i - argRegs.length)))

/-- The prologue: push the frame record and point `x29` at it, reserve the frame, save the
callee-saved registers the function writes at its top, and move the parameter words to their Lin
locations at once. -/
def prologue (ctx : SelCtx) (params : List Spot) : Except String (List Instr) := do
  if !allDistinct params then ctx.refuse "a parameter location named twice"
  let moves : List (Move Spot) := (params.zip (paramSources ctx.frame params.length)).map
    fun (dst, src) => { dst, src }
  let paramCode ← parallelMove moves
  let frame := ctx.frame
  return [.subImm .sp .sp 16, .str .w8 .x29 .sp 0, .str .w8 .x30 .sp 8, .addImm .x29 .sp 0] ++
    moveSp true (frame.bodyBytes + 8 * frame.savedRegs.length) ++
    frame.savedRegs.zipIdx.map (fun (r, i) => .str .w8 r .sp (frame.bodyBytes + 8 * i)) ++
    paramCode

/-- Whether a location is one selection accepts: a register that allocation may assign, or a
spill slot of the frame. -/
def locOk (fn : Lin.Fn (Loc Reg)) : Loc Reg → Bool
  | .reg r => allocatable.contains r
  | .stack n => n < fn.stackSlots

/-- The largest offset from `sp` that a load or store of a word of the frame can encode. -/
def frameReach : Nat := 8 * 4095

/-- Select a Lin function: check its locations, lay out its frame, and emit its prologue and the
pattern of each instruction. -/
def select (fn : Lin.Fn (Loc Reg)) : Except String (List Instr) := do
  let frame := Frame.ofFn fn
  let ctx : SelCtx := { name := fn.name, frame }
  if let some loc := (Backend.locsOf fn).find? (!locOk fn ·) then
    ctx.refuse s!"the location {repr loc}, which is reserved or outside the spill slots"
  if fn.results > resultRegs.length then
    ctx.refuse s!"{fn.results} result words, where at most two return in registers"
  if frame.stackBytes + 8 * fn.params.length > frameReach then
    ctx.refuse s!"a frame of {frame.stackBytes} bytes, whose words are out of reach of sp"
  let prologueCode ← prologue ctx (fn.params.map ctx.spot)
  let bodyCode ← fn.code.mapM (selectInstr ctx)
  return prologueCode ++ bodyCode.flatten

end Millipede.A64
