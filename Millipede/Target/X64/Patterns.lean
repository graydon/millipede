module

public import Millipede.Target.X64.Frame
public import Millipede.Target.X64.SelLive
public import Millipede.Target.X64.Syscall

/-!
# Instruction selection for x86-64

`select` translates one Lin function after register allocation into x86-64 instructions. It
lays out the frame with `Frame.ofFn`, emits the prologue, and then gives each Lin instruction a
machine sequence from a fixed set of patterns. It refuses a function with a message that names
the construct when the function falls outside the patterns, such as a location that register
allocation may not assign or a call with more than two result words.

A Lin location becomes a spot, which is a register or a word of the frame addressed from `rsp`.
A pattern computes in the register of its destination when it can, and otherwise in the scratch
register `r11`, with `r10` holding a second operand that is not in a register. A division needs
`rax` and `rdx` and a shift by a register needs `rcx`, so their patterns save those registers
and give them back when they are live after the instruction. Calls, system calls, returns and the function's entry move several words at
once, and `parallelMove` orders such a set of moves so that no source is overwritten before it is
read, breaking each cycle of moves with a scratch register.
-/

@[expose] public section

namespace Millipede.X64

open Millipede.Lin (Loc)
open Millipede.Flat (BinOp Width)

/-- Where a word lives while the selected code runs: a register, or a word of memory. -/
inductive Spot where
  | reg (r : Reg)
  | mem (m : Mem)
  deriving DecidableEq, Repr, Inhabited

/-- A source of a word: a spot, or an immediate taken modulo `2^64`. -/
abbrev Src := Lin.Operand Spot

/-- One move of a word from a source to a spot. This is data. -/
structure Move where
  /-- the spot written -/
  dst : Spot
  /-- the word read -/
  src : Src
  deriving DecidableEq, Repr, Inhabited

/-- An immediate as a 64-bit word. -/
def wordOf (value : Nat) : Nat := value % 2 ^ 64

/-- The 32-bit immediate that an ALU instruction sign-extends to the word `value`, when there is
one. -/
def imm32Of (value : Nat) : Option Int :=
  let word := wordOf value
  if word < 2 ^ 31 then some word
  else if 2 ^ 64 - 2 ^ 31 ≤ word then some (word - 2 ^ 64)
  else none

/-- Move a word from `src` to `dst`. A move from memory to memory or of an immediate to memory
goes through `scratch`, and a move of a spot to itself is no code. -/
def moveTo (scratch : Reg) (dst : Spot) (src : Src) : List Instr :=
  match dst, src with
  | .reg d, .loc (.reg s) => if d = s then [] else [.movRR d s]
  | .reg d, .loc (.mem m) => [.load64 d m]
  | .reg d, .imm value => [.movRI d (wordOf value)]
  | .mem m, .loc (.reg s) => [.store64 m s]
  | .mem m, .loc (.mem m') => if m = m' then [] else [.load64 scratch m', .store64 m scratch]
  | .mem m, .imm value => [.movRI scratch (wordOf value), .store64 m scratch]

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
  | src => { code := moveTo scratch (.reg scratch) src, reg := scratch }

/-- The second operand of an ALU instruction: a register or a sign-extended 32-bit immediate. -/
inductive AluSrc where
  | reg (r : Reg)
  | imm (value : Int)

/-- An ALU operand prepared from a source: the code that loads it and the operand. This is
data. -/
structure AluIn where
  /-- the code that loads the operand -/
  code : List Instr
  /-- the operand -/
  operand : AluSrc

/-- Prepare the second operand of an ALU instruction, loading it into `scratch` when it is in
memory or an immediate too wide for 32 bits. -/
def toAluSrc (scratch : Reg) (src : Src) : AluIn :=
  match src with
  | .imm value =>
    match imm32Of value with
    | some imm => { code := [], operand := .imm imm }
    | none => { code := [.movRI scratch (wordOf value)], operand := .reg scratch }
  | _ => let inReg := toReg scratch src; { code := inReg.code, operand := .reg inReg.reg }

/-- The ALU instruction `op dst, operand`. -/
def aluInstr (op : AluOp) (dst : Reg) : AluSrc → Instr
  | .reg r => .aluRR op dst r
  | .imm value => .aluRI op dst value

/-- Whether a source reads a spot. -/
def Src.reads (spot : Spot) : Src → Bool
  | .loc s => s == spot
  | .imm _ => false

/-- The registers that the frame and the selector own, which no Lin location may name. -/
def reservedRegs : List Reg := [.rsp, .rbp, .r10, .r11]

/-- Whether a spot is the register `r`. -/
def Spot.isReg (r : Reg) : Spot → Bool
  | .reg r' => r' == r
  | .mem _ => false

/-! ## Parallel moves -/

/-- Replace each read of `old` by a read of `new`. -/
def Move.redirect (old new : Spot) (move : Move) : Move :=
  if move.src.reads old then { move with src := .loc new } else move

/-- A move none of whose other moves reads its destination, and the other moves. This is
data. -/
structure Picked where
  /-- the move that can be made now -/
  move : Move
  /-- the moves still to make -/
  rest : List Move

/-- Find a move whose destination no move reads, which can therefore be made first. -/
def pickFree (moves : List Move) : Option Picked :=
  (moves.find? fun move => moves.all fun other => !other.src.reads move.dst).map fun move =>
    { move, rest := moves.filter (·.dst != move.dst) }

/-- Order a set of moves whose destinations are distinct into a sequence that reads every source
before it is overwritten. While some move's destination is read by no other move, it is made
next. When none is, the remaining moves form cycles, and the destination of one of them is
copied to `temp` and read from there; that copy is refused when a pending move still reads
`temp`, which cannot happen because each cycle unwinds completely before the next is broken.
`fuel` bounds the rounds, and two per move suffice. -/
def parallelMoveGo (temp : Reg) : Nat → List Move → Except String (List Move)
  | _, [] => .ok []
  | 0, _ => .error "select: a parallel move did not finish"
  | fuel + 1, moves =>
    match pickFree moves with
    | some picked => (picked.move :: ·) <$> parallelMoveGo temp fuel picked.rest
    | none =>
      match moves with
      | [] => .ok []
      | move :: _ =>
        if moves.any (·.src.reads (.reg temp)) then .error "select: a parallel move reads its temporary"
        else ({ dst := .reg temp, src := .loc move.dst } :: ·) <$>
          parallelMoveGo temp fuel (moves.map (Move.redirect move.dst (.reg temp)))

/-- The machine code of a sequence of moves, each through `scratch` when it needs it. -/
def movesCode (scratch : Reg) (moves : List Move) : List Instr :=
  moves.flatMap fun move => moveTo scratch move.dst move.src

/-- Whether the elements of a list are distinct. -/
def allDistinct {α : Type} [BEq α] : List α → Bool
  | [] => true
  | a :: rest => !rest.contains a && allDistinct rest

/-- Make a set of moves at once, as `parallelMoveGo` does, after dropping the moves of a spot to
itself. It refuses moves with a repeated destination or that name `temp` or `scratch`, and when
`temp` is `scratch` it refuses a destination in memory, because a move from memory to memory
would then overwrite the word that breaks a cycle. -/
def parallelMove (temp scratch : Reg) (moves : List Move) : Except String (List Instr) :=
  let moves := moves.filter fun move => !move.src.reads move.dst
  let namesScratch (move : Move) : Bool :=
    move.dst.isReg temp || move.dst.isReg scratch ||
      move.src.reads (.reg temp) || move.src.reads (.reg scratch)
  if !allDistinct (moves.map (·.dst)) then .error "select: two moves write one location"
  else if moves.any namesScratch then .error "select: a move names a scratch register"
  else if temp == scratch && moves.any (fun move => !move.dst.isReg temp && match move.dst with
      | .mem _ => true | .reg _ => false) then
    .error "select: a move to memory needs a second scratch register"
  else movesCode scratch <$> parallelMoveGo temp (2 * moves.length + 1) moves

/-! ## The context of selection -/

/-- What every pattern of one function needs to know. This is data computed once per function. -/
structure SelCtx where
  /-- the function's name, for messages -/
  name : String
  /-- the frame -/
  frame : Frame
  /-- the function's liveness, checked, which says which borrowed registers a pattern must give
  back -/
  live : LiveInfo
  /-- the first label number that the Lin code does not use, from which patterns take their own
  labels -/
  freshBase : Nat

/-- The spot of a Lin location: its register, or its spill slot in the frame. -/
def SelCtx.spot (ctx : SelCtx) : Loc Reg → Spot
  | .reg r => .reg r
  | .stack n => .mem (ctx.frame.spillMem n)

/-- The source of a Lin operand. -/
def SelCtx.src (ctx : SelCtx) : Lin.Operand (Loc Reg) → Src
  | .loc l => .loc (ctx.spot l)
  | .imm value => .imm value

/-- Whether a pattern at `pc` that writes `dst` must give back register `r`: `r` is live after the
instruction and is not its destination. -/
def SelCtx.keeps (ctx : SelCtx) (pc : Nat) (dst : Spot) (r : Reg) : Bool :=
  ctx.live.regLiveAfter pc r && !dst.isReg r

/-- The memory operand of the save slot of a register in `saveOrder`. -/
def SelCtx.saveMem (ctx : SelCtx) (r : Reg) : Mem :=
  ctx.frame.saveMem (saveOrder.idxOf r)

/-- A refusal that names the function. -/
def SelCtx.refuse {α : Type} (ctx : SelCtx) (what : String) : Except String α :=
  .error s!"select: function {ctx.name}: {what}"

/-! ## Patterns -/

/-- Store the result held in `r11` to the destination, which is the last step of a pattern that
computes in the scratch register. -/
def finish (dst : Spot) : List Instr := moveTo .r11 dst (.loc (.reg .r11))

/-- The ALU operation of a Lin binary operation that has one. -/
def aluOpOf : BinOp → Option AluOp
  | .add => some .add | .sub => some .sub | .band => some .and | .bor => some .or
  | .bxor => some .xor
  | _ => none

/-- The condition code of a Lin comparison operation that has one. -/
def condOfBinOp : BinOp → Option Cond
  | .eq => some .e | .ne => some .ne | .ult => some .b | .ule => some .be
  | _ => none

/-- The condition code of a Lin comparison. -/
def condOfCmp : Lin.Cmp → Cond
  | .eq => .e | .ne => .ne | .ult => .b | .ule => .be | .ugt => .a | .uge => .ae

/-- `dst := lhs op rhs` for an ALU operation. When `dst` is a register that `rhs` does not read,
the result is computed in place, and otherwise in `r11`. -/
def selectAlu (op : AluOp) (dst : Spot) (lhs rhs : Src) : List Instr :=
  let target : Reg := match dst with
    | .reg d => if rhs.reads (.reg d) then .r11 else d
    | .mem _ => .r11
  let rhsIn := toAluSrc .r10 rhs
  moveTo .r11 (.reg target) lhs ++ rhsIn.code ++ [aluInstr op target rhsIn.operand] ++
    moveTo .r11 dst (.loc (.reg target))

/-- `dst := lhs * rhs`, low 64 bits, computed in `r11`. -/
def selectMul (dst : Spot) (lhs rhs : Src) : List Instr :=
  let rhsIn := toReg .r10 rhs
  moveTo .r11 (.reg .r11) lhs ++ rhsIn.code ++ [.imulRR .r11 rhsIn.reg] ++ finish dst

/-- `dst := lhs cmp rhs` as 0 or 1: compare, then set the low byte of `r11` from the flags. -/
def selectSetcc (cond : Cond) (dst : Spot) (lhs rhs : Src) : List Instr :=
  let lhsIn := toReg .r11 lhs
  let rhsIn := toAluSrc .r10 rhs
  lhsIn.code ++ rhsIn.code ++ [aluInstr .cmp lhsIn.reg rhsIn.operand, .setcc cond .r11] ++
    finish dst

/-- `dst := lhs shift rhs`. A shift by an immediate takes the count modulo 64. A shift by a
register count needs the count in `cl`, so `rcx` is kept in `r10` meanwhile when `keepRcx` says
it is needed afterwards. -/
def selectShift (keepRcx : Bool) (op : ShiftOp) (dst : Spot) (lhs rhs : Src) : List Instr :=
  match rhs with
  | .imm count => moveTo .r11 (.reg .r11) lhs ++ [.shiftI op .r11 (count % 64)] ++ finish dst
  | _ =>
    moveTo .r11 (.reg .r11) lhs ++ (if keepRcx then [.movRR .r10 .rcx] else []) ++
      moveTo .r11 (.reg .rcx) rhs ++ [.shiftCL op .r11] ++
      (if keepRcx then [.movRR .rcx .r10] else []) ++ finish dst

/-- `dst := lhs / rhs` or `lhs % rhs`, unsigned, giving 0 when the divisor is 0 as Lin does.
The divisor goes to `r11` and the dividend to `rax`, and each of `rax` and `rdx` that is live
after the instruction is kept in its save slot meanwhile. When the divisor is 0 the division is
jumped over, and `r11` already holds the result. -/
def selectDiv (ctx : SelCtx) (pc : Nat) (remainder : Bool) (dst : Spot) (lhs rhs : Src) :
    List Instr :=
  let kept : List Reg := [Reg.rax, .rdx].filter (ctx.keeps pc dst)
  let label : Nat := ctx.freshBase + pc
  moveTo .r11 (.reg .r11) rhs ++ kept.map (fun r => .store64 (ctx.saveMem r) r) ++
    moveTo .r11 (.reg .rax) lhs ++
    [.testRR .r11 .r11, .jcc .e label, .div .r11,
      .movRR .r11 (if remainder then .rdx else .rax), .label label] ++
    kept.map (fun r => .load64 r (ctx.saveMem r)) ++ finish dst

/-- The pattern of a binary operation at `pc`. -/
def selectBin (ctx : SelCtx) (pc : Nat) (dst : Spot) (op : BinOp) (lhs rhs : Src) :
    List Instr :=
  match op with
  | .add | .sub | .band | .bor | .bxor =>
    selectAlu ((aluOpOf op).getD .add) dst lhs rhs
  | .mul => selectMul dst lhs rhs
  | .udiv => selectDiv ctx pc false dst lhs rhs
  | .urem => selectDiv ctx pc true dst lhs rhs
  | .shl => selectShift (ctx.keeps pc dst .rcx) .shl dst lhs rhs
  | .shr => selectShift (ctx.keeps pc dst .rcx) .shr dst lhs rhs
  | .eq | .ne | .ult | .ule => selectSetcc ((condOfBinOp op).getD .e) dst lhs rhs

/-- The displacement of a memory operand from a Lin offset, which must be below `2^31` so that the
machine's sign-extended displacement adds the same number. -/
def SelCtx.disp (ctx : SelCtx) (offset : Nat) : Except String Int :=
  if offset < 2 ^ 31 then .ok offset else ctx.refuse s!"an offset of {offset} bytes"

/-- The zero-extending load of a width into a register. -/
def loadInstr (width : Width) (dst : Reg) (src : Mem) : Instr :=
  match width with
  | .w1 => .load8 dst src | .w2 => .load16 dst src | .w4 => .load32 dst src
  | .w8 => .load64 dst src

/-- The store of the low bytes of a register at a width. -/
def storeInstr (width : Width) (dst : Mem) (src : Reg) : Instr :=
  match width with
  | .w1 => .store8 dst src | .w2 => .store16 dst src | .w4 => .store32 dst src
  | .w8 => .store64 dst src

/-- The register a pattern computes a result in: the destination's register, or `r11` when the
destination is in memory. -/
def resultReg : Spot → Reg
  | .reg r => r
  | .mem _ => .r11

/-- The moves that place call arguments: the first six in the argument registers, in order. -/
def regArgMoves (args : List Src) : List Move :=
  (argRegs.zip args).map fun (r, src) => { dst := .reg r, src }

/-- Store the call arguments after the sixth to the outgoing argument words, through `r11`. Every
source is read before any argument register is written. -/
def stackArgCode (args : List Src) : List Instr :=
  ((args.drop argRegs.length).zipIdx).flatMap fun (src, i) =>
    moveTo .r11 (.mem (Frame.outgoingMem i)) src

/-- The pattern of a call: the stack arguments, the register arguments as one parallel move, the
call, and the results from `rax` and `rdx` as another. It refuses results that name one location
twice, whose words a parallel move cannot both place. -/
def selectCall (ctx : SelCtx) (sym : String) (args : List Src) (dsts : List Spot) :
    Except String (List Instr) := do
  if dsts.length > resultRegs.length then
    ctx.refuse s!"a call of {sym} with {dsts.length} result words"
  if !allDistinct dsts then ctx.refuse s!"a call of {sym} that names a result location twice"
  let argCode ← parallelMove .r10 .r11 (regArgMoves args)
  let resultCode ← parallelMove .r10 .r11
    ((dsts.zip resultRegs).map fun (dst, r) => { dst, src := .loc (.reg r) })
  return stackArgCode args ++ argCode ++ [.call sym] ++ resultCode

/-- The registers a system call pattern overwrites and must give back: those of `saveOrder` that
are live after the instruction, except the destination. -/
def syscallKept (ctx : SelCtx) (pc : Nat) (dst : Spot) : List Reg :=
  saveOrder.filter (ctx.keeps pc dst)

/-- The pattern of a system call, whose number must be a constant that the machine model supports
with as many arguments as the call passes. The registers it overwrites are stored to their save slots, the
fifth argument goes to `r10` before the rest move as one parallel move, and after the `syscall`
the result goes to `r11` while the saved registers come back. -/
def selectSyscall (ctx : SelCtx) (pc : Nat) (args : List Src) (dst : Spot) :
    Except String (List Instr) := do
  match args.head? with
  | some (.imm number) =>
    if linuxSyscallArity number ≠ some (args.length - 1) then
      ctx.refuse s!"system call {number} with {args.length - 1} arguments, which the machine \
        model does not support"
  | _ => ctx.refuse "a system call whose number is not a constant"
  let kept := syscallKept ctx pc dst
  let r10Code : List Instr := match args[4]? with
    | some src => moveTo .r11 (.reg .r10) src
    | none => []
  let moves : List Move := ((syscallRegs.zip args).filter fun (r, _) => r != .r10).map
    fun (r, src) => { dst := .reg r, src }
  let argCode ← parallelMove .r11 .r11 moves
  return kept.map (fun r => .store64 (ctx.saveMem r) r) ++ r10Code ++ argCode ++
    [.syscall, .movRR .r11 .rax] ++ kept.map (fun r => .load64 r (ctx.saveMem r)) ++ finish dst

/-- The epilogue: release the frame, restore the saved registers and `rbp`, and return. -/
def epilogue (frame : Frame) : List Instr :=
  (if frame.bodyBytes = 0 then [] else [.aluRI .add .rsp frame.bodyBytes]) ++
    frame.savedRegs.reverse.map .pop ++ [.pop .rbp, .ret]

/-- The pattern of a return: the result words to `rax` and `rdx` as one parallel move, then the
epilogue. -/
def selectRet (ctx : SelCtx) (vals : List Src) : Except String (List Instr) := do
  if vals.length > resultRegs.length then
    ctx.refuse s!"a return of {vals.length} words"
  let code ← parallelMove .r10 .r11
    ((resultRegs.zip vals).map fun (r, src) => { dst := .reg r, src })
  return code ++ epilogue ctx.frame

/-- The pattern of the Lin instruction at index `pc`. -/
def selectInstr (ctx : SelCtx) (pc : Nat) : Lin.Instr (Loc Reg) → Except String (List Instr)
  | .mov dst src => .ok (moveTo .r11 (ctx.spot dst) (ctx.src src))
  | .bin dst op lhs rhs => .ok (selectBin ctx pc (ctx.spot dst) op (ctx.src lhs) (ctx.src rhs))
  | .frameAddr dst offset => do
    let disp ← ctx.disp (ctx.frame.dataOffset + offset)
    let dst := ctx.spot dst
    return [.lea (resultReg dst) { base := .rsp, disp }] ++ moveTo .r11 dst (.loc (.reg (resultReg dst)))
  | .load dst width addr offset => do
    let disp ← ctx.disp offset
    let dst := ctx.spot dst
    let addrIn := toReg .r11 (ctx.src addr)
    return addrIn.code ++ [loadInstr width (resultReg dst) { base := addrIn.reg, disp }] ++
      moveTo .r11 dst (.loc (.reg (resultReg dst)))
  | .store width addr offset src => do
    let disp ← ctx.disp offset
    let addrIn := toReg .r11 (ctx.src addr)
    let srcIn := toReg .r10 (ctx.src src)
    return addrIn.code ++ srcIn.code ++ [storeInstr width { base := addrIn.reg, disp } srcIn.reg]
  | .call sym args dsts => selectCall ctx sym (args.map ctx.src) (dsts.map ctx.spot)
  | .syscall args dst => selectSyscall ctx pc (args.map ctx.src) (ctx.spot dst)
  | .label l => .ok [.label l]
  | .jmp l => .ok [.jmp l]
  | .jnz cond l =>
    match ctx.src cond with
    | .imm value => .ok (if wordOf value = 0 then [] else [.jmp l])
    | src => let condIn := toReg .r11 src; .ok (condIn.code ++ [.testRR condIn.reg condIn.reg, .jcc .ne l])
  | .jcmp cmp lhs rhs l =>
    let lhsIn := toReg .r11 (ctx.src lhs)
    let rhsIn := toAluSrc .r10 (ctx.src rhs)
    .ok (lhsIn.code ++ rhsIn.code ++ [aluInstr .cmp lhsIn.reg rhsIn.operand, .jcc (condOfCmp cmp) l])
  | .ret vals => selectRet ctx (vals.map ctx.src)
  | .tick _ => .ok []

/-- Select every instruction of a code list whose first instruction has index `pc`. The pattern
of the instruction at `pc` may use the label `ctx.freshBase + pc` for its own jumps. -/
def selectCode (ctx : SelCtx) : Nat → List (Lin.Instr (Loc Reg)) → Except String (List Instr)
  | _, [] => .ok []
  | pc, instr :: rest => do
    let code ← selectInstr ctx pc instr
    let restCode ← selectCode ctx (pc + 1) rest
    return code ++ restCode

/-! ## Functions -/

/-- The labels a Lin instruction defines or jumps to. -/
def instrLabels : Lin.Instr (Loc Reg) → List Nat
  | .label l | .jmp l | .jnz _ l | .jcmp _ _ _ l => [l]
  | _ => []

/-- The sources the parameter words arrive in under the C convention: the first six in the
argument registers, the rest in the caller's outgoing argument words above the return address. -/
def paramSources (frame : Frame) (count : Nat) : List Src :=
  (List.range count).map fun i =>
    if h : i < argRegs.length then .loc (.reg argRegs[i]) else .loc (.mem (frame.incomingMem (i - argRegs.length)))

/-- The prologue: keep the frame-pointer chain, push the callee-saved registers the function
writes, reserve the frame, and move the parameter words to their Lin locations at once. It
refuses parameters that name one location twice, whose words a parallel move cannot all place,
and parameter words on the stack beyond the reach of a 32-bit displacement from `rsp`. -/
def prologue (ctx : SelCtx) (params : List Spot) : Except String (List Instr) := do
  if !allDistinct params then ctx.refuse "a parameter location named twice"
  if ctx.frame.stackBytes + 8 * params.length ≥ 2 ^ 31 then
    ctx.refuse s!"{params.length} parameter words, whose stack words are out of reach"
  let moves : List Move := (params.zip (paramSources ctx.frame params.length)).map
    fun (dst, src) => { dst, src }
  let paramCode ← parallelMove .r10 .r11 moves
  return [.push .rbp, .movRR .rbp .rsp] ++ ctx.frame.savedRegs.map .push ++
    (if ctx.frame.bodyBytes = 0 then [] else [.aluRI .sub .rsp ctx.frame.bodyBytes]) ++ paramCode

/-- Whether a location is one selection accepts: a register that allocation may assign, or a
spill slot of the frame. -/
def locOk (fn : Lin.Fn (Loc Reg)) : Loc Reg → Bool
  | .reg r => !reservedRegs.contains r
  | .stack n => n < fn.stackSlots

/-- The selection context of a Lin function: its frame, its liveness, and the first label its
code does not use. -/
def SelCtx.ofFn (fn : Lin.Fn (Loc Reg)) : SelCtx :=
  { name := fn.name, frame := Frame.ofFn fn, live := liveInfo fn,
    freshBase := (fn.code.flatMap instrLabels).foldr max 0 + 1 }

/-- Select a Lin function: check its locations and its liveness, lay out its frame, and emit its
prologue and the pattern of each instruction. -/
def select (fn : Lin.Fn (Loc Reg)) : Except String (List Instr) := do
  let frame := Frame.ofFn fn
  let ctx := SelCtx.ofFn fn
  if let some loc := (usedLocsOf fn).find? (!locOk fn ·) then
    ctx.refuse s!"the location {repr loc}, which is reserved or outside the spill slots"
  if fn.results > resultRegs.length then
    ctx.refuse s!"{fn.results} result words, where at most two return in registers"
  if frame.stackBytes ≥ 2 ^ 31 then
    ctx.refuse s!"a frame of {frame.stackBytes} bytes"
  if let some fault := ctx.live.check fn.params then
    ctx.refuse fault
  let prologueCode ← prologue ctx (fn.params.map ctx.spot)
  let bodyCode ← selectCode ctx 0 fn.code
  return prologueCode ++ bodyCode

end Millipede.X64
