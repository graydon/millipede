module

public import Millipede.Backend.Frame
public import Millipede.Backend.Regs
public import Millipede.Backend.ParallelMove
public import Millipede.Backend.Pipeline
public import Millipede.Backend.LinuxSyscall

/-!
# The patterns a selector for a load-store machine shares

The parts of selection that AArch64 and RISC-V write alike, over what a target supplies as a
`SelKit`: its convention, its moves between spots, the code that saves and restores a register in
a frame slot, and the code of its frame record, call and system call. A Lin location becomes a
spot, a register or a word of the frame at an offset from the stack pointer. Calls, system calls,
returns and the function's entry move several words at once with `parallelMoveGo`, breaking each
cycle of moves with the first scratch register. The target writes the patterns of the other
instructions itself.
-/

@[expose] public section

namespace Millipede.Backend

open Millipede.Lin (Loc)

/-- Where a word lives while the selected code runs: a register, or the word of the frame at an
offset from the stack pointer. -/
inductive Spot (R : Type) where
  | reg (r : R)
  | slot (offset : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- An immediate as a 64-bit word. -/
def wordOf (value : Nat) : Nat := value % 2 ^ 64

/-- A source brought into a register: the code that loads it and the register that then holds
it. This is data. -/
structure InReg (R I : Type) where
  /-- the code that loads the source -/
  code : List I
  /-- the register that holds the source after the code -/
  reg : R

/-- What a selector for a load-store machine with a frame record supplies to the shared patterns.
This is data, one value per target. -/
structure SelKit (R I : Type) where
  /-- the convention: argument, result, scratch and allocatable registers -/
  conv : RegConv R
  /-- the scratch register that holds a result bound for memory and breaks cycles of moves -/
  scratch0 : R
  /-- the registers a system call pattern keeps in the save slots, in slot order -/
  saveOrder : List R
  /-- the registers of a system call's arguments, in order -/
  syscallArgRegs : List R
  /-- the code that moves a word from a source to a spot -/
  moveTo : Spot R → Src (Spot R) → List I
  /-- the code that stores a register to, or loads it from, the frame word at an offset -/
  storeSlot : R → Nat → List I
  loadSlot : R → Nat → List I
  /-- the code that moves the stack pointer down, when the flag holds, or up by a byte count -/
  moveSp : Bool → Nat → List I
  /-- the call of a symbol -/
  call : String → I
  /-- the code that pushes the frame record and sets the frame pointer, and the code that pops
  it and returns -/
  pushRecord : List I
  popRecord : List I
  /-- the code that puts a system call's native number in place, traps, and moves the result to
  `scratch0` -/
  trap : Nat → List I

/-- What every pattern of one function needs to know. This is data computed once per function. -/
structure SelCtx (R : Type) where
  /-- the function's name, for messages -/
  name : String
  /-- the frame -/
  frame : Frame R

namespace SelCtx

variable {R : Type}

/-- The spot of a Lin location: its register, or its spill slot in the frame. -/
def spot (ctx : SelCtx R) : Loc R → Spot R
  | .reg r => .reg r
  | .stack n => .slot (ctx.frame.spillOffset n)

/-- The source of a Lin operand. -/
def src (ctx : SelCtx R) : Lin.Operand (Loc R) → Src (Spot R)
  | .loc l => .loc (ctx.spot l)
  | .imm value => .imm value

/-- A refusal that names the function. -/
def refuse {α : Type} (ctx : SelCtx R) (what : String) : Except String α :=
  .error s!"select: function {ctx.name}: {what}"

end SelCtx

namespace SelKit

variable {R I : Type} [DecidableEq R] (kit : SelKit R I)

/-- The register a pattern computes a result in: the destination's register, or `scratch0` when
the destination is in memory. -/
def resultReg : Spot R → R
  | .reg r => r
  | .slot _ => kit.scratch0

/-- Store the result held in `resultReg dst` to the destination, the last step of a pattern. -/
def finish (dst : Spot R) : List I := kit.moveTo dst (.loc (.reg (kit.resultReg dst)))

/-- The machine code of a sequence of moves. -/
def movesCode (moves : List (Move (Spot R))) : List I :=
  moves.flatMap fun move => kit.moveTo move.dst move.src

/-- Whether a spot is one of the scratch registers. -/
def isScratch : Spot R → Bool
  | .reg r => kit.conv.scratch.contains r
  | .slot _ => false

/-- Make a set of moves at once, as `parallelMoveGo` orders them, after dropping the moves of a
spot to itself. It refuses moves with a repeated destination or that name a scratch register. -/
def parallelMove (moves : List (Move (Spot R))) : Except String (List I) :=
  let moves := moves.filter fun move => !move.src.reads move.dst
  if !allDistinct (moves.map (·.dst)) then .error "select: two moves write one location"
  else if moves.any (fun move => kit.isScratch move.dst ||
      match move.src with | .loc spot => kit.isScratch spot | .imm _ => false) then
    .error "select: a move names a scratch register"
  else kit.movesCode <$> parallelMoveGo (.reg kit.scratch0) (2 * moves.length + 1) moves

/-- The pattern of a call: the arguments past the argument registers to the outgoing argument
words at the bottom of the frame, read before any argument register is written, the register
arguments as one parallel move, the call, and the results as another. -/
def selectCall (ctx : SelCtx R) (sym : String) (args : List (Src (Spot R))) (dsts : List (Spot R)) :
    Except String (List I) := do
  if dsts.length > kit.conv.results.length then
    ctx.refuse s!"a call of {sym} with {dsts.length} result words"
  if !allDistinct dsts then ctx.refuse s!"a call of {sym} that names a result location twice"
  let argCode ← kit.parallelMove ((kit.conv.args.zip args).map fun (r, src) => { dst := .reg r, src })
  let resultCode ← kit.parallelMove
    ((dsts.zip kit.conv.results).map fun (dst, r) => { dst, src := .loc (.reg r) })
  let stackArgCode := ((args.drop kit.conv.args.length).zipIdx).flatMap fun (src, i) =>
    kit.moveTo (.slot (8 * i)) src
  return stackArgCode ++ argCode ++ [kit.call sym] ++ resultCode

/-- The pattern of a system call, whose number must be a constant that the machine model supports
with as many arguments as the call passes. The registers of `saveOrder` other than the
destination are kept in their save slots, the arguments move to their registers as one parallel
move, and after the trap the result goes to the destination while the saved registers come
back. -/
def selectSyscall (ctx : SelCtx R) (args : List (Src (Spot R))) (dst : Spot R) :
    Except String (List I) := do
  let number ← match args.head? with
    | some (.imm number) =>
      match genericNumber number, linuxSyscallArity number with
      | some native, some arity =>
        if arity = args.length - 1 then pure native
        else ctx.refuse s!"system call {number} with {args.length - 1} arguments"
      | _, _ => ctx.refuse s!"system call {number}, which the machine model does not support"
    | _ => ctx.refuse "a system call whose number is not a constant"
  let kept : List R := kit.saveOrder.filter fun r => dst != .reg r
  let saveSlot (r : R) : Nat := ctx.frame.saveOffset (kit.saveOrder.idxOf r)
  let argCode ← kit.parallelMove ((kit.syscallArgRegs.zip (args.drop 1)).map fun (r, src) =>
    { dst := .reg r, src })
  return kept.flatMap (fun r => kit.storeSlot r (saveSlot r)) ++ argCode ++ kit.trap number ++
    kept.flatMap (fun r => kit.loadSlot r (saveSlot r)) ++ kit.moveTo dst (.loc (.reg kit.scratch0))

/-- The epilogue: restore the saved registers, release the frame, pop the frame record and
return. -/
def epilogue (frame : Frame R) : List I :=
  frame.savedRegs.zipIdx.flatMap (fun (r, i) => kit.loadSlot r (frame.bodyBytes + 8 * i)) ++
    kit.moveSp false (frame.bodyBytes + 8 * frame.savedRegs.length) ++ kit.popRecord

/-- The pattern of a return: the result words to the result registers as one parallel move, then
the epilogue. -/
def selectRet (ctx : SelCtx R) (vals : List (Src (Spot R))) : Except String (List I) := do
  if vals.length > kit.conv.results.length then ctx.refuse s!"a return of {vals.length} words"
  let code ← kit.parallelMove ((kit.conv.results.zip vals).map fun (r, src) => { dst := .reg r, src })
  return code ++ kit.epilogue ctx.frame

/-- The sources the parameter words arrive in: the first in the argument registers, the rest in
the caller's outgoing argument words above the frame record. -/
def paramSources (frame : Frame R) (count : Nat) : List (Src (Spot R)) :=
  (List.range count).map fun i =>
    if h : i < kit.conv.args.length then .loc (.reg kit.conv.args[i])
    else .loc (.slot (frame.incomingOffset (i - kit.conv.args.length)))

/-- The prologue: push the frame record, reserve the frame, save the callee-saved registers the
function writes at its top, and move the parameter words to their Lin locations at once. -/
def prologue (ctx : SelCtx R) (params : List (Spot R)) : Except String (List I) := do
  if !allDistinct params then ctx.refuse "a parameter location named twice"
  let moves : List (Move (Spot R)) := (params.zip (kit.paramSources ctx.frame params.length)).map
    fun (dst, src) => { dst, src }
  let paramCode ← kit.parallelMove moves
  let frame := ctx.frame
  return kit.pushRecord ++ kit.moveSp true (frame.bodyBytes + 8 * frame.savedRegs.length) ++
    frame.savedRegs.zipIdx.flatMap (fun (r, i) => kit.storeSlot r (frame.bodyBytes + 8 * i)) ++
    paramCode

/-- Whether a location is one selection accepts: a register that allocation may assign, or a
spill slot of the frame. -/
def locOk (fn : Lin.Fn (Loc R)) : Loc R → Bool
  | .reg r => kit.conv.allocatable.contains r
  | .stack n => n < fn.stackSlots

/-- Select a Lin function with the target's pattern of one instruction: check its locations and
its result words, and emit its prologue and the pattern of each instruction. -/
def select [Repr R] (frame : Frame R) (selectInstr : SelCtx R → Lin.Instr (Loc R) → Except String (List I))
    (fn : Lin.Fn (Loc R)) : Except String (List I) := do
  let ctx : SelCtx R := { name := fn.name, frame }
  if let some loc := (locsOf fn).find? (!kit.locOk fn ·) then
    ctx.refuse s!"the location {repr loc}, which is reserved or outside the spill slots"
  if fn.results > kit.conv.results.length then
    ctx.refuse s!"{fn.results} result words, where at most two return in registers"
  let prologueCode ← kit.prologue ctx (fn.params.map ctx.spot)
  let bodyCode ← fn.code.mapM (selectInstr ctx)
  return prologueCode ++ bodyCode.flatten

end SelKit

end Millipede.Backend
