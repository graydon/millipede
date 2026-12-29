module

public import Millipede.Backend.Frame
public import Millipede.Backend.Regs
public import Millipede.Backend.ParallelMove
public import Millipede.Backend.Pipeline
public import Millipede.Backend.SelLive

/-!
# Instruction selection, written once

`SelKit.select` translates one Lin function after register allocation into a target's
instructions: the prologue of the frame `Frame.layout` lays out, then a machine sequence for each
Lin instruction from a fixed set of patterns. A target supplies its pieces as a `SelKit`, and the
moves, calls, system calls, returns, labels and jumps are written here once for every target. A
Lin location becomes a spot, a register or a frame word at an offset from the stack pointer.

Several words move at once with `parallelMoveGo`, breaking each cycle with a temporary register.
A pattern that borrows a register gives it back only when liveness says it is needed after the
instruction, because a machine is stuck on reading an undefined register, such as a caller-saved
register after a call. A pattern that needs labels of its own takes `freshBase` plus the index of
its Lin instruction, a label the Lin code does not use.
-/

namespace Millipede.Backend

open Millipede.Lin (Loc)
open Millipede.Flat (BinOp Width)

/-- Where a word lives while the selected code runs: a register, or a frame word at an offset. -/
public inductive Spot (R : Type) where
  | reg (r : R)
  | slot (offset : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- An immediate as a word of `wordBits` bits. -/
@[expose]
public def wordOf (value : Nat) (wordBits : Nat := 64) : Nat :=
  value % 2 ^ wordBits

/-- A source brought into a register: the code that loads it and the register. This is data. -/
public structure InReg (R I : Type) where
  /-- the code that loads the source -/
  code : List I
  /-- the register that holds the source after the code -/
  reg : R

/-- Whether a spot is the register `r`. -/
@[expose]
public def Spot.isReg {R : Type} [DecidableEq R] (r : R) : Spot R → Bool
  | .reg r' => r' == r
  | .slot _ => false

/-- What every pattern of one function needs to know. This is data computed once per function. -/
public structure SelCtx (R : Type) where
  /-- the function's name, for messages -/
  name : String
  /-- the frame -/
  frame : Frame R
  /-- the number liveness gives each register -/
  regNum : R → Nat
  /-- the function's checked liveness, which says what borrowed registers to give back -/
  live : LiveInfo
  /-- the first label the Lin code does not use, from which patterns take their own -/
  freshBase : Nat
  /-- whether the function's result goes through a hidden pointer, which decides the registers its
  parameter words arrive in -/
  hiddenResult : Bool := false
  /-- the symbols the function calls at a signature whose result goes through a hidden pointer -/
  hiddenCalls : List String := []

namespace SelCtx

variable {R : Type}

/-- The spot of a Lin location: its register, or its spill slot in the frame. -/
@[expose]
public def spot (ctx : SelCtx R) : Loc R → Spot R
  | .reg r => .reg r
  | .stack n => .slot (ctx.frame.spillOffset n)

/-- The source of a Lin operand. -/
@[expose]
public def src (ctx : SelCtx R) : Lin.Operand (Loc R) → Src (Spot R)
  | .loc l => .loc (ctx.spot l)
  | .imm value => .imm value

/-- Whether a pattern at `pc` that writes `dst` must give back register `r`: `r` is live after the
instruction and is not its destination. -/
@[expose]
public def keeps [DecidableEq R] (ctx : SelCtx R) (pc : Nat) (dst : Spot R) (r : R) : Bool :=
  ctx.live.liveAfterAt pc (ctx.regNum r) && !dst.isReg r

/-- A refusal that names the function. -/
@[expose]
public def refuse {α : Type} (ctx : SelCtx R) (what : String) : Except String α :=
  .error s!"select: function {ctx.name}: {what}"

end SelCtx

/-- What a target supplies to move words between spots. This is data, one value per target. -/
public structure MoveKit (R I : Type) where
  /-- the convention: argument, result, scratch and allocatable registers -/
  conv : RegConv R
  /-- the register `moveTo` goes through for a move into a frame word -/
  moveScratch : R
  /-- the code that moves a word from a source to a spot -/
  moveTo : Spot R → Src (Spot R) → List I

namespace MoveKit

variable {R I : Type} [DecidableEq R] (kit : MoveKit R I)

/-- The machine code of a sequence of moves. -/
@[expose]
public def movesCode (moves : List (Move (Spot R))) : List I :=
  moves.flatMap fun move => kit.moveTo move.dst move.src

/-- Whether a spot is one of the scratch registers. -/
@[expose]
public def isScratch : Spot R → Bool
  | .reg r => kit.conv.scratch.contains r
  | .slot _ => false

/-- Make a set of moves at once, as `parallelMoveGo` orders them with `temp` breaking cycles,
after dropping the moves of a spot to itself. It refuses moves with a repeated destination or that
name a scratch register, and when `temp` is `moveScratch` it refuses a destination in memory,
because a move into a frame word would then overwrite the word that breaks a cycle. -/
@[expose]
public def parallelMove (temp : R) (moves : List (Move (Spot R))) : Except String (List I) :=
  let moves := moves.filter fun move => !move.src.reads move.dst
  if !allDistinct (moves.map (·.dst)) then .error "select: two moves write one location"
  else
    if
        moves.any
          (fun move =>
            kit.isScratch move.dst ||
              match move.src with
              | .loc spot => kit.isScratch spot
              | .imm _ => false) then
      .error "select: a move names a scratch register"
    else
      if
          temp == kit.moveScratch &&
            moves.any
              (fun move =>
                match move.dst with
                | .slot _ => true
                | .reg _ => false) then
        .error "select: a move to memory needs a second scratch register"
      else kit.movesCode <$> parallelMoveGo (.reg temp) (2 * moves.length + 1) moves

end MoveKit

/-- The moves of sources to registers, in order, as far as both lists go. -/
@[expose]
public def regMoves {R : Type} (regs : List R) (srcs : List (Src (Spot R))) :
    List (Move (Spot R)) :=
  (regs.zip srcs).map fun (r, src) => { dst := .reg r, src }

/-- What a target supplies to selection: its moves, convention and frame, its scratch registers,
and the code of each piece of a pattern. This is data, one value per target. -/
public structure SelKit (R I : Type) extends MoveKit R I where
  /-- the number liveness gives each register, below `regCount` -/
  regNum : R → Nat
  /-- a bound on the register numbers -/
  regCount : Nat
  /-- what the frame layout needs to know -/
  frameConv : FrameConv R
  /-- a refusal of a frame the target cannot address, given the number of parameter words -/
  frameCheck : Frame R → Nat → Option String
  /-- the register that breaks cycles of parallel moves -/
  temp : R
  /-- the register a pattern computes a result bound for memory in -/
  resultScratch : R
  /-- the registers a pattern may keep in save slots, in slot order -/
  saveOrder : List R
  /-- the pattern of a binary operation at an index -/
  bin : SelCtx R → Nat → Spot R → BinOp → Src (Spot R) → Src (Spot R) → List I
  /-- the pattern that puts the address of the frame word at an offset in a spot -/
  frameAddr : SelCtx R → Spot R → Nat → Except String (List I)
  /-- the pattern of a load of a width from an address and offset -/
  load : SelCtx R → Spot R → Width → Src (Spot R) → Nat → Except String (List I)
  /-- the pattern of a store of a width to an address and offset -/
  store : SelCtx R → Width → Src (Spot R) → Nat → Src (Spot R) → Except String (List I)
  /-- the pattern of a load of a width from `base + index * 2^scale + offset`, which a target
  without such addressing refuses -/
  loadIdx :
    SelCtx R → Spot R → Width → Src (Spot R) → Src (Spot R) → Nat → Nat → Except String (List I) :=
    fun ctx _ _ _ _ _ _ => .error s!"select: function {ctx.name}: an indexed load"
  /-- the pattern of a store of a width to `base + index * 2^scale + offset` -/
  storeIdx :
    SelCtx R →
      Width → Src (Spot R) → Src (Spot R) → Nat → Nat → Src (Spot R) → Except String (List I) :=
    fun ctx _ _ _ _ _ _ => .error s!"select: function {ctx.name}: an indexed store"
  /-- the pattern of a jump to a label when a source that is not an immediate is nonzero -/
  jnz : Src (Spot R) → Nat → List I
  /-- the pattern of a jump to a label when a comparison holds -/
  jcmp : Lin.Cmp → Src (Spot R) → Src (Spot R) → Nat → List I
  /-- a label -/
  label : Nat → I
  /-- a jump to a label -/
  jmp : Nat → I
  /-- the call of a symbol -/
  call : String → I
  /-- the code that puts a system call's number and arguments where the trap reads them -/
  syscallSetup : SelCtx R → List (Src (Spot R)) → Except String (List I)
  /-- the trap of a system call -/
  trap : I
  /-- the code that moves a system call result to `resultScratch` -/
  trapPost : List I
  /-- the head of the prologue: save the frame record and the callee-saved registers the function
  writes, and reserve the frame -/
  enter : Frame R → List I
  /-- the epilogue but its return: restore what `enter` saved and release the frame -/
  leave : Frame R → List I
  /-- the return -/
  ret : I
  /-- the word width in bits -/
  wordBits : Nat := 64

namespace SelKit

variable {R I : Type} [DecidableEq R] (kit : SelKit R I)

/-- The register a pattern computes in: the destination's, or `resultScratch` for one in memory. -/
@[expose]
public def resultReg : Spot R → R
  | .reg r => r
  | .slot _ => kit.resultScratch

/-- Store the result held in `resultReg dst` to the destination, the last step of a pattern. -/
@[expose]
public def finish (dst : Spot R) : List I :=
  kit.moveTo dst (.loc (.reg (kit.resultReg dst)))

/-- Store the call arguments past the argument registers `regs` to the outgoing argument words at
the bottom of the frame. Every source is read before any argument register is written. -/
@[expose]
public def stackArgCode (regs : List R) (args : List (Src (Spot R))) : List I :=
  ((args.drop regs.length).zipIdx).flatMap fun (src, i) =>
    kit.moveTo (.slot (kit.frameConv.wordBytes * i)) src

/-- The pattern of a call: the stack arguments, the register arguments as one parallel move, the
call, and the results as another. It refuses results that name one location twice, whose words a
parallel move cannot both place. -/
@[expose]
public def selectCall (ctx : SelCtx R) (sym : String) (args : List (Src (Spot R)))
    (dsts : List (Spot R)) : Except String (List I) := do
  if dsts.length > kit.conv.results.length then
    ctx.refuse s!"a call of {sym} with {dsts.length} result words"
  if !allDistinct dsts then
    ctx.refuse s!"a call of {sym} that names a result location twice"
  let argCode ← kit.parallelMove kit.temp (regMoves kit.conv.args args)
  let resultCode ←
    kit.parallelMove kit.temp
        ((dsts.zip kit.conv.results).map fun (dst, r) => { dst, src := .loc (.reg r) })
  return kit.stackArgCode kit.conv.args args ++ argCode ++ [kit.call sym] ++ resultCode

/-- The pattern of a call of a function whose result goes through a hidden pointer, on a target
whose convention passes that pointer otherwise or does not return it: the argument words past the
registers `regs` stored to the stack, the others moved at once to those registers, and the call.
The caller does not read the pointer back, because it addresses the result in its own frame, so
the pattern refuses a destination that is live after the call. -/
@[expose]
public def selectCallHidden (ctx : SelCtx R) (pc : Nat) (regs : List R) (sym : String)
    (args : List (Src (Spot R))) (dsts : List (Loc R)) : Except String (List I) := do
  if dsts.any fun dst => ctx.live.liveAfterAt pc (Backend.locIndex kit.regNum kit.regCount dst) then
    ctx.refuse s!"a call of {sym} whose hidden result pointer is read after it"
  let argCode ← kit.parallelMove kit.temp (regMoves regs args)
  return kit.stackArgCode regs args ++ argCode ++ [kit.call sym]

/-- The pattern of a call: a call of a function whose result goes through a hidden pointer as the
convention's `hiddenArgs` says, when it says so, and otherwise an ordinary call. -/
@[expose]
public def selectCallAt (ctx : SelCtx R) (pc : Nat) (sym : String) (args : List (Src (Spot R)))
    (dsts : List (Loc R)) : Except String (List I) :=
  match kit.conv.hiddenArgs with
  | some regs =>
    if ctx.hiddenCalls.contains sym then kit.selectCallHidden ctx pc regs sym args dsts
    else kit.selectCall ctx sym args (dsts.map ctx.spot)
  | none => kit.selectCall ctx sym args (dsts.map ctx.spot)

/-- The registers a system call pattern overwrites and must give back: those of `saveOrder` that
are live after the instruction, except the destination. -/
@[expose]
public def syscallKept (ctx : SelCtx R) (pc : Nat) (dst : Spot R) : List R :=
  kit.saveOrder.filter (ctx.keeps pc dst)

/-- The offset of the save slot of a register of `saveOrder`. -/
@[expose]
public def saveOffset (ctx : SelCtx R) (r : R) : Nat :=
  ctx.frame.saveOffset (kit.saveOrder.idxOf r)

/-- The pattern of a system call. The registers it overwrites that are live after it go to their
save slots, the number and arguments go where the trap reads them, and after the trap the result
goes to the destination while the saved registers come back. -/
@[expose]
public def selectSyscall (ctx : SelCtx R) (pc : Nat) (args : List (Src (Spot R))) (dst : Spot R) :
    Except String (List I) := do
  let kept := kit.syscallKept ctx pc dst
  let setup ← kit.syscallSetup ctx args
  return kept.flatMap (fun r => kit.moveTo (.slot (kit.saveOffset ctx r)) (.loc (.reg r))) ++
      setup ++
      [kit.trap] ++
      kit.trapPost ++
      kept.flatMap (fun r => kit.moveTo (.reg r) (.loc (.slot (kit.saveOffset ctx r)))) ++
      kit.moveTo dst (.loc (.reg kit.resultScratch))

/-- A return: the results to the result registers as one parallel move, then the epilogue. -/
@[expose]
public def selectRet (ctx : SelCtx R) (vals : List (Src (Spot R))) : Except String (List I) := do
  if vals.length > kit.conv.results.length then
    ctx.refuse s!"a return of {vals.length} words"
  let code ← kit.parallelMove kit.temp (regMoves kit.conv.results vals)
  return code ++ kit.leave ctx.frame ++ [kit.ret]

/-- The pattern of the Lin instruction at index `pc`. -/
@[expose]
public def selectInstr (ctx : SelCtx R) (pc : Nat) : Lin.Instr (Loc R) → Except String (List I)
  | .mov dst src => .ok (kit.moveTo (ctx.spot dst) (ctx.src src))
  | .bin dst op lhs rhs => .ok (kit.bin ctx pc (ctx.spot dst) op (ctx.src lhs) (ctx.src rhs))
  | .frameAddr dst offset => kit.frameAddr ctx (ctx.spot dst) (ctx.frame.dataOffset + offset)
  | .load dst width addr offset => kit.load ctx (ctx.spot dst) width (ctx.src addr) offset
  | .store width addr offset src => kit.store ctx width (ctx.src addr) offset (ctx.src src)
  | .loadIdx dst width base index scale offset =>
    kit.loadIdx ctx (ctx.spot dst) width (ctx.src base) (ctx.src index) scale offset
  | .storeIdx width base index scale offset src =>
    kit.storeIdx ctx width (ctx.src base) (ctx.src index) scale offset (ctx.src src)
  | .call sym args dsts _ => kit.selectCallAt ctx pc sym (args.map ctx.src) dsts
  | .syscall args dst => kit.selectSyscall ctx pc (args.map ctx.src) (ctx.spot dst)
  | .label l => .ok [kit.label l]
  | .jmp l => .ok [kit.jmp l]
  | .jnz cond l =>
    match ctx.src cond with
    | .imm value => .ok (if wordOf value kit.wordBits = 0 then [] else [kit.jmp l])
    | src => .ok (kit.jnz src l)
  | .jcmp cmp lhs rhs l => .ok (kit.jcmp cmp (ctx.src lhs) (ctx.src rhs) l)
  | .ret vals => kit.selectRet ctx (vals.map ctx.src)
  | .tick _ => .ok []

/-- Select every instruction of a code list whose first instruction has index `pc`. -/
@[expose]
public def selectCode (ctx : SelCtx R) : Nat → List (Lin.Instr (Loc R)) → Except String (List I)
  | _, [] => .ok []
  | pc, instr :: rest => do
    let code ← kit.selectInstr ctx pc instr
    let restCode ← selectCode ctx (pc + 1) rest
    return code ++ restCode

/-- The sources the parameter words arrive in: the first in the argument registers `regs`, the
rest in the caller's outgoing argument words above the frame record. -/
@[expose]
public def paramSources (regs : List R) (frame : Frame R) (count : Nat) : List (Src (Spot R)) :=
  (List.range count).map fun i =>
    if h : i < regs.length then .loc (.reg regs[i])
    else .loc (.slot (frame.incomingOffset (i - regs.length)))

/-- The moves of the parameter words, which arrive in the argument registers `regs` and above the
frame record, to their spots. -/
@[expose]
public def paramMoves (regs : List R) (frame : Frame R) (params : List (Spot R)) :
    List (Move (Spot R)) :=
  (params.zip (paramSources regs frame params.length)).map fun (dst, src) => { dst, src }

/-- The prologue: its head, then the parameter words moved to their Lin locations at once. It
refuses parameters that name one location twice, whose words a parallel move cannot all place. -/
@[expose]
public def prologue (ctx : SelCtx R) (params : List (Spot R)) : Except String (List I) := do
  if !allDistinct params then
    ctx.refuse "a parameter location named twice"
  let paramCode ←
    kit.parallelMove kit.temp (paramMoves (kit.conv.argRegs ctx.hiddenResult) ctx.frame params)
  return kit.enter ctx.frame ++ paramCode

/-- Whether selection accepts a location: an assignable register, or a spill slot of the frame. -/
@[expose]
public def locOk (fn : Lin.Fn (Loc R)) : Loc R → Bool
  | .reg r => kit.conv.allocatable.contains r
  | .stack n => n < fn.stackSlots

/-- The labels a Lin instruction defines or jumps to. -/
@[expose]
public def instrLabels : Lin.Instr (Loc R) → List Nat
  | .label l | .jmp l | .jnz _ l | .jcmp _ _ _ l => [l]
  | .mov .. | .bin .. | .frameAddr .. | .load .. | .store .. | .loadIdx .. | .storeIdx .. |
    .call .. | .syscall .. | .ret _ | .tick _ => []

/-- The number liveness gives a location. -/
@[expose]
public def locIndex : Loc R → Nat :=
  Backend.locIndex kit.regNum kit.regCount

/-- The selection context of a Lin function: its frame, liveness and first unused label. -/
@[expose]
public def ctxOf [BEq R] (fn : Lin.Fn (Loc R)) : SelCtx R :=
  { name := fn.name, frame := Frame.layout kit.frameConv fn, regNum := kit.regNum,
    live := LiveInfo.ofFn kit.locIndex fn,
    freshBase := (fn.code.flatMap instrLabels).foldr max 0 + 1, hiddenResult := fn.hiddenResult,
    hiddenCalls := fn.hiddenCalls }

/-- Select a Lin function: check its locations, result words, frame and liveness, and emit its
prologue and the pattern of each instruction. -/
@[expose]
public def select [Repr R] (fn : Lin.Fn (Loc R)) : Except String (List I) := do
  let ctx := kit.ctxOf fn
  if let some loc := (locsOf fn).find? (!kit.locOk fn ·) then
    ctx.refuse s!"the location {repr loc}, which is reserved or outside the spill slots"
  if fn.results > kit.conv.results.length then
    ctx.refuse
        s!"{fn.results} result words, where at most {kit.conv.results.length} return in registers"
  if let some fault := kit.frameCheck ctx.frame fn.params.length then
    ctx.refuse fault
  if ctx.frame.stackBytes + kit.frameConv.wordBytes * fn.params.length ≥ 2 ^ (kit.wordBits - 1) then
    ctx.refuse s!"{fn.params.length} parameter words, whose stack words wrap around memory"
  if let some fault :=
      ctx.live.check (kit.conv.callerSaved.map kit.regNum) (fn.params.map kit.locIndex) then
    ctx.refuse fault
  let prologueCode ← kit.prologue ctx (fn.params.map ctx.spot)
  let bodyCode ← kit.selectCode ctx 0 fn.code
  return prologueCode ++ bodyCode

/-- Helper for `SelKit.maxInstrLen`: the largest pattern length among `code`, starting at `pc`. -/
@[expose]
public def maxInstrLenGo [BEq R] (ctx : SelCtx R) (pc : Nat) : List (Lin.Instr (Loc R)) → Nat
  | [] => 0
  | instr :: rest =>
    let len :=
      match kit.selectInstr ctx pc instr with
      | .ok pat => pat.length
      | .error _ => 0
    max len (maxInstrLenGo ctx (pc + 1) rest)

/-- The largest number of machine instructions `selectInstr` emits for any single Lin instruction
of `fn`, or `0` if selection of an instruction fails. -/
@[expose]
public def maxInstrLen [BEq R] (fn : Lin.Fn (Loc R)) : Nat :=
  kit.maxInstrLenGo (kit.ctxOf fn) 0 fn.code

/-- Pattern selection witness at one instruction inside a Lin code slice. This holds both data
and proof-only evidence. -/
private structure MaxLenAt {R I : Type} [DecidableEq R] (kit : SelKit R I) (ctx : SelCtx R)
    (code : List (Lin.Instr (Loc R))) (base : Nat) where
  /-- index of the instruction inside `code` -/
  pc : Nat
  /-- Lin instruction at `pc` -/
  instr : Lin.Instr (Loc R)
  /-- selected pattern for `instr` -/
  pat : List I
  /-- `instr` sits at `pc` in `code` -/
  hget : code[pc]? = some instr
  /-- `selectInstr` emits `pat` at `base + pc` -/
  hsel : kit.selectInstr ctx (base + pc) instr = .ok pat

/-- Every selected instruction in `code` has length at most `kit.maxInstrLenGo ctx base code`. -/
private theorem maxInstrLenGo_ge [BEq R] {ctx : SelCtx R} {code : List (Lin.Instr (Loc R))}
    {base : Nat} (at_ : MaxLenAt kit ctx code base) :
    at_.pat.length ≤ kit.maxInstrLenGo ctx base code := by
  induction code generalizing base with
  | nil => cases at_.hget
  | cons head tail ih =>
    cases hpc : at_.pc with
    | zero =>
      have hget := at_.hget
      have hsel := at_.hsel
      simp only [hpc, List.getElem?_cons_zero, Option.some.injEq] at hget
      simp only [hpc, Nat.add_zero] at hsel
      simp only [maxInstrLenGo, hget, hsel]
      exact Nat.le_max_left _ _
    | succ pc =>
      have hget := at_.hget
      have hsel := at_.hsel
      simp only [hpc, List.getElem?_cons_succ] at hget
      rw [hpc] at hsel
      have step :=
        ih (base := base + 1)
          { pc
            instr := at_.instr
            pat := at_.pat
            hget
            hsel := by simpa [Nat.add_assoc, Nat.add_comm 1 pc] using hsel }
      exact Nat.le_trans step (Nat.le_max_right _ _)

/-- Every pattern selected for an instruction of `fn` is at most `kit.maxInstrLen fn`
instructions long. -/
public theorem maxInstrLen_ge (fn : Lin.Fn (Loc R)) {pc : Nat} {instr : Lin.Instr (Loc R)}
    {pat : List I} (hget : fn.code[pc]? = some instr)
    (hsel : kit.selectInstr (kit.ctxOf fn) pc instr = .ok pat) : pat.length ≤ kit.maxInstrLen fn :=
  kit.maxInstrLenGo_ge ⟨pc, instr, pat, hget, by simpa using hsel⟩

end SelKit

end Millipede.Backend
