module

public import Millipede.Compile.LinSyntax
public import Millipede.Compile.FlatSem

/-!
# The semantics of Lin

A Lin function runs one instruction at a time over a state that holds the index of the next
instruction, the word at every location, the byte memory and the world. The semantics is generic
in the type `L` of locations, so it serves Lin over frame slots before register allocation and
over `Loc R` after it, and in the width of a word.

A jump goes to the index of its label. A call names a symbol whose meaning the setting gives, so
a call within the module runs exactly as a call to an import. After a call every location the
setting marks as clobbered holds a junk word, which models the caller-saved registers, and the
junk differs from call to call because the state counts the calls made so far. Words, accesses,
calls and system calls mean what they mean in Flat, through `Millipede.Compile.Syscall`.

`step` gives the next configuration or `none` when the function is stuck, `runSteps` runs a
number of steps, and `Fn.Runs` says that a function runs from its entry to a `ret`.
-/

namespace Millipede.Lin

open Millipede.Flat (Width BinOp)

/-- What a run of Lin code is judged against, which is data fixed for a whole run: the oracle,
the system calls, the called symbols, the data block's address, and what a call destroys. -/
public structure Setting (L : Type) (width : Nat) where
  /-- the oracle that answers system calls -/
  oracle : Oracle
  /-- which buffers each system call reads and writes -/
  syscalls : SyscallSpec
  /-- the meaning of every symbol a call may name -/
  calls : CallEnv width
  /-- the address of byte 0 of the frame's data block, which the stack oracle chooses -/
  dataAddr : Nat
  /-- the locations a call destroys, which are the caller-saved registers after allocation -/
  clobbered : L → Bool
  /-- the word a location holds at entry, when it is not a parameter, at count 0, and the word a
  destroyed location holds after the call that brings the count of calls to `count` -/
  junk : (count : Nat) → L → Word width

/-- The state of a running Lin function. This is data. -/
public structure State (L : Type) (width : Nat) where
  /-- the index in the code of the next instruction -/
  pc : Nat
  /-- the word at every location -/
  vals : L → Word width
  /-- the byte memory -/
  mem : Memory
  /-- the events so far -/
  world : World
  /-- the cost units charged so far by `tick` -/
  cost : Nat
  /-- the number of calls and system calls made so far, which picks the junk words of the next
  call -/
  calls : Nat

/-- What a function leaves when it returns: what its caller sees and the cost it charged, as for
Flat. This is data. -/
public abbrev Returned (width : Nat) :=
  Flat.Returned width

/-- A configuration of a run: a running state, or the outcome of a function that has
returned. -/
public inductive Config (L : Type) (width : Nat) where
  /-- the function is running -/
  | running (state : State L width)
  /-- the function has returned -/
  | returned (outcome : Returned width)

-- the type of locations
variable {L : Type}
-- locations are compared when one is written
variable [DecidableEq L]
-- the width of a word in bits
variable {width : Nat}

/-- The word an operand denotes. An immediate is taken modulo the width. -/
@[expose]
public def Operand.eval (vals : L → Word width) : Operand L → Word width
  | .loc l => vals l
  | .imm value => BitVec.ofNat width value

/-- The words a list of operands denotes. -/
@[expose]
public def Operand.evalList (vals : L → Word width) (ops : List (Operand L)) : List (Word width) :=
  ops.map (Operand.eval vals)

/-- Whether a comparison holds, unsigned. -/
@[expose]
public def Cmp.eval (cmp : Cmp) (lhs rhs : Word width) : Bool :=
  match cmp with
  | .eq => lhs == rhs
  | .ne => lhs != rhs
  | .ult => decide (lhs.toNat < rhs.toNat)
  | .ule => decide (lhs.toNat ≤ rhs.toNat)
  | .ugt => decide (rhs.toNat < lhs.toNat)
  | .uge => decide (rhs.toNat ≤ lhs.toNat)

/-- The valuation with `dst` set to `value`. -/
@[expose]
public def setVal (vals : L → Word width) (dst : L) (value : Word width) : L → Word width :=
  fun l => if l = dst then value else vals l

/-- The valuation with each destination set to the word in the same position, or `none` when the
lists differ in length. A later destination wins over an earlier one equal to it. -/
@[expose]
public def setVals (vals : L → Word width) : List L → List (Word width) → Option (L → Word width)
  | [], [] => some vals
  | dst :: dsts, value :: values => setVals (setVal vals dst value) dsts values
  | _, _ => none

/-- The index of the first instruction `label l` in the code. -/
@[expose]
public def findLabel : List (Instr L) → Nat → Option Nat
  | [], _ => none
  | .label l' :: code, l => if l' = l then some 0 else (findLabel code l).map (· + 1)
  | _ :: code, l => (findLabel code l).map (· + 1)

/-- The address `base + index * 2^scale + offset` of an indexed access, wrapping as `bin` does. -/
@[expose]
public def indexedAddr (base index : Word width) (scale offset : Nat) : Nat :=
  effectiveAddr (base + index * BitVec.ofNat width (2 ^ scale)) offset

/-- The state that continues at the next instruction with valuation `vals`. -/
@[expose]
public def State.next (state : State L width) (vals : L → Word width) : Config L width :=
  .running
    { state with
      pc := state.pc + 1, vals }

/-- The state that continues at label `l`, or `none` when the code has no such label. -/
@[expose]
public def State.jump (code : List (Instr L)) (state : State L width) (l : Nat) :
    Option (Config L width) :=
  (findLabel code l).map fun pc => .running { state with pc }

/-- Run one instruction: the configuration after it, or `none` when the function is stuck past
the code, on a missing label, an access outside memory, or a stuck or ill-fitting call. -/
@[expose]
public def step (setting : Setting L width) (code : List (Instr L)) (state : State L width) :
    Option (Config L width) :=
  match code[state.pc]? with
  | none => none
  | some instr =>
    let eval := Operand.eval state.vals
    match instr with
    | .mov dst src => some (state.next (setVal state.vals dst (eval src)))
    | .bin dst op lhs rhs =>
      some (state.next (setVal state.vals dst (op.eval (eval lhs) (eval rhs))))
    | .frameAddr dst offset =>
      some (state.next (setVal state.vals dst (BitVec.ofNat width (setting.dataAddr + offset))))
    | .load dst width' addr offset =>
      (loadWord width state.mem width'.bytes (effectiveAddr (eval addr) offset)).map fun value =>
        state.next (setVal state.vals dst value)
    | .store width' addr offset src =>
      (storeWord state.mem width'.bytes (effectiveAddr (eval addr) offset) (eval src)).map
        fun mem =>
        .running
          { state with
            pc := state.pc + 1, mem }
    | .loadIdx dst width' base index scale offset =>
      (loadWord width state.mem width'.bytes
            (indexedAddr (eval base) (eval index) scale offset)).map
        fun value => state.next (setVal state.vals dst value)
    | .storeIdx width' base index scale offset src =>
      (storeWord state.mem width'.bytes (indexedAddr (eval base) (eval index) scale offset)
            (eval src)).map
        fun mem =>
        .running
          { state with
            pc := state.pc + 1, mem }
    | .call sym args dsts _ =>
      match setting.calls sym state.world (Operand.evalList state.vals args) state.mem with
      | none => none
      | some outcome =>
        let survived : L → Word width := fun l =>
          if setting.clobbered l then setting.junk (state.calls + 1) l else state.vals l
        (setVals survived dsts outcome.results).map fun vals =>
          .running
            { state with
              pc := state.pc + 1, vals, mem := outcome.mem, world := outcome.world,
              calls := state.calls + 1 }
    | .syscall args dst =>
      match
        setting.syscalls.perform setting.oracle state.world state.mem
          (Operand.evalList state.vals args) with
      | none => none
      | some outcome =>
        (setVals state.vals [dst] outcome.results).map fun vals =>
          .running
            { state with
              pc := state.pc + 1, vals, mem := outcome.mem, world := outcome.world,
              calls := state.calls + 1 }
    | .label _ => some (state.next state.vals)
    | .tick n =>
      some
        (.running
          { state with
            pc := state.pc + 1, cost := state.cost + n })
    | .jmp l => state.jump code l
    | .jnz cond l => if eval cond ≠ 0 then state.jump code l else some (state.next state.vals)
    | .jcmp cmp lhs rhs l =>
      if cmp.eval (eval lhs) (eval rhs) then state.jump code l else some (state.next state.vals)
    | .ret vals =>
      some
        (.returned
          {
            outcome :=
              { results := Operand.evalList state.vals vals, mem := state.mem,
                world := state.world },
            cost := state.cost })

/-- Run `steps` instructions from a configuration. A returned configuration stays as it is, and
the run is `none` when it gets stuck. -/
@[expose]
public def runSteps (setting : Setting L width) (code : List (Instr L)) :
    Nat → Config L width → Option (Config L width)
  | 0, config => some config
  | _ + 1, .returned outcome => some (.returned outcome)
  | steps + 1, .running state =>
    match step setting code state with
    | none => none
    | some config => runSteps setting code steps config

/-- The state at a function's entry: the argument words in the parameter locations, junk words of
count 0 elsewhere, and the caller's memory with the fresh region of the data block added. It is
`none` when the arguments do not fit the parameters or a region of the memory overlaps the block. -/
@[expose]
public def Fn.entry (setting : Setting L width) (fn : Fn L) (args : List (Word width))
    (mem : Memory) (world : World) : Option (State L width) :=
  (enterFrame mem setting.dataAddr fn.dataBytes).bind fun entryMem =>
    (setVals (setting.junk 0) fn.params args).map fun vals =>
      { pc := 0, vals, mem := entryMem, world, cost := 0, calls := 0 }

/-- What the caller sees of a configuration: a return without the region of the function's data
block, and a running state as it is. -/
@[expose]
public def Config.leave (dataAddr dataBytes : Nat) : Config L width → Config L width
  | .running state => .running state
  | .returned out =>
    .returned
      { out with
        outcome := { out.outcome with mem := leaveFrame out.outcome.mem dataAddr dataBytes } }

/-- Run a function from its entry for at most `steps` instructions. A return removes the region
of the data block that the entry added. -/
@[expose]
public def Fn.run (setting : Setting L width) (fn : Fn L) (args : List (Word width)) (mem : Memory)
    (world : World) (steps : Nat) : Option (Config L width) :=
  (fn.entry setting args mem world).bind fun state =>
    (runSteps setting fn.code steps (.running state)).map
      (Config.leave setting.dataAddr fn.dataBytes)

/-- A function called with `args` on `mem` and `world` runs from its entry to a `ret` that leaves
`out`, with as many result words as the function has results. -/
@[expose]
public def Fn.Runs (setting : Setting L width) (fn : Fn L) (args : List (Word width)) (mem : Memory)
    (world : World) (out : Returned width) : Prop :=
  (∃ steps : Nat, fn.run setting args mem world steps = some (.returned out)) ∧
    out.outcome.results.length = fn.results

/-- What a caller gives one call of a Lin function: the argument words, its memory and its world.
This is data, which the theorems that compare two functions run on the same call take whole. -/
public structure CallInputs (width : Nat) where
  /-- the argument words -/
  args : List (Word width)
  /-- the caller's memory -/
  mem : Memory
  /-- the caller's world -/
  world : World

/-- Running `first` steps and then `second` more is running `first + second` steps. -/
public theorem runSteps_add (setting : Setting L width) (code : List (Instr L)) (first second : Nat)
    (config : Config L width) :
    runSteps setting code (first + second) config =
      (runSteps setting code first config).bind (runSteps setting code second) := by
  induction first generalizing config with
  | zero => simp [runSteps]
  | succ first ih =>
    rw [Nat.add_right_comm]
    cases config with
    | returned outcome => cases second <;> simp [runSteps]
    | running state =>
      simp only [runSteps]
      cases step setting code state <;> simp [ih]

/-- A returned configuration stays returned for any number of steps. -/
@[simp]
public theorem runSteps_returned (setting : Setting L width) (code : List (Instr L)) (steps : Nat)
    (outcome : Returned width) :
    runSteps setting code steps (.returned outcome) = some (.returned outcome) := by
  cases steps <;> rfl

end Millipede.Lin
