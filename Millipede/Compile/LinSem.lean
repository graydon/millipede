module

public import Millipede.Compile.LinSyntax
public import Millipede.Compile.Syscall

/-!
# The semantics of Lin

A Lin function runs one instruction at a time over a state that holds the index of the next
instruction, the word at every location, the byte memory and the world. The semantics is generic
in the type `L` of locations, so it serves Lin over frame slots `Nat` before register allocation
and Lin over `Loc R` after it, and in the width of a word.

A jump goes to the index of its label in the function's code. A call names a symbol, and its
meaning comes from the call environment of the setting, so a call to a function of the same
module is run exactly as a call to an import. After a call every location the setting marks as
clobbered holds the setting's junk word, which models the caller-saved registers of a machine,
and before allocation no location is clobbered. A system call is made as `SyscallSpec.perform`
says, which every level shares.

`step` gives the next configuration or `none` when the function is stuck, `runSteps` runs a
number of steps, and `Fn.Runs` says that a function runs from its entry to a `ret`.
-/

@[expose] public section

namespace Millipede.Lin

open Millipede.Flat (Width BinOp)

/-- What a run of Lin code is judged against: the oracle, the system calls, the meaning of every
called symbol, the address of the frame's data block, and what a call does to the locations. This
is data, fixed for a whole run. -/
structure Setting (L : Type) (width : Nat) where
  /-- the oracle that answers system calls -/
  oracle : Oracle
  /-- which buffers each system call reads and writes -/
  syscalls : SyscallSpec
  /-- the meaning of every symbol a call may name -/
  calls : CallEnv width
  /-- the address of byte 0 of the frame's data block, which the stack oracle chooses -/
  frameBase : Word width
  /-- the locations a call destroys, which are the caller-saved registers after allocation -/
  clobbered : L → Bool
  /-- the word a location holds at entry, when it is not a parameter, and after a call that
  destroys it -/
  junk : L → Word width

/-- The state of a running Lin function. This is data. -/
structure State (L : Type) (width : Nat) where
  /-- the index in the code of the next instruction -/
  pc : Nat
  /-- the word at every location -/
  vals : L → Word width
  /-- the byte memory -/
  mem : Memory
  /-- the events so far -/
  world : World

/-- What a function leaves when it returns. This is data. -/
abbrev Returned (width : Nat) := CallOutcome width

/-- A configuration of a run: a running state, or the outcome of a function that has
returned. -/
inductive Config (L : Type) (width : Nat) where
  /-- the function is running -/
  | running (state : State L width)
  /-- the function has returned -/
  | returned (outcome : Returned width)

variable {L : Type} [DecidableEq L] {width : Nat}

/-- The word an operand denotes. An immediate is taken modulo the width. -/
def Operand.eval (vals : L → Word width) : Operand L → Word width
  | .loc l => vals l
  | .imm value => BitVec.ofNat width value

/-- The words a list of operands denotes. -/
def Operand.evalList (vals : L → Word width) (ops : List (Operand L)) : List (Word width) :=
  ops.map (Operand.eval vals)

/-- Whether a comparison holds, unsigned. -/
def Cmp.eval (cmp : Cmp) (lhs rhs : Word width) : Bool :=
  match cmp with
  | .eq => lhs == rhs
  | .ne => lhs != rhs
  | .ult => decide (lhs.toNat < rhs.toNat)
  | .ule => decide (lhs.toNat ≤ rhs.toNat)
  | .ugt => decide (rhs.toNat < lhs.toNat)
  | .uge => decide (rhs.toNat ≤ lhs.toNat)

/-- The valuation with `dst` set to `value`. -/
def setVal (vals : L → Word width) (dst : L) (value : Word width) : L → Word width :=
  fun l => if l = dst then value else vals l

/-- The valuation with each destination set to the word in the same position, or `none` when the
lists differ in length. A later destination wins over an earlier one equal to it. -/
def setVals (vals : L → Word width) : List L → List (Word width) → Option (L → Word width)
  | [], [] => some vals
  | dst :: dsts, value :: values => setVals (setVal vals dst value) dsts values
  | _, _ => none

/-- The index of the first instruction `label l` in the code. -/
def findLabel : List (Instr L) → Nat → Option Nat
  | [], _ => none
  | .label l' :: code, l => if l' = l then some 0 else (findLabel code l).map (· + 1)
  | _ :: code, l => (findLabel code l).map (· + 1)

/-- The state that continues at the next instruction with valuation `vals`. -/
def State.next (state : State L width) (vals : L → Word width) : Config L width :=
  .running { state with pc := state.pc + 1, vals }

/-- The state that continues at label `l`, or `none` when the code has no such label. -/
def State.jump (code : List (Instr L)) (state : State L width) (l : Nat) :
    Option (Config L width) :=
  (findLabel code l).map fun pc => .running { state with pc }

/-- Run one instruction: the configuration after it, or `none` when the function is stuck. It is
stuck when the index is past the code, a jump's label is missing, an access is outside memory, a
call is stuck or gives the wrong number of results, or a system call is stuck. -/
def step (setting : Setting L width) (code : List (Instr L)) (state : State L width) :
    Option (Config L width) :=
  match code[state.pc]? with
  | none => none
  | some instr =>
    let eval := Operand.eval state.vals
    match instr with
    | .mov dst src => some (state.next (setVal state.vals dst (eval src)))
    | .bin dst op lhs rhs => some (state.next (setVal state.vals dst (op.eval (eval lhs) (eval rhs))))
    | .frameAddr dst offset =>
      some (state.next (setVal state.vals dst (setting.frameBase + BitVec.ofNat width offset)))
    | .load dst width' addr offset =>
      (loadWord width state.mem width'.bytes (effectiveAddr (eval addr) offset)).map fun value =>
        state.next (setVal state.vals dst value)
    | .store width' addr offset src =>
      (storeWord state.mem width'.bytes (effectiveAddr (eval addr) offset) (eval src)).map
        fun mem => .running { state with pc := state.pc + 1, mem }
    | .call sym args dsts =>
      match setting.calls sym state.world (Operand.evalList state.vals args) state.mem with
      | none => none
      | some outcome =>
        let survived : L → Word width := fun l =>
          if setting.clobbered l then setting.junk l else state.vals l
        (setVals survived dsts outcome.results).map fun vals =>
          .running { pc := state.pc + 1, vals, mem := outcome.mem, world := outcome.world }
    | .syscall args dst =>
      match setting.syscalls.perform setting.oracle state.world state.mem
          (Operand.evalList state.vals args) with
      | none => none
      | some outcome =>
        (setVals state.vals [dst] outcome.results).map fun vals =>
          .running { pc := state.pc + 1, vals, mem := outcome.mem, world := outcome.world }
    | .label _ => some (state.next state.vals)
    | .tick _ => some (state.next state.vals)
    | .jmp l => state.jump code l
    | .jnz cond l => if eval cond ≠ 0 then state.jump code l else some (state.next state.vals)
    | .jcmp cmp lhs rhs l =>
      if cmp.eval (eval lhs) (eval rhs) then state.jump code l else some (state.next state.vals)
    | .ret vals =>
      some (.returned { results := Operand.evalList state.vals vals, mem := state.mem,
                        world := state.world })

/-- Run `steps` instructions from a configuration. A returned configuration stays as it is, and
the run is `none` when it gets stuck. -/
def runSteps (setting : Setting L width) (code : List (Instr L)) :
    Nat → Config L width → Option (Config L width)
  | 0, config => some config
  | _ + 1, .returned outcome => some (.returned outcome)
  | steps + 1, .running state =>
    match step setting code state with
    | none => none
    | some config => runSteps setting code steps config

/-- The state at a function's entry: the first instruction, the argument words in the parameter
locations, the junk word everywhere else, and the caller's memory and world. It is `none` when
the number of arguments is not the number of parameters. -/
def Fn.entry (setting : Setting L width) (fn : Fn L) (args : List (Word width)) (mem : Memory)
    (world : World) : Option (State L width) :=
  (setVals setting.junk fn.params args).map fun vals => { pc := 0, vals, mem, world }

/-- Run a function from its entry for at most `steps` instructions. -/
def Fn.run (setting : Setting L width) (fn : Fn L) (args : List (Word width)) (mem : Memory)
    (world : World) (steps : Nat) : Option (Config L width) :=
  (fn.entry setting args mem world).bind fun state => runSteps setting fn.code steps (.running state)

/-- A function called with `args` on `mem` and `world` runs from its entry to a `ret` that leaves
`outcome`. -/
def Fn.Runs (setting : Setting L width) (fn : Fn L) (args : List (Word width)) (mem : Memory)
    (world : World) (outcome : Returned width) : Prop :=
  ∃ steps : Nat, fn.run setting args mem world steps = some (.returned outcome)

/-- Running `first` steps and then `second` more is running `first + second` steps. -/
theorem runSteps_add (setting : Setting L width) (code : List (Instr L)) (first second : Nat)
    (config : Config L width) :
    runSteps setting code (first + second) config =
      (runSteps setting code first config).bind (runSteps setting code second) := by
  induction first generalizing config with
  | zero => simp [runSteps]
  | succ first ih =>
    cases config with
    | returned outcome =>
      rw [Nat.add_right_comm]
      cases second <;> simp [runSteps]
    | running state =>
      rw [Nat.add_right_comm]
      simp only [runSteps]
      cases step setting code state <;> simp [ih]

/-- A returned configuration stays returned for any number of steps. -/
@[simp] theorem runSteps_returned (setting : Setting L width) (code : List (Instr L))
    (steps : Nat) (outcome : Returned width) :
    runSteps setting code steps (.returned outcome) = some (.returned outcome) := by
  cases steps <;> rfl

end Millipede.Lin
