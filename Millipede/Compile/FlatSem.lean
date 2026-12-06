module

public import Millipede.Compile.FlatSyntax
public import Millipede.Core.Memory
public import Millipede.Core.World

/-!
# The semantics of Flat

The meaning of a Flat function, given as a definitional interpreter `exec` that runs a statement
from a state with a budget of fuel. Words are natural numbers below `2 ^ width`, where the width
of a word is a parameter of the semantics, so one semantics serves every target. Memory is the
byte memory `Millipede.Memory`, and the world records the extern calls made so far.

A run takes its frame's data block at an address given from outside, which models the stack
oracle: a theorem about a pass holds for every such address whose bytes are writable, so the
compiled code may be placed wherever the machine's stack puts it. A call names its callee by
symbol, and an environment gives each symbol a meaning on argument words and memory, so a
function is run and proved without the bodies of the functions it calls. A system call is one
event in the world, and a table of `SyscallSpec`s says which bytes it reads and writes.

The interpreter is a function, so every run is deterministic, and `exec_fuel_mono` shows that
more fuel never changes an outcome that did not run out of fuel. Together these make the
semantics convenient for forward simulation: a proof exhibits one fuel for which the target
reaches the outcome of the source.
-/

@[expose] public section

namespace Millipede.Flat

/-- The number of distinct words of a given width in bits, `2 ^ width`. -/
abbrev wordModulus (width : Nat) : Nat := 2 ^ width

/-- The value of a binary operation on two words of a given width. Arithmetic wraps, division and
remainder by zero give zero, shift counts are taken modulo the width as every supported processor
does, and a comparison gives 0 or 1. -/
def BinOp.eval (width : Nat) : BinOp → Nat → Nat → Nat
  | .add, a, b => (a + b) % wordModulus width
  | .sub, a, b => (a + (wordModulus width - b % wordModulus width)) % wordModulus width
  | .mul, a, b => (a * b) % wordModulus width
  | .udiv, a, b => if b = 0 then 0 else a / b
  | .urem, a, b => if b = 0 then 0 else a % b
  | .band, a, b => a &&& b
  | .bor, a, b => a ||| b
  | .bxor, a, b => a ^^^ b
  | .shl, a, b => (a <<< (b % width)) % wordModulus width
  | .shr, a, b => a >>> (b % width)
  | .eq, a, b => if a = b then 1 else 0
  | .ne, a, b => if a = b then 0 else 1
  | .ult, a, b => if a < b then 1 else 0
  | .ule, a, b => if a ≤ b then 1 else 0

/-- Which two argument words of a system call describe one of its buffers: the index of the
argument that holds the buffer's address and of the one that holds its length. This is data. -/
structure BufferArgs where
  /-- the index, among the call's argument words, of the buffer's address -/
  addrArg : Nat
  /-- the index, among the call's argument words, of the buffer's length in bytes -/
  lenArg : Nat
  deriving DecidableEq, Repr, Inhabited

/-- What a system call reads and writes besides its argument words, which is all the semantics
needs to know of it because the oracle gives its answer. This is data, one entry of a target's
table of supported system calls. -/
structure SyscallSpec where
  /-- the system call's number -/
  number : Nat
  /-- the buffer whose bytes the call reads, if any -/
  input : Option BufferArgs := none
  /-- the buffer into which the call writes at most its length of bytes, if any -/
  output : Option BufferArgs := none
  /-- whether the call ends the program instead of returning -/
  exits : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- The system calls of Linux on x86-64 that the semantics supports: `read(fd, buf, len)`, which
writes at most `len` bytes to `buf`, `write(fd, buf, len)`, which reads `len` bytes from `buf`,
and `exit` and `exit_group`, which end the program. -/
def linuxX64Syscalls : List SyscallSpec :=
  [ { number := 0, output := some { addrArg := 1, lenArg := 2 } },
    { number := 1, input := some { addrArg := 1, lenArg := 2 } },
    { number := 60, exits := true },
    { number := 231, exits := true } ]

/-- What a call is given: its argument words, the memory and the world before it. This is
data. -/
structure CallInput where
  /-- the argument words -/
  args : List Nat
  /-- the memory when the call is made -/
  mem : Memory
  /-- the events before the call -/
  world : World

/-- What a call leaves behind: its result words, the memory and the world after it, the cost it
charged, and whether it ended the program. This is data. -/
structure CallOutput where
  /-- the result words; empty when the call ended the program -/
  results : List Nat
  /-- the memory after the call -/
  mem : Memory
  /-- the events after the call -/
  world : World
  /-- the cost units the call charged -/
  cost : Nat
  /-- whether the call ended the program -/
  halted : Bool := false

/-- The meaning of a called function: given the oracle and what it is called with, what it leaves
behind, or `none` when the call is stuck, for instance because its precondition fails. -/
abbrev FnMeaning := Oracle → CallInput → Option CallOutput

/-- An environment gives each symbol that may be called a meaning. -/
abbrev Env := String → Option FnMeaning

/-- What is fixed for a whole run of one function: the width of a word, the meanings of the
symbols it calls, the oracle that answers extern calls and the target's table of system calls.
This is data. -/
structure Ctx where
  /-- the width of a word in bits -/
  width : Nat
  /-- the meaning of each callable symbol -/
  env : Env
  /-- the oracle that answers extern calls -/
  oracle : Oracle
  /-- the system calls the target supports -/
  syscalls : List SyscallSpec

/-- The frame of one activation: the words in its numbered slots and the address of its data
block, which the stack oracle chose. This is data. -/
structure Frame where
  /-- the word in each slot -/
  slots : Nat → Nat
  /-- the address of the frame's data block -/
  dataAddr : Nat

/-- Set slot `n` of a frame to `value`. -/
def Frame.set (frame : Frame) (n value : Nat) : Frame :=
  { frame with slots := fun k => if k = n then value else frame.slots k }

/-- Set consecutive named slots to the values of a list, pairwise. -/
def Frame.setAll (frame : Frame) : List Nat → List Nat → Frame
  | n :: ns, v :: vs => (frame.set n v).setAll ns vs
  | _, _ => frame

/-- The state of a run of a function body: its frame, the memory, the world and the cost charged
so far. This is data. -/
structure State where
  /-- the current activation's frame -/
  frame : Frame
  /-- the byte memory -/
  mem : Memory
  /-- the events so far -/
  world : World
  /-- the cost units charged so far -/
  cost : Nat

/-- How running a statement ends. `normal` falls through, `branch` leaves by `br depth` to an
enclosing `block` or `loop`, `ret` leaves the function, `halt` ends the program at an exiting
system call, `stuck` is an access the semantics does not define, and `outOfFuel` means the fuel
ran out first. -/
inductive Outcome where
  | normal (st : State)
  | branch (depth : Nat) (st : State)
  | ret (vals : List Nat) (st : State)
  | halt (st : State)
  | stuck
  | outOfFuel

/-- The word an operand stands for in a frame. -/
def Operand.eval (width : Nat) (frame : Frame) : Operand → Nat
  | .slot n => frame.slots n
  | .imm v => v % wordModulus width

/-- Run the system call whose number and argument words are given, against the target's table:
read the input buffer, append the event to the world and write the answer's bytes, at most the
output buffer's length of them, to the output buffer. A number the table does not list, or a
buffer outside the accessible memory, is stuck. -/
def runSyscall (ctx : Ctx) (number : Nat) (args : List Nat) (mem : Memory) (world : World) :
    Option CallOutput :=
  match ctx.syscalls.find? (·.number == number) with
  | none => none
  | some spec =>
    let bufIn : Option (Nat × Nat) :=
      spec.input.map fun b => (args.getD b.addrArg 0, args.getD b.lenArg 0)
    let bufOut : Option (Nat × Nat) :=
      spec.output.map fun b => (args.getD b.addrArg 0, args.getD b.lenArg 0)
    let inOk := match bufIn with
      | some (addr, len) => mem.readable addr len
      | none => true
    let outOk := match bufOut with
      | some (addr, len) => mem.writable addr len
      | none => true
    if inOk && outOk then
      let bytesIn := match bufIn with
        | some (addr, len) => mem.readBytes addr len
        | none => []
      let outcome := World.callExtern ctx.oracle world
        { name := .syscall number, args, bytesIn }
      let mem' := match bufOut with
        | some (addr, len) => mem.writeBytes addr (outcome.answer.bytesOut.take len)
        | none => mem
      some { results := if spec.exits then [] else
                [outcome.answer.result % wordModulus ctx.width],
             mem := mem', world := outcome.world, cost := 0, halted := spec.exits }
    else none

/-- The outcome of a call's output in the calling state, whose results go to the slots `dsts`.
A result of the wrong number of words is stuck. -/
def finishCall (st : State) (dsts : List Nat) (out : CallOutput) : Outcome :=
  let st' : State := { st with mem := out.mem, world := out.world, cost := st.cost + out.cost }
  if out.halted then .halt st'
  else if out.results.length = dsts.length then
    .normal { st' with frame := st.frame.setAll dsts out.results }
  else .stuck

/-- Run one statement that has no substatements. -/
def execSimple (ctx : Ctx) (st : State) : Stmt → Outcome
  | .skip => .normal st
  | .mov dst src => .normal { st with frame := st.frame.set dst (src.eval ctx.width st.frame) }
  | .bin dst op lhs rhs =>
    let value := op.eval ctx.width (lhs.eval ctx.width st.frame) (rhs.eval ctx.width st.frame)
    .normal { st with frame := st.frame.set dst value }
  | .frameAddr dst offset =>
    .normal { st with frame := st.frame.set dst (st.frame.dataAddr + offset) }
  | .load dst width addr offset =>
    let at_ := addr.eval ctx.width st.frame + offset
    if st.mem.readable at_ width.bytes then
      .normal { st with frame := st.frame.set dst (st.mem.readNat at_ width.bytes) }
    else .stuck
  | .store width addr offset src =>
    let at_ := addr.eval ctx.width st.frame + offset
    if st.mem.writable at_ width.bytes then
      .normal { st with mem := st.mem.writeNat at_ width.bytes (src.eval ctx.width st.frame) }
    else .stuck
  | .call sym args dsts =>
    match ctx.env sym with
    | none => .stuck
    | some meaning =>
      match meaning ctx.oracle
          { args := args.map (·.eval ctx.width st.frame), mem := st.mem, world := st.world } with
      | none => .stuck
      | some out => finishCall st dsts out
  | .syscall args dst =>
    match args.map (·.eval ctx.width st.frame) with
    | [] => .stuck
    | number :: words =>
      match runSyscall ctx number words st.mem st.world with
      | none => .stuck
      | some out => finishCall st [dst] out
  | .ret vals => .ret (vals.map (·.eval ctx.width st.frame)) st
  | .br depth => .branch depth st
  | .tick n => .normal { st with cost := st.cost + n }
  | _ => .stuck

/-- Run a statement with `fuel`. Each nested statement and each iteration of a loop uses one unit
of fuel. A `block` turns `br 0` from its body into falling through, a `loop` runs its body again
on `br 0` and is left when the body falls through, and both pass `br (d + 1)` outwards as
`br d`. -/
def exec (ctx : Ctx) : Nat → Stmt → State → Outcome
  | 0, _, _ => .outOfFuel
  | fuel + 1, .seq first second, st =>
    match exec ctx fuel first st with
    | .normal st' => exec ctx fuel second st'
    | other => other
  | fuel + 1, .ite cond thenBranch elseBranch, st =>
    if cond.eval ctx.width st.frame = 0 then exec ctx fuel elseBranch st
    else exec ctx fuel thenBranch st
  | fuel + 1, .block body, st =>
    match exec ctx fuel body st with
    | .branch 0 st' => .normal st'
    | .branch (d + 1) st' => .branch d st'
    | other => other
  | fuel + 1, .loop body, st =>
    match exec ctx fuel body st with
    | .branch 0 st' => exec ctx fuel (.loop body) st'
    | .branch (d + 1) st' => .branch d st'
    | other => other
  | _ + 1, s, st => execSimple ctx st s

/-- How a run of a whole function ends: it returned its result words, it ended the program, it
got stuck, or the fuel ran out. -/
inductive RunResult where
  | returned (out : CallOutput)
  | stuck
  | outOfFuel

/-- The frame a function starts with: the argument words in slots `0` to `args.length - 1`, every
other slot zero, and the data block at `dataAddr`. -/
def Frame.entry (args : List Nat) (dataAddr : Nat) : Frame :=
  { slots := fun k => args.getD k 0, dataAddr }

/-- Whether `dataAddr` is a placement of the data block of `fn` that the stack oracle may give:
aligned, and with all of its bytes writable. A theorem about a pass holds for every placement
for which this is true. -/
def Fn.placementOk (fn : Fn) (mem : Memory) (dataAddr : Nat) : Bool :=
  dataAddr % fn.dataAlign == 0 && mem.writable dataAddr fn.dataBytes

/-- Run a function on its argument words, with its data block at `dataAddr`. A wrong number of
argument or result words, a body that falls off its end in a function with results, and a
branch out of the body are stuck. -/
def Fn.run (ctx : Ctx) (fn : Fn) (fuel : Nat) (dataAddr : Nat) (input : CallInput) :
    RunResult :=
  if input.args.length ≠ fn.params then .stuck else
  let st : State := { frame := Frame.entry input.args dataAddr, mem := input.mem,
                      world := input.world, cost := 0 }
  match exec ctx fuel fn.body st with
  | .ret vals st' =>
    if vals.length = fn.results then
      .returned { results := vals, mem := st'.mem, world := st'.world, cost := st'.cost }
    else .stuck
  | .normal st' =>
    if fn.results = 0 then
      .returned { results := [], mem := st'.mem, world := st'.world, cost := st'.cost }
    else .stuck
  | .halt st' =>
    .returned { results := [], mem := st'.mem, world := st'.world, cost := st'.cost,
                halted := true }
  | .branch _ _ => .stuck
  | .stuck => .stuck
  | .outOfFuel => .outOfFuel

/-- Running a statement with more fuel gives the same outcome, unless the fuel ran out. The proof
is by induction on the fuel, with one case for each statement that recurses. -/
theorem exec_fuel_succ (ctx : Ctx) (fuel : Nat) (s : Stmt) (st : State)
    (h : exec ctx fuel s st ≠ .outOfFuel) : exec ctx (fuel + 1) s st = exec ctx fuel s st := by
  induction fuel generalizing s st with
  | zero => simp [exec] at h
  | succ n ih =>
    cases s with
    | seq a b =>
      simp only [exec] at h ⊢
      have ha : exec ctx n a st ≠ .outOfFuel := by
        intro hc; rw [hc] at h; exact h rfl
      rw [ih a st ha]
      split
      · next st' heq => exact ih b st' (by rw [heq] at h; exact h)
      · rfl
    | ite c t e =>
      simp only [exec] at h ⊢
      split
      · next hc => simp only [hc, ite_true] at h; exact ih e st h
      · next hc => simp only [hc, ite_false] at h; exact ih t st h
    | block body =>
      simp only [exec] at h ⊢
      have hb : exec ctx n body st ≠ .outOfFuel := by
        intro hc; rw [hc] at h; exact h rfl
      rw [ih body st hb]
    | loop body =>
      simp only [exec] at h ⊢
      have hb : exec ctx n body st ≠ .outOfFuel := by
        intro hc; rw [hc] at h; exact h rfl
      rw [ih body st hb]
      split
      · next st' heq => exact ih (.loop body) st' (by rw [heq] at h; exact h)
      · rfl
      · rfl
    | _ => rfl

/-- Running a statement with any more fuel gives the same outcome, unless the fuel ran out. -/
theorem exec_fuel_mono (ctx : Ctx) (fuel extra : Nat) (s : Stmt) (st : State)
    (h : exec ctx fuel s st ≠ .outOfFuel) : exec ctx (fuel + extra) s st = exec ctx fuel s st := by
  induction extra with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, exec_fuel_succ ctx (fuel + k) s st (by rw [ih]; exact h), ih]

end Millipede.Flat
