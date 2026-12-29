module

public import Millipede.Compile.FlatSyntax
public import Millipede.Compile.Syscall

/-!
# The semantics of Flat

The meaning of a Flat function is a definitional interpreter, `exec`, that runs a statement from
a state with a budget of fuel. A word is a `BitVec` of the target's width, which is a parameter,
so one semantics serves every target.

A run takes its frame's data block at an address given from outside, which models the stack
oracle, so a theorem about a pass holds wherever the machine's stack puts the frame. A call names
its callee by symbol and an environment gives the symbol its meaning, so a function is run and
proved without the bodies of the functions it calls. Words, accesses, calls and system calls mean
what `Millipede.Compile.Syscall` says, as they do in Lin.

The interpreter is a function, so every run is deterministic, and `exec_fuel_mono` shows that more
fuel never changes an outcome that did not run out of fuel. A forward simulation therefore exhibits
one fuel for which the target reaches the outcome of the source.
-/

namespace Millipede.Flat

/-- What is fixed for a whole run of one function, which is data: the meanings of the symbols it
calls, the oracle that answers its system calls, and the target's model of system calls. -/
public structure Ctx (width : Nat) where
  /-- the meaning of each callable symbol -/
  env : CallEnv width
  /-- the oracle that answers system calls -/
  oracle : Oracle
  /-- which buffers each system call reads and writes -/
  syscalls : SyscallSpec

/-- The frame of one activation: the words in its numbered slots and the address of its data
block, which the stack oracle chose. This is data. -/
public structure Frame (width : Nat) where
  /-- the word in each slot -/
  slots : Nat → Word width
  /-- the address of the frame's data block -/
  dataAddr : Nat

/-- Set slot `n` of a frame to `value`. -/
@[expose]
public def Frame.set {width : Nat} (frame : Frame width) (n : Nat) (value : Word width) :
    Frame width :=
  { frame with slots := fun k => if k = n then value else frame.slots k }

/-- Set the named slots to the values of a list, pairwise, the first pair first. -/
@[expose]
public def Frame.setAll {width : Nat} (frame : Frame width) :
    List Nat → List (Word width) → Frame width
  | n :: ns, v :: vs => (frame.set n v).setAll ns vs
  | _, _ => frame

/-- The state of a run of a function body: its frame, the memory, the world and the cost charged
so far by `tick`. This is data. -/
public structure State (width : Nat) where
  /-- the current activation's frame -/
  frame : Frame width
  /-- the byte memory -/
  mem : Memory
  /-- the events so far -/
  world : World
  /-- the cost units charged so far -/
  cost : Nat

/-- How running a statement ends: it falls through, branches by `br depth`, returns, is stuck on
an access the semantics does not define, or runs out of fuel first. -/
public inductive Outcome (width : Nat) where
  | normal (st : State width)
  | branch (depth : Nat) (st : State width)
  | ret (vals : List (Word width)) (st : State width)
  | stuck
  | outOfFuel

/-- The word an operand stands for in a frame; an immediate is taken modulo the width. -/
@[expose]
public def Operand.eval {width : Nat} (frame : Frame width) : Operand → Word width
  | .slot n => frame.slots n
  | .imm v => BitVec.ofNat width v

/-- The outcome of a call's result in the calling state, whose result words go to the slots
`dsts`. A result of the wrong number of words is stuck. -/
@[expose]
public def finishCall {width : Nat} (st : State width) (dsts : List Nat) :
    Option (CallOutcome width) → Outcome width
  | none => .stuck
  | some out =>
    if out.results.length = dsts.length then
      .normal
        { st with
          frame := st.frame.setAll dsts out.results, mem := out.mem, world := out.world }
    else .stuck

/-- Run one statement that has no substatements. -/
@[expose]
public def execSimple {width : Nat} (ctx : Ctx width) (st : State width) : Stmt → Outcome width
  | .skip => .normal st
  | .mov dst src => .normal { st with frame := st.frame.set dst (src.eval st.frame) }
  | .bin dst op lhs rhs =>
    .normal { st with frame := st.frame.set dst (op.eval (lhs.eval st.frame) (rhs.eval st.frame)) }
  | .frameAddr dst offset =>
    .normal { st with frame := st.frame.set dst (BitVec.ofNat width (st.frame.dataAddr + offset)) }
  | .load dst accessWidth addr offset =>
    match loadWord width st.mem accessWidth.bytes (effectiveAddr (addr.eval st.frame) offset) with
    | none => .stuck
    | some value => .normal { st with frame := st.frame.set dst value }
  | .store accessWidth addr offset src =>
    match
      storeWord st.mem accessWidth.bytes (effectiveAddr (addr.eval st.frame) offset)
        (src.eval st.frame) with
    | none => .stuck
    | some mem' => .normal { st with mem := mem' }
  | .call sym args dsts _ =>
    finishCall st dsts (ctx.env sym st.world (args.map (·.eval st.frame)) st.mem)
  | .syscall args dst =>
    finishCall st [dst]
      (ctx.syscalls.perform ctx.oracle st.world st.mem (args.map (·.eval st.frame)))
  | .ret vals => .ret (vals.map (·.eval st.frame)) st
  | .br depth => .branch depth st
  | .tick n => .normal { st with cost := st.cost + n }
  | _ => .stuck

/-- Run a statement with `fuel`, one unit for each nested statement and each iteration of a loop.
A `block` turns `br 0` from its body into falling through, a `loop` runs its body again on `br 0`
and is left when the body falls through, and both pass `br (d + 1)` outwards as `br d`. -/
@[expose]
public def exec {width : Nat} (ctx : Ctx width) : Nat → Stmt → State width → Outcome width
  | 0, _, _ => .outOfFuel
  | fuel + 1, .seq first second, st =>
    match exec ctx fuel first st with
    | .normal st' => exec ctx fuel second st'
    | other => other
  | fuel + 1, .ite cond thenBranch elseBranch, st =>
    if cond.eval st.frame = 0 then exec ctx fuel elseBranch st else exec ctx fuel thenBranch st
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

/-- What a whole run of a function leaves behind, which is data: what its caller sees, and cost. -/
public structure Returned (width : Nat) where
  /-- what the caller sees -/
  outcome : CallOutcome width
  /-- the cost units charged by the function's own `tick`s -/
  cost : Nat

/-- How a run of a whole function ends: it returned, it got stuck, or the fuel ran out. -/
public inductive RunResult (width : Nat) where
  | returned (out : Returned width)
  | stuck
  | outOfFuel

/-- The frame a function starts with: the argument words in slots `0` to `args.length - 1`, every
other slot zero, and the data block at `dataAddr`. -/
@[expose]
public def Frame.entry {width : Nat} (args : List (Word width)) (dataAddr : Nat) : Frame width :=
  { slots := fun k => args.getD k 0, dataAddr }

/-- Run a function on its argument words from `world` and `mem`, with its data block a fresh
region at `dataAddr` from entry to return. The run is stuck when a region of `mem` overlaps the
block, on a wrong number of words, a branch out of the body, or a missing result at its end. -/
@[expose]
public def Fn.run {width : Nat} (ctx : Ctx width) (fn : Fn) (fuel dataAddr : Nat) (world : World)
    (args : List (Word width)) (mem : Memory) : RunResult width :=
  if args.length ≠ fn.params then .stuck
  else
    match enterFrame mem dataAddr fn.dataBytes with
    | none => .stuck
    | some entryMem =>
      let st : State width :=
        { frame := Frame.entry args dataAddr, mem := entryMem, world, cost := 0 }
      match exec ctx fuel fn.body st with
      | .ret vals st' =>
        if vals.length = fn.results then
          .returned
            {
              outcome :=
                { results := vals, mem := leaveFrame st'.mem dataAddr fn.dataBytes,
                  world := st'.world },
              cost := st'.cost }
        else .stuck
      | .normal st' =>
        if fn.results = 0 then
          .returned
            {
              outcome :=
                { results := [], mem := leaveFrame st'.mem dataAddr fn.dataBytes,
                  world := st'.world },
              cost := st'.cost }
        else .stuck
      | .branch _ _ => .stuck
      | .stuck => .stuck
      | .outOfFuel => .outOfFuel

/-- Running a statement with more fuel gives the same outcome, unless the fuel ran out. The proof
is by induction on the fuel, with one case for each statement that recurses. -/
private theorem exec_fuel_succ {width : Nat} {ctx : Ctx width} {s : Stmt} {st : State width}
    (fuel : Nat) (h : exec ctx fuel s st ≠ .outOfFuel) :
    exec ctx (fuel + 1) s st = exec ctx fuel s st := by
  induction fuel generalizing s st with
  | zero => simp [exec] at h
  | succ n ih =>
    cases s with
    | ite c t e =>
      simp only [exec] at h ⊢
      split at h <;> split <;>
        first
        | contradiction
        | exact ih h
    | block body =>
      simp only [exec] at h ⊢
      rw [ih (s := body) (st := st) fun hc => by simp [hc] at h]
    | seq first _
    | loop first =>
      simp only [exec] at h ⊢
      rw [ih (s := first) (st := st) fun hc => by simp [hc] at h]
      split <;>
        first
        | rfl
        |
          exact
            ih
              (by
                simp [‹_›] at h
                exact h)
    | _ => rfl

/-- Running a statement with any more fuel gives the same outcome, unless the fuel ran out. -/
-- readability-allow: binders (public API called positionally by Backend/FlatLeakage.lean and Compile/LowerSimFresh.lean)
public theorem exec_fuel_mono {width : Nat} (ctx : Ctx width) (fuel extra : Nat) (s : Stmt)
    (st : State width) (h : exec ctx fuel s st ≠ .outOfFuel) :
    exec ctx (fuel + extra) s st = exec ctx fuel s st := by
  induction extra with
  | zero => rfl
  | succ k
    ih =>
    have hnot : exec ctx (fuel + k) s st ≠ .outOfFuel := by
      rw [ih]
      exact h
    rw [← Nat.add_assoc, exec_fuel_succ (fuel + k) hnot, ih]

end Millipede.Flat
