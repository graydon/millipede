module

public import Millipede.Meta.Derive
public import Millipede.Meta.Module
public import Millipede.Meta.Program
public import Millipede.Object.Ledger

/-!
# Tests of extern contracts, trace invariants and monitors

`digit` declares a contract, that its result is below 10, which is an assumption about the world.
`twoDigits` reads it through the triple of each call: where every event of the call meets
`digit.Assumption`, the sum of two digits is below 20. A contract over a result whose number
depends on the width, a `usize`, is refused.

`counter` is a reactor whose trace invariant says that it only writes, and whose obligations are
proved from the contracts of `countInit` and `countStep`. A trace invariant over an `init` that
calls no extern is refused, since such a function has no trace contract.

`toggle` is a monitor over two names, which accepts `a b a` and not `b`, and whose acceptance is
closed under prefixes. `pairUp` states in its contract that the monitor `pairs` runs over its
events from the state before to the state after, and the automation proves it, as it proves the
same of `pairTwice`, which calls `pairUp` twice. The past-time operators read the last event of a
trace. The ledger lists an extern's contract with its statement.

The suite catches a seeded bug, which was checked by hand: when `Proofs.externTriple` leaves out
the conjunct of an extern's contract, `twoDigits.contract` stays unproved and its `#check` fails.
-/

set_option experimental.vcgen true

namespace Millipede.Tests.TraceContract

mp extern c "mp_tc_digit" digit (fd : UInt64) stack 32 cost 64 ensures result < 10 : UInt64
mp extern c "mp_tc_put" put (b : UInt64) stack 32 cost 64 : Unit

mp def twoDigits ensures Trace.Always digit.Assumption events → result < 20 : UInt64 := do
  let a := digit 0
  let b := digit 0
  a +% b

#check (twoDigits.contract : twoDigits.Contract)

/-- error: the result of an extern with a contract is a word, a byte or `Unit` -/
#guard_msgs in
mp extern c "mp_tc_size" size (fd : UInt64) ensures result < 10 : usize

/-- The root of `counter`. This is data. -/
public structure Root where
  /-- the number of steps -/
  steps : UInt64
  deriving Data

public mp def countInit (r : &mut Root) ensures events.length = 1 ∧
    Trace.Always (Trace.Calls (.cfn "mp_tc_put")) events : Unit := do
  r.steps := 0
  let _ := put 0

public mp def countStep (r : &mut Root) ensures events.length = 1 ∧
    Trace.Always (Trace.Calls (.cfn "mp_tc_put")) events : Unit := do
  r.steps := r.steps +% 1
  let _ := put 1

mp program counter (root : Root) init countInit step countStep
  trace (fun _ t => Trace.Always (Trace.Calls (.cfn "mp_tc_put")) t) invariant fun _ => True

example : counter.TraceObligations where
  establishes _ _ _ _ _ _ post := post.2
  preserves _ _ _ _ _ before _ _ post := Trace.always_append.mpr ⟨before, post.2⟩
  enables _ _ _ := trivial

-- the program's assumptions are the contracts of the externs its code may call, so `digit`'s,
-- which it imports but never calls, is not among them, and `put` states none
example (e : Event) : counter.Assumed e ↔ True := Iff.rfl

mp extern c "mp_tc_in" readIn (fd : UInt64) effects [tc.input] stack 32 cost 64
  ensures result < 10 : UInt64

public mp def readInit (r : &mut Root) (io : &Cap "tc") effects [tc] : Unit := do
  r.steps := readIn 0

mp program reader (root : Root) init readInit step readInit invariant fun _ => True

-- a step of class `tc` may call an extern of class `tc.input`, so its contract is assumed
example (e : Event) : reader.Assumed e ↔ readIn.Assumption e := Iff.rfl

public mp def pureInit (r : &mut Root) : Unit := do
  r.steps := 0

/--
error: a trace invariant needs `Millipede.Tests.TraceContract.pureInit` to call an extern and state its trace contract
-/
#guard_msgs in
mp program pureCounter (root : Root) init pureInit step countStep
  trace (fun _ _ => True) invariant fun _ => True

/-- An event of a call of `name`. -/
def ev (name : String) : Event := ⟨⟨.cfn name, [], []⟩, default⟩

/-- A monitor that alternates `a` and `b`, starting with `a`. -/
def toggle : Trace.Monitor Bool where
  start := false
  step seen e :=
    if e.call.name = .cfn "a" then (if seen then none else some true)
    else if e.call.name = .cfn "b" then (if seen then some false else none)
    else none

example : toggle.Accepts [ev "a", ev "b", ev "a"] := ⟨true, rfl⟩
example : ¬toggle.Accepts [ev "b"] := by simp [Trace.Monitor.Accepts, toggle, ev]
example : toggle.Accepts [ev "a"] :=
  toggle.accepts_prefixClosed _ _ ⟨[ev "b"], rfl⟩ ⟨false, rfl⟩

mp extern c "mp_tc_a" sendA (x : UInt64) stack 32 cost 64 : Unit
mp extern c "mp_tc_b" sendB (x : UInt64) stack 32 cost 64 : Unit

/-- A monitor that pairs each call of `mp_tc_a` with a call of `mp_tc_b` after it; its state says
whether an `a` waits for its `b`. -/
def pairs : Trace.Monitor Bool where
  start := false
  step waiting e :=
    if e.call.name = .cfn "mp_tc_a" ∧ waiting = false then some true
    else if e.call.name = .cfn "mp_tc_b" ∧ waiting = true then some false
    else none

-- the automation steps the monitor over the events of each path, one pair or two
mp def pairUp (n : UInt64) ensures pairs.run false events = some false : Unit := do
  let _ := sendA n
  let _ := sendB n
  if n == 0 then
    let _ := sendA n
    let _ := sendB n

-- and joins the runs over the events of two calls
mp def pairTwice ensures pairs.run false events = some false : Unit := do
  pairUp 0
  pairUp 1

#check (pairTwice.contract : pairTwice.Contract)

example : Trace.Previously (Trace.Calls (.cfn "b")) [ev "a", ev "b"] := ⟨ev "b", rfl, rfl⟩
example : ¬Trace.Previously (Trace.Calls (.cfn "b")) [ev "b", ev "a"] := by
  simp [Trace.Previously, Trace.Calls, ev]
example : Trace.Since (Trace.Calls (.cfn "b")) (Trace.Calls (.cfn "a"))
    ([ev "a", ev "b"] ++ [ev "b"]) := by
  rw [Trace.since_append_single]
  exact .inr ⟨⟨[], ev "a", [ev "b"], rfl, rfl, by simp [Trace.Calls, ev]⟩, rfl⟩

-- the ledger lists an extern's contract with its statement
#guard ((Ledger.Ledger.mk "p" "p.run" 0 [] [] [] none "" none none []
    [⟨"mp_tc_digit (digit)", "result < 10"⟩]).render.splitOn
  "extern contract: mp_tc_digit (digit): result < 10").length == 2

end Millipede.Tests.TraceContract
