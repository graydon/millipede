module

public import Millipede.Meta.Derive
public import Millipede.Meta.Module
public import Millipede.Meta.Program
public import Millipede.Object.Ledger

/-!
# Tests of effectful normal forms and trace contracts

The functions here call externs, so each has a normal form over the run's context and the world.
`mp def` proves its `denote_eq` through its typed term. It also
proves its `spec` and `contract`, whose postconditions name the events each call appends, and its
`safe` from `spec` and `denote_eq`. `threeIfs` calls an extern in each of three `if`s in sequence,
which join, and what follows each join reads the world as the world before it followed by
events. `twoNumbers` reads `writeNumber`'s trace contract through `writeNumber.coreSpec` alone,
and `step` carries a word in a root it gives back. `loopWrite`, whose loop carries the world,
states no trace contract, and since a typed term covers its body it gets `ensures True` and a
normal form. So do `countLines`, which takes a count by exclusive reference, `countTwice`, which
passes it on by reference, and `countLocal`, which passes a field of a local variable.
The `#check`s fail when a theorem is not proved.

The suite catches a seeded bug: when the triple of an extern call said nothing of the name of
the extern its event records, the trace contracts of `step` and `writeNumber`, and so of
`twoNumbers`, stayed unproved and the `#check`s failed. Without `Guard.bindJoin_world_tracks`, `vcgen`
found no rule for what follows a join of `threeIfs`, whose `safe` and `contract` stayed unproved.
`wrongCount` states a false trace contract, and its `contract` stays unproved. When typed terms
did not cover reference parameters, `countLines` and `countTwice` had no normal form, and the
`#check` of `countLocal.safe` failed.
-/

set_option experimental.vcgen true

namespace Millipede.TestEffect

/-- A root of one word. This is data. -/
public structure Root where
  /-- the number of lines read -/
  lines : UInt64
  deriving Data

mp extern c "mp_readbyte"readByte (fd : UInt64) : UInt64

mp extern c "mp_writebyte"writeByte (fd : UInt64) (b : UInt64) : UInt64

mp extern syscall 60 exit (status : UInt64) : UInt64

mp def step (r : &mut Root) ensures
  events.length ≤ 2 ∧
    Trace.Always
      (fun e =>
        e.call.name = .cfn "mp_readbyte" ∨
          e.call.name = .cfn "mp_writebyte" ∨ e.call.name = .syscall 60)
      events :
  Unit := do
  let c := readByte 0
  if c > 255 then
    let _ := exit (r.lines % 256)
  else
    if c == 10 then
      r.lines := r.lines +% 1
    let _ := writeByte 1 c

mp def writeNumber (n : UInt64) ensures
  events.length = 4 ∧ Trace.Always (Trace.Calls (.cfn "mp_writebyte")) events : Unit := do
  let _ := writeByte 1 (48 +% (n / 100) % 10)
  let _ := writeByte 1 (48 +% (n / 10) % 10)
  let _ := writeByte 1 (48 +% n % 10)
  let _ := writeByte 1 10

mp def twoNumbers (n : UInt64) ensures events.length = 8 : Unit := do
  writeNumber n
  writeNumber (n +% 1)

mp def loopWrite (n : UInt64) : Unit := do
  for i in 0...<3 do
    let _ := writeByte 1 n

mp def threeIfs (x : UInt64) ensures True : Unit := do
  let mut a := x
  if a < 100 then
    let _ := writeByte 1 a
    a := a +% 1
  else
    a := a ^^^ 100
  if a < 137 then
    let _ := writeByte 1 a
    a := a +% 1
  else
    a := a ^^^ 137
  if a < 174 then
    let _ := writeByte 1 a
    a := a +% 1
  let _ := writeByte 1 a

mp def countLines (count : &mut UInt64) : Unit := do
  let c := readByte 0
  if c == 10 then
    count := count +% 1

mp def countTwice (count : &mut UInt64) : Unit := do
  countLines (&mut count)
  countLines (&mut count)

mp def countLocal (n : UInt64) : UInt64 := do
  let mut root : Root := ⟨n⟩
  countTwice (&mut root.lines)
  root.lines

#check (step.contract : step.Contract)

#check (step.safe : step.SafeGoal)

#check (step.denote_eq : step.DenoteEq)

#check (writeNumber.contract : writeNumber.Contract)

#check (twoNumbers.contract : twoNumbers.Contract)

#check (twoNumbers.safe : twoNumbers.SafeGoal)

#check (loopWrite.denote_eq : loopWrite.DenoteEq)

#check (loopWrite.contract : loopWrite.Contract)

#check (threeIfs.denote_eq : threeIfs.DenoteEq)

#check (threeIfs.safe : threeIfs.SafeGoal)

#check (threeIfs.contract : threeIfs.Contract)

#check (countLines.contract : countLines.Contract)

#check (countTwice.contract : countTwice.Contract)

#check (countLocal.contract : countLocal.Contract)

#check (countLocal.safe : countLocal.SafeGoal)

#guard_msgs (drop warning) in
set_option mp.proofHeartbeats 20000 in
public mp def wrongCount (n : UInt64) ensures events.length = 3 : Unit := do
  writeNumber n

/-- error: Unknown constant `Millipede.TestEffect.wrongCount.contract` -/
#guard_msgs in
#check wrongCount.contract

end Millipede.TestEffect

/-! ### MetaEvents -/

/-!
# Tests of event budgets

`hexOut` writes a byte as two hexadecimal digits, two events of `stdio.out`, and declares that
budget. `line` calls it under a branch and in a loop of eight iterations, so its inferred budget of
`stdio.out` is the larger branch, one event, plus eight times two, and `stdio` counts the same
events. `echoLine` reads one byte and calls `line`, so it has an event of `stdio.in` too, and its
budget of `stdio` counts both. A function that calls no extern has no budgets.

Each refusal is a seeded breach: a declared budget below the inferred one, either for a class the
body reaches through a loop or for a broader class that a declared budget of a narrower one does
not bound. The suite catches seeded bugs, which were checked by hand: when `Events.prefixes` gives
only the class itself, the guards on the budgets fail because `stdio` is missing and `tooNarrow` is
accepted. When `Exp.eventBound` adds a loop's body once instead of multiplying it by the loop's
bound, the proof of `Core.Exp.eval_count_le` fails.
-/

namespace Millipede.TestEvents

mp extern c "mp_writebyte"putByte (fd : UInt64) (b : UInt64) effects [stdio.out] : UInt64

mp extern c "mp_readbyte"getByte (fd : UInt64) effects [stdio.in] : UInt64

mp def hexDigit (d : UInt64) : UInt64 := if d < 10 then (d % 10) + 48 else (d % 16) + 87

mp def hexOut (out : &Cap "stdio.out") (b : UInt64) events [stdio.out ≤ 2] : Unit := do
  let _ := putByte 1 (hexDigit (b / 16 % 16))
  let _ := putByte 1 (hexDigit (b % 16))

mp def line (out : &Cap "stdio.out") (flag : Bool) : Unit := do
  if flag then
    let _ := putByte 1 35
  for i in (0 : UInt64)...<8 do
    hexOut (&out) i

mp def echoLine (io : &Cap "stdio") : Unit := do
  let c := getByte 0
  let out : Cap "stdio.out" := Cap.narrow io
  line (&out) (c == 10)
  let ⟨_⟩ := out

example : hexDigit.budgets = [] :=
  rfl

example : hexOut.budgets = [("stdio.out", 2), ("stdio", 2)] :=
  rfl

example : line.budgets = [("stdio", 17), ("stdio.out", 17)] :=
  rfl

example : echoLine.budgets = [("stdio", 18), ("stdio.in", 1), ("stdio.out", 17)] :=
  rfl

example : line.EventsLe :=
  line.events_le

/-- error: the declared budget 4 of `stdio.out` events is below the inferred bound 32 -/
#guard_msgs in
mp def amplify (out : &Cap "stdio.out") events [stdio.out ≤ 4] : Unit := do
  for i in (0 : UInt64)...<16 do
    hexOut (&out) i

/-- error: the declared budget 1 of `stdio` events is below the inferred bound 2 -/
#guard_msgs in
mp def tooNarrow (out : &Cap "stdio.out") events [stdio.out ≤ 2, stdio ≤ 1] : Unit := do
  hexOut (&out) 7

end Millipede.TestEvents

/-! ### MetaCaps -/

/-!
# Tests of effect sets and capabilities

`putByte` is an extern of the class `stdio.out` and `getByte` one of `stdio.in`, so a function
calls `putByte` only when it holds a token whose class covers `stdio.out`. `say` holds one and
states a trace contract, which `mp def` proves with the token erased: its Core signature takes
only the byte. `greet` derives a `stdio.out` token from a `stdio` token with `stdoutOf`, an
ordinary function that calls `Cap.narrow`, and drops it when done. A caller that declares the
effect set `[stdio]` may call `greet`, and one that declares `[net]` is refused.

Each refusal below is a seeded breach: calling a gated extern without a token, calling a callee
outside the declared effect set, building a token, narrowing to a class the token does not cover,
keeping one in a structure, and dropping, copying or reusing a token. Deleting the check in
`Meta/Capability.lean` that refuses each of the first five makes its `#guard_msgs` fail, and
deleting the instance `Linear (Cap cls)` makes the last three fail. The last test applies
`Core.Fn.meaning_appendsOnly` to a Core function that calls an extern, and fails when the lemma
says nothing of the extern's events.
-/

namespace Millipede.TestCaps

mp extern c "mp_writebyte"putByte (fd : UInt64) (b : UInt64) effects [stdio.out] : UInt64

mp extern c "mp_readbyte"getByte (fd : UInt64) effects [stdio.in] : UInt64

mp def say (out : &Cap "stdio.out") (b : UInt64) ensures
  Trace.Always (Trace.Calls (.cfn "mp_writebyte")) events : Unit := do
  let _ := putByte 1 b

mp def stdoutOf (io : &Cap "stdio") : Cap "stdio.out" := Cap.narrow io

public mp def greet (io : &Cap "stdio") : Unit := do
  let out := stdoutOf (&io)
  say (&out) 104
  say (&out) 105
  let ⟨_⟩ := out

mp def echo (io : &Cap "stdio") effects [stdio] : Unit := do
  let c := getByte 0
  greet (&io)

-- the tokens are erased: the Core signatures take only data
example : say.sig = { params := [.u64], result := .unit } :=
  rfl

example : stdoutOf.sig = { params := [], result := .unit } :=
  rfl

#check (say.contract : say.Contract)

/--
error: `Millipede.TestCaps.sneaky` calls `Millipede.TestCaps.putByte`, an extern of class `stdio.out`, without a capability of that class; a function holds the capabilities it takes as parameters `Cap c` or `&Cap c`
-/
#guard_msgs in
public mp def sneaky (b : UInt64) : Unit := do
  let _ := putByte 1 b

/--
error: `Millipede.TestCaps.reader` calls `Millipede.TestCaps.getByte`, an extern of class `stdio.in`, without a capability of that class; a function holds the capabilities it takes as parameters `Cap c` or `&Cap c`
-/
#guard_msgs in
public mp def reader (out : &Cap "stdio.out") : UInt64 := getByte 0

/--
error: `Millipede.TestCaps.quiet` calls `Millipede.TestCaps.greet`, of effect `stdio.out`, which is outside the effect set [net] that `Millipede.TestCaps.quiet` declares
-/
#guard_msgs in
public mp def quiet (io : &Cap "stdio") effects [net] : Unit := greet (&io)

/-- error: a capability is never built; `mp program` grants it and `Cap.narrow` derives it -/
#guard_msgs in
mp def forge (b : UInt64) : Unit := do
  let out : Cap "stdio.out" := ⟨()⟩
  say (&out) b
  let ⟨_⟩ := out

/--
error: a capability of class `stdio.out` does not cover the class `stdio`, so `Cap.narrow` cannot derive it
-/
#guard_msgs in
mp def widen (out : &Cap "stdio.out") : Cap "stdio" := Cap.narrow out

/--
error: the linear value of `out`, of type Cap "stdio.out", is never used
-/
#guard_msgs in
mp def leak (io : &Cap "stdio") : Unit := do
  let out := stdoutOf (&io)
  say (&out) 104

/-- error: `out` is used after it was moved -/
#guard_msgs in
mp def twice (io : &Cap "stdio") : Unit := do
  let out := stdoutOf (&io)
  let copy := out
  let ⟨_⟩ := copy
  let ⟨_⟩ := out

/-- error: `out` is used after it was taken apart -/
#guard_msgs in
mp def afterDrop (io : &Cap "stdio") : Unit := do
  let out := stdoutOf (&io)
  let ⟨_⟩ := out
  say (&out) 104

/-- A structure that would keep a token. It has no layout, because a token has none, so it is
refused before the check of where tokens may be kept. -/
public structure Holder where
  /-- the token -/
  out : Cap "stdio.out"

/--
error: `Millipede.TestCaps.Holder` has no `Data` instance; its module derives one with `deriving Data`
-/
#guard_msgs in
mp def keep (h : &Holder) : Unit := ()

/-! ## What an effect set means -/

/-- A Core function that calls the extern `mp_writebyte` once. -/
def writeOnce : Core.Fn :=
  { name := "writeOnce", sig := { params := [], result := .u64 },
    body :=
      .call (.externC "mp_writebyte") { params := [.u64, .u64], result := .u64 }
        [.lit .u64 1, .lit .u64 65] }

/-- `writeOnce` appends only calls of `mp_writebyte`, so no event of any other class. -/
example (ctx : Core.Ctx) (world : World) (r : Core.CallResult)
    (called : writeOnce.meaning ctx [] world = some r) :
    ∃ events, r.world = world ++ events ∧ Trace.Always (Trace.Calls (.cfn "mp_writebyte")) events :=
  Core.Fn.meaning_appendsOnly (allowed := (· = .cfn "mp_writebyte")) ⟨ctx, writeOnce, [], world⟩
    (fun _ member => by simp [writeOnce, Core.Exp.callees] at member)
    (fun _ member => by simpa [writeOnce, Core.Exp.externs] using member) called

end Millipede.TestCaps

/-! ### MetaTraceContract -/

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

namespace Millipede.Tests.TraceContract

mp extern c "mp_tc_digit"digit (fd : UInt64) stack 32 cost 64 ensures result < 10 : UInt64

mp extern c "mp_tc_put"put (b : UInt64) stack 32 cost 64 : Unit

mp def twoDigits ensures Trace.Always digit.Assumption events → result < 20 : UInt64 := do
  let a := digit 0
  let b := digit 0
  a +% b

#check (twoDigits.contract : twoDigits.Contract)

/-- error: the result of an extern with a contract is a word, a byte or `Unit` -/
#guard_msgs in
mp extern c "mp_tc_size"size (fd : UInt64) ensures result < 10 : usize

/-- The root of `counter`. This is data. -/
public structure Root where
  /-- the number of steps -/
  steps : UInt64
  deriving Data

public mp def countInit (r : &mut Root) ensures
  events.length = 1 ∧ Trace.Always (Trace.Calls (.cfn "mp_tc_put")) events : Unit := do
  r.steps := 0
  let _ := put 0

public mp def countStep (r : &mut Root) ensures
  events.length = 1 ∧ Trace.Always (Trace.Calls (.cfn "mp_tc_put")) events : Unit := do
  r.steps := r.steps +% 1
  let _ := put 1

mp program counter(root : Root) init countInit step countStep trace
  (fun _ t => Trace.Always (Trace.Calls (.cfn "mp_tc_put")) t) invariant fun _ => True

example : counter.TraceObligations where
  establishes _ _ _ _ _ _ post := post.2
  preserves _ _ _ _ _ before _ _ post := Trace.always_append.mpr ⟨before, post.2⟩
  enables _ _ _ := trivial

-- the program's assumptions are the contracts of the externs its code may call, so `digit`'s,
-- which it imports but never calls, is not among them, and `put` states none
example (e : Event) : counter.Assumed e ↔ True :=
  Iff.rfl

mp extern c "mp_tc_in"readIn (fd : UInt64) effects [tc.input] stack 32 cost 64 ensures result < 10 :
  UInt64

public mp def readInit (r : &mut Root) (io : &Cap "tc") effects [tc] : Unit := do
  r.steps := readIn 0

mp program reader(root : Root) init readInit step readInit invariant fun _ => True

-- a step of class `tc` may call an extern of class `tc.input`, so its contract is assumed
example (e : Event) : reader.Assumed e ↔ readIn.Assumption e :=
  Iff.rfl

public mp def pureInit (r : &mut Root) : Unit := do
  r.steps := 0

/--
error: a trace invariant needs `Millipede.Tests.TraceContract.pureInit` to call an extern and state its trace contract
-/
#guard_msgs in
mp program pureCounter(root : Root) init pureInit step countStep trace (fun _ _ => True) invariant
  fun _ => True

/-- An event of a call of `name`. -/
def ev (name : String) : Event :=
  ⟨⟨.cfn name, [], []⟩, default⟩

/-- A monitor that alternates `a` and `b`, starting with `a`. -/
def toggle : Trace.Monitor Bool where
  start := false
  step seen e :=
    if e.call.name = .cfn "a" then (if seen then none else some true)
    else if e.call.name = .cfn "b" then (if seen then some false else none) else none

example : toggle.Accepts [ev "a", ev "b", ev "a"] :=
  ⟨true, rfl⟩

example : ¬toggle.Accepts [ev "b"] := by simp [Trace.Monitor.Accepts, toggle, ev]

example : toggle.Accepts [ev "a"] :=
  toggle.accepts_prefixClosed _ _ ⟨[ev "b"], rfl⟩ ⟨false, rfl⟩

mp extern c "mp_tc_a"sendA (x : UInt64) stack 32 cost 64 : Unit

mp extern c "mp_tc_b"sendB (x : UInt64) stack 32 cost 64 : Unit

/-- A monitor that pairs each call of `mp_tc_a` with a call of `mp_tc_b` after it; its state says
whether an `a` waits for its `b`. -/
def pairs : Trace.Monitor Bool where
  start := false
  step waiting e :=
    if e.call.name = .cfn "mp_tc_a" ∧ waiting = false then some true
    else if e.call.name = .cfn "mp_tc_b" ∧ waiting = true then some false else none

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

example : Trace.Previously (Trace.Calls (.cfn "b")) [ev "a", ev "b"] :=
  ⟨ev "b", rfl, rfl⟩

example : ¬Trace.Previously (Trace.Calls (.cfn "b")) [ev "b", ev "a"] := by
  simp [Trace.Previously, Trace.Calls, ev]

example :
    Trace.Since (Trace.Calls (.cfn "b")) (Trace.Calls (.cfn "a"))
      ([ev "a", ev "b"] ++ [ev "b"]) := by
  rw [Trace.since_append_single]
  exact .inr ⟨⟨[], ev "a", [ev "b"], rfl, rfl, by simp [Trace.Calls, ev]⟩, rfl⟩

-- the ledger lists an extern's contract with its statement
#guard
  ((Ledger.Ledger.mk "p" "p.run" 0 [] [] [] none "" none none []
            [⟨"mp_tc_digit (digit)", "result < 10"⟩]).render.splitOn
        "extern contract: mp_tc_digit (digit): result < 10").length ==
    2

end Millipede.Tests.TraceContract
