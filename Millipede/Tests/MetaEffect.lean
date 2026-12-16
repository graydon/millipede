module

public import Millipede.Meta.Derive
public import Millipede.Meta.Module
public import Millipede.Meta.Program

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

mp extern c "mp_readbyte" readByte (fd : UInt64) : UInt64
mp extern c "mp_writebyte" writeByte (fd : UInt64) (b : UInt64) : UInt64
mp extern syscall 60 exit (status : UInt64) : UInt64

mp def step (r : &mut Root) ensures events.length ≤ 2 ∧
    Trace.Always (fun e => e.call.name = .cfn "mp_readbyte" ∨ e.call.name = .cfn "mp_writebyte" ∨
      e.call.name = .syscall 60) events : Unit := do
  let c := readByte 0
  if c > 255 then
    let _ := exit (r.lines % 256)
  else
    if c == 10 then r.lines := r.lines +% 1
    let _ := writeByte 1 c

mp def writeNumber (n : UInt64) ensures events.length = 4 ∧
    Trace.Always (Trace.Calls (.cfn "mp_writebyte")) events : Unit := do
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
  if c == 10 then count := count +% 1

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
