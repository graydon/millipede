module

public import Millipede.Meta.Derive
public import Millipede.Meta.Module
public import Millipede.Meta.Program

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

set_option experimental.vcgen true

namespace Millipede.TestEvents

mp extern c "mp_writebyte" putByte (fd : UInt64) (b : UInt64) effects [stdio.out] : UInt64
mp extern c "mp_readbyte" getByte (fd : UInt64) effects [stdio.in] : UInt64

mp def hexDigit (d : UInt64) : UInt64 :=
  if d < 10 then (d % 10) + 48 else (d % 16) + 87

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

example : hexDigit.budgets = [] := rfl
example : hexOut.budgets = [("stdio.out", 2), ("stdio", 2)] := rfl
example : line.budgets = [("stdio", 17), ("stdio.out", 17)] := rfl
example : echoLine.budgets = [("stdio", 18), ("stdio.in", 1), ("stdio.out", 17)] := rfl
example : line.EventsLe := line.events_le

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
