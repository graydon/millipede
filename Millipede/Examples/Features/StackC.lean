module

public import Millipede.Examples.Features.StackB

/-!
# A program that evaluates postfix arithmetic on a stack of words

`stack` is linked from three modules. Its root holds a postfix expression of eight tokens and a
`Stack UInt64 32`. `init` writes the expression `3 4 + 5 * 2 +`, whose tokens are numbers, the
operators `ADD` and `MUL`, and the filler `NOP`. `step` evaluates it with `tryPush`, `pop`,
`push`, `size` and `peek` of `StackB` at `UInt64` and 32, and exits with the value on top, 37.
This module calls only those five instances. At the link the driver finds that the instance of
`push` calls `put` of `StackA` at an array of 32 words, so it compiles that instance in `StackA`'s
unit and the others in `StackB`'s. `scripts/test-multimodule.sh` links the program and runs it.
-/

set_option experimental.vcgen true
set_option mp.targets "x86_64-linux aarch64-linux riscv64-linux arm64-macos x86_64-windows"

namespace Millipede.Examples.Stack

/-- The root of `stack`: the expression and the stack that evaluates it. This is data. -/
public structure RpnRoot where
  /-- the tokens of the expression in postfix order -/
  code : Arr UInt64 8
  /-- the values computed so far -/
  stack : Stack UInt64 32
  deriving Data

mp extern syscall 60 rpnExit (status : UInt64) : UInt64

public mp def rpnInit (r : &mut RpnRoot) : Unit := do
  r.code[0] := 3
  r.code[1] := 4
  r.code[2] := 1000001
  r.code[3] := 5
  r.code[4] := 1000002
  r.code[5] := 2
  r.code[6] := 1000001
  r.code[7] := 1000000

-- apply the operator `op`, `ADD` (1000001) or `MUL` (1000002), to the two values on top of the
-- stack, or leave a stack of fewer than two values as it is
mp def apply (s : &mut (Stack UInt64 32)) (op : UInt64) : Unit := do
  if 2 ≤ size (&s) then
    let b := pop (&mut s)
    let a := pop (&mut s)
    if op == 1000001 then
      push (&mut s) (a +% b)
    else
      push (&mut s) (a *% b)

public mp def rpnStep (r : &mut RpnRoot) ensures Trace.Always (Trace.Calls (.syscall 60)) events :
    Unit := do
  for i in 0...<8 do
    let t := r.code[i]
    if t == 1000001 then
      apply (&mut r.stack) t
    else if t == 1000002 then
      apply (&mut r.stack) t
    else if t != 1000000 then
      let _ := tryPush (&mut r.stack) t
  let v := if 0 < size (&r.stack) then peek (&r.stack) else 0
  let _ := rpnExit v

mp program stack units [Millipede.Examples.Features.StackA, Millipede.Examples.Features.StackB]
  (root : RpnRoot) init rpnInit step rpnStep invariant fun _ => True

end Millipede.Examples.Stack

mp unit
