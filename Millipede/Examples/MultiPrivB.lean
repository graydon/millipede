module

public import Millipede.Examples.MultiPrivA

/-!
# An importer of a module with private functions

`MultiPrivB` imports `MultiPrivA` and calls its public functions. It can neither call nor name a
private function of `MultiPrivA`, whether private by its `private` mark or by default, nor any of
the declarations generated for one, which the `#guard_msgs` below check. The program `privDigits`
exits with the status that `countDigits` computes from the bytes `5` and `7`, through the private
`digitVal`, which `scripts/test-multimodule.sh` links and runs.
-/

set_option experimental.vcgen true

namespace Millipede.Examples.MultiPrivB

open Millipede.Examples.MultiPriv

mp extern syscall 60 exit (status : UInt64) : UInt64

/--
error: `digitVal` is not a Millipede function; only functions defined with `mp def` or `mp extern` before this one are called
-/
#guard_msgs in
mp def callsPrivate (c : UInt64) : UInt64 := digitVal c

/--
error: `isSep` is not a Millipede function; only functions defined with `mp def` or `mp extern` before this one are called
-/
#guard_msgs in
mp def callsPrivateInline (c : UInt64) : Bool := isSep c

/--
error: `privateInSection` is not a Millipede function; only functions defined with `mp def` or `mp extern` before this one are called
-/
#guard_msgs in
mp def callsPrivateInSection (c : UInt64) : UInt64 := privateInSection c

mp def callsInSection (c : UInt64) : UInt64 := inSection c

/-- error: Unknown identifier `digitVal.spec` -/
#guard_msgs in
example := digitVal.spec

/-- error: Unknown identifier `Millipede.Examples.MultiPriv.digitVal.Post` -/
#guard_msgs in
#check (Millipede.Examples.MultiPriv.digitVal.Post)

/-- The root of `privDigits`, which holds nothing it uses. This is data. -/
public structure PrivRoot where
  /-- unused -/
  unused : UInt64
  deriving Data

mp def privInit (r : &mut PrivRoot) : Unit := do
  r.unused := 0

mp def privStep (r : &mut PrivRoot) ensures events.length ≤ 1 : Unit := do
  let _ := exit (twice (countDigits 0x3735))

mp program privDigits units [Millipede.Examples.MultiPrivA]
  (root : PrivRoot) init privInit step privStep invariant fun _ => True

end Millipede.Examples.MultiPrivB

mp unit
