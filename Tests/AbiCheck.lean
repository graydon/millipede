module

public import Millipede.Meta.EmitMod
public import Millipede.Object.ModuleC
public import Tests.Abi.Lib
public import Tests.Abi.Wide
meta import Millipede.Meta.EmitMod
meta import Millipede.Object.ModuleC
meta import Tests.Abi.Lib
meta import Tests.Abi.Wide

@[expose] public section

/-!
# The objects of the calling-convention check

`#mp_emit_mod` declares the sources of Tests/Abi/Lib.lean and Tests/Abi/Wide.lean, `Mod.build`
compiles each, and `Mod.object` writes each that compiles as a relocatable object to .lake/test-abi,
where scripts/check/abi-check.sh links them with the C harness Tests/abicheck/harness.c.
-/

#mp_emit_mod ".lake/test-abi/units" for Tests.Abi.Lib
#mp_emit_mod ".lake/test-abi/units" for Tests.Abi.Wide

namespace Millipede.Tests.AbiCheck

open Millipede

/-- The object of module `m`, or the compiler's message. -/
def objectOf (m : ModSrcI) : Except String ByteArray := do Mod.object (← Mod.build {} m)

/-- info: Except.ok () -/
#guard_msgs in
#eval (objectOf Tests.Abi.Lib.modSrcI).map fun _ => ()

-- A call between modules passes no argument word on the stack, so the compile refuses the exports
-- of seven words or more, and scripts/check/abi-check.sh reports the deviation.
/-- info: Except.error "module Millipede.Tests.Abi.Wide.w7: export Millipede.Tests.Abi.Wide.w7 takes 7 argument words, above the six that a call between modules passes" -/
#guard_msgs in
#eval (objectOf Tests.Abi.Wide.modSrcI).map fun _ => ()

-- The objects are written for scripts/check/abi-check.sh.
/-- info: true -/
#guard_msgs in
#eval show IO Bool from do
  IO.FS.createDirAll ".lake/test-abi"
  for (n, m) in [("lib", Tests.Abi.Lib.modSrcI), ("wide", Tests.Abi.Wide.modSrcI)] do
    if let .ok bs := objectOf m then IO.FS.writeBinFile s!".lake/test-abi/{n}.o" bs
  return true

end Millipede.Tests.AbiCheck
