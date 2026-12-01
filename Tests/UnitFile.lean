module

public import Millipede.Top.Examples
public import Millipede.Meta.Emit
meta import Millipede.Top.Examples
meta import Millipede.Meta.Emit

@[expose] public section

/-!
# Tests for the compilation unit and its file

The frontend writes a unit file and the backend compiles it, so this suite checks the file in
both directions. The unit files of the registry's programs read back as the units written, and
the reader refuses an empty file, a file of another format, a truncated file, a file with bytes
after the unit, an unknown version and a string that is not UTF-8, each with its message.

`unitProg` is a program that exists only here. Building this file writes its unit file
`.lake/test-unitfile-prog.mpu` with `#mp_emit` and its images `.lake/test-unitfile-prog-x64` and
`.lake/test-unitfile-prog-a64` with `#mp_compile`. `scripts/check/unit-check.sh` compiles the unit
file with `mpc`, requires the bytes of these images, and runs them. `#mp_emit` refuses a program
without a proof of its safety and an unknown target, as `#mp_compile` does.
-/

namespace Millipede.Tests.UnitFile

open Millipede

mp extern "write" uWrite (fd : UInt64) (buf : Bytes) : UInt64
mp extern noreturn "exit" uExit (code : UInt64) : UInt64

mp def uInit : UInt64 := 7

mp def uStep (s : UInt64) : UInt64 :=
  let _w := uWrite 1 "unit\n"
  if s == 9 then
    let _x := uExit 17
    s
  -- the step in state 9 exits, so `s + 1` never wraps
  else s +% 1

/-- A reactor that writes `unit\n` in each of its states 7, 8 and 9 and exits with status 17 in
state 9. -/
def unitProg : Program := ⟨Ty.u64, uInit.exp, uStep.exp⟩

theorem unitProg.safe : unitProg.Safe := Program.safe_of_total _ (by decide) (by decide)

#guard_msgs (drop info) in
#mp_emit unitProg ".lake/test-unitfile-prog.mpu"

#guard_msgs (drop info) in
#mp_compile unitProg ".lake/test-unitfile-prog-x64"

#guard_msgs (drop info) in
#mp_compile unitProg ".lake/test-unitfile-prog-a64" "arm64-linux"

/-- info: true -/
#guard_msgs in
#eval show IO Bool from do
  let .ok u ← CompUnit.readFile ".lake/test-unitfile-prog.mpu" | return false
  return u.name == "Millipede.Tests.UnitFile.unitProg" &&
    u.safeThm == "Millipede.Tests.UnitFile.unitProg.safe" &&
    u.secs.map (·.target) == ["x64-linux", "arm64-linux", "x64-windows", "arm64-macos", "rv64-linux"] && u.externs == ["write", "exit"]

/-! ## Refusals of `#mp_emit` -/

/-- A program with no safety proof. -/
def noSafe : Program := unitProg

/-- error: refused: `Millipede.Tests.UnitFile.noSafe.safe` is not proved. `compile_sound` needs `Millipede.Tests.UnitFile.noSafe.Safe`, so an image of `Millipede.Tests.UnitFile.noSafe` would carry no guarantee. -/
#guard_msgs in
#mp_emit noSafe ".lake/test-unitfile-nosafe.mpu"

/-- error: unknown target 'arm65' (known: x64-linux, arm64-linux, x64-windows, arm64-macos, rv64-linux) -/
#guard_msgs in
#mp_emit unitProg ".lake/test-unitfile-arm65.mpu" "arm65"

/-- info: false -/
#guard_msgs in
#eval do return (← System.FilePath.pathExists ".lake/test-unitfile-nosafe.mpu") ||
  (← System.FilePath.pathExists ".lake/test-unitfile-arm65.mpu")

/-! ## Round trips and refusals of the reader -/

/-- The units of the registry, for both targets. -/
def units : List CompUnit := Examples.registry.map fun e => (e.unitOf {} targets).force

#guard units.all fun u => UnitFile.read (UnitFile.write u) == .ok u

/-- The message with which the reader refuses `bs`, or the empty string when it accepts them. -/
def refusal (bs : List UInt8) : String :=
  match UnitFile.read bs with
  | .ok _ => ""
  | .error e => e

/-- The file of the first unit of the registry. -/
def file : List UInt8 := match units with
  | u :: _ => UnitFile.write u
  | [] => []

#guard refusal file == ""
#guard refusal [] == "unit file: not a unit file (no MPU header)"
#guard refusal (0x7F :: file.drop 1) == "unit file: not a unit file (no MPU header)"
#guard refusal file.dropLast == "unit file: truncated"
#guard refusal (file ++ [0]) == "unit file: bytes after the unit"
-- version 127, one byte, is newer than any version this compiler reads
#guard refusal (UnitFile.magic ++ [127] ++ file.drop 5) ==
  s!"unit file: version 127, but this compiler reads version {UnitFile.version}"
-- the name `exit42` is the first field: its first byte made invalid UTF-8
#guard refusal (file.take 6 ++ [0xFF] ++ file.drop 7) == "unit file: a string that is not UTF-8"
-- a word of 2^64 is refused
#guard (UnitFile.decU64 (UnitFile.encNat UInt64.size [])).toBool == false

/-! ## The reader that `mpc` runs

`UnitFile.readBytes` reads a byte array in place, and it gives the result of `read` on every
input: the units of the registry, and each of the files above that the reader refuses. -/

#guard units.all fun u => UnitFile.readBytes (UnitFile.writeBytes u) == .ok u

#guard [file, [], 0x7F :: file.drop 1, file.dropLast, file ++ [0],
    UnitFile.magic ++ [3] ++ file.drop 5, file.take 6 ++ [0xFF] ++ file.drop 7].all fun bs =>
  (UnitFile.readBytes ⟨bs.toArray⟩).toOption.isSome == (UnitFile.read bs).toOption.isSome &&
  (match UnitFile.readBytes ⟨bs.toArray⟩, UnitFile.read bs with
    | .error a, .error b => a == b
    | _, _ => true)

end Millipede.Tests.UnitFile
