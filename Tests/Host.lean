module

@[expose] public section

/-!
# Running images on the host

A test that runs an image runs it natively when the host has the image's architecture and under
qemu-user otherwise, as `scripts/host.sh` does for the scripts. The emulator is also what logs the
registers for the stack checks, so `qemu` names it for either architecture. The variables
`QEMU_X64` and `QEMU_A64` that `scripts/host.sh` exports override the names.
-/

namespace Millipede.Tests.Host

/-- The two architectures whose images the tests run. -/
inductive Arch where
  | x64
  | a64

/-- Whether the host runs images of `a` natively. -/
def native : Arch → Bool
  | .x64 => (System.Platform.target.splitOn "x86_64").length > 1
  | .a64 => (System.Platform.target.splitOn "aarch64").length > 1

/-- The qemu-user command for `a`: `$QEMU_X64` or `$QEMU_A64` when set, else `~/tools/bin/qemu-…`
when that exists, else the plain name, looked up on `PATH`. -/
def qemu (a : Arch) : IO String := do
  let (var, name) := match a with
    | .x64 => ("QEMU_X64", "qemu-x86_64")
    | .a64 => ("QEMU_A64", "qemu-aarch64")
  if let some q ← IO.getEnv var then
    if q != "" then return q
  let tools := (← IO.getEnv "HOME").getD "" ++ "/tools/bin/" ++ name
  if ← System.FilePath.pathExists tools then return tools
  return name

/-- Runs the image `f` of architecture `a` without arguments, natively or under qemu. -/
def run (a : Arch) (f : String) : IO IO.Process.Output := do
  if native a then IO.Process.output { cmd := f }
  else IO.Process.output { cmd := ← qemu a, args := #[f] }

end Millipede.Tests.Host
