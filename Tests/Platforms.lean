module

public import Millipede.Top.Examples
public import Millipede.Object.Elf.Laws
public import Tests.MachO
public import Millipede.Target.A64.MacOSProof
public import Millipede.Top.Platforms
meta import Millipede.Top.Examples
meta import Millipede.Object.Elf.Laws
meta import Tests.MachO
meta import Millipede.Target.A64.MacOSProof
meta import Millipede.Top.Platforms

@[expose] public section

set_option mp.autoSafe false

/-!
# Tests for the Windows and macOS targets

The programs of `Examples.registry` and `status` are compiled for every target. `compareAll`
loads each image with its target's loader model and runs the target's machine model under an
oracle that reads a fixed input. It requires the trace and the halting of an x64 Windows image to
be those of the x64 Linux image of the same program, and likewise for each arm64 macOS target and
arm64 Linux, and it requires the platform's run to take at most the instructions that the
platform's cost model adds to each extern call more. The Linux images are covered by `compile_sound` and
`compile_sound_arm64`, so the comparison tests the platform's routine, start sequence and process
model against the proved targets.

The self-test seeds bugs in the Windows routine (`winBugs`): a call through the slot of the
wrong function, a stack that is 8 bytes off 16-byte alignment at each call, and the saved words
kept in the callee's shadow space. In macOS it seeds a wrong mapping of the call numbers, a
missing negation of a failed result, and an image without the start sequence (`macBugs`). In
macOS through libSystem it seeds a call through the wrong GOT slot, a register that the routine
saves and does not restore, and a wrong sign of `errno` (`macLibBugs`). Each must change the
trace of some program under the model or make the model refuse or get stuck.

`emit` writes the images for scripts/win-check.sh and scripts/macos-check.sh: for each program
`NAME.exe`, `NAME.x64.elf`, `NAME.macho` and `NAME.lib.macho` with the Mach-O loader model's
description of each in `NAME.macho.model` and `NAME.lib.macho.model`, and `NAME.a64.elf`, and for
each seeded bug `BUG-NAME.exe`, `BUG-NAME.macho` or `BUG-NAME.lib.macho`.
-/

namespace Millipede.Tests.Platforms

open Millipede

/-- The oracle of a program that reads `inp`: `read` returns the next bytes, at most the
capacity, `write` reports every byte written, and on `write` to descriptor `failFd` it reports
the error `err`. -/
def inputOracle (inp : List UInt8) (failFd : UInt64 := 99) (err : UInt64 := 0 - 9) : Oracle :=
  ⟨fun hist c =>
    if c.sym = "read" then
      let used := (hist.filter (·.sym = "read")).foldl (fun a e => a + (e.bytesOut.headD []).length) 0
      let bs := (inp.drop used).take (c.outCaps.headD 0)
      ⟨UInt64.ofNat bs.length, [bs]⟩
    else if c.sym = "write" then
      if c.args.headD 0 = failFd then ⟨err, []⟩ else ⟨UInt64.ofNat (c.bytesIn.headD []).length, []⟩
    else ⟨0, []⟩⟩

/-- How a run of the machine model ended. -/
inductive End where
  | halted
  | stuck (pc : UInt64)
  | fuel
deriving DecidableEq, Repr

/-! ## A faster run of the machine model

The loader models give a memory whose bytes are looked up in the segments' lists, and every store
wraps the memory's byte function in another closure, so a long run of the model as it stands takes
time quadratic in its length. The runner below computes the same run with the same step function.
It only replaces the memory's byte function by an equal one after each step: the bytes of the
segments that the loader model maps come from arrays, and the bytes that the step may have written,
which are the ranges `Isa.memWrites` names or the output buffers of a system call, are copied into
a hash map that overrides them. -/

/-- The segments that the loader model of `t` maps for the file `b`. -/
def segmentsOf (t : Target) (b : List UInt8) : List Segment :=
  if t.name = x64Linux.name then
    ((Elf.parse Elf.Config.x64Linux 12 X64.linux.stackTop b).map (·.segments)).getD []
  else if t.name = arm64Linux.name then
    ((Elf.parse Elf.Config.a64Linux 16 A64.linux.stackTop b).map (·.segments)).getD []
  else if t.name = x64Windows.name then
    match Pe.parse Pe.Config.win64 12 X64.Win.windows.stackTop b with
    | some p => match Image.resolveAll X64.Win.k32Resolve p.imports.dll p.imports.funcs with
      | some addrs => ((p.withImports addrs).withSystem [X64.Win.k32Page] 0).segments
      | none => []
    | none => []
  else if t.name = arm64MacOSLib.name then
    let c := MachO.Config.a64MacosLib
    match MachO.parse c 14 A64.Mac.stackTop b,
        Image.resolveAll A64.MacLib.libResolve MachO.libSystemPath c.imports with
    | some img, some addrs =>
      img.segments ++ [MachO.gotSeg c (2 ^ 14) img addrs, A64.MacLib.libPage, A64.MacLib.libData]
    | _, _ => []
  else ((MachO.parse MachO.Config.a64Macos 14 A64.Mac.stackTop b).map (·.segments)).getD []

/-- The byte at `a` of the segments, as `Image.segByte` gives it, from arrays. -/
def baseByte (segs : List (UInt64 × Array UInt8 × Nat)) (a : UInt64) : UInt8 :=
  match segs.find? fun (v, _, n) => v.toNat ≤ a.toNat ∧ a.toNat < v.toNat + n with
  | some (v, bs, _) => bs.getD (a.toNat - v.toNat) 0
  | none => 0

/-- The memory `m` with its bytes taken from `ov`, else from `base`. -/
def withBytes (m : Memory) (base : UInt64 → UInt8) (ov : Std.HashMap UInt64 UInt8) : Memory :=
  { m with bytes := fun a => (ov.get? a).getD (base a) }

/-- The ranges that a step from `s` may write. -/
def writes (t : Target) (s : MState t.isa.Regs) : List (UInt64 × Nat) :=
  match t.isa.fetchDecode s with
  | some (i, n) =>
    if t.isa.isTrap i then
      match t.abi.sysCall s with
      | some (c, _) => (t.abi.sysOut s).zip c.outCaps
      | none => []
    else t.isa.memWrites i n s.regs
  | none => []

/-- A run's trace, how it ended, and the instructions it executed. -/
abbrev Run := List Event × End × Nat

/-- Runs the machine of `t` from `s` for at most `fuel` steps after the `k` it has run. -/
def runFast (t : Target) (ω : Oracle) (base : UInt64 → UInt8) (k : Nat) :
    Nat → MState t.isa.Regs → Std.HashMap UInt64 UInt8 → Run
  | 0, s, _ => (s.world.events, .fuel, k)
  | n + 1, s, ov =>
    if s.world.halted then (s.world.events, .halted, k)
    else match t.isa.step (t.abi.trap ω) s with
      | some s' =>
        let ov' := (writes t s).foldl (fun ov (a, k) =>
          (List.range k).foldl (fun ov i => let x := a + UInt64.ofNat i; ov.insert x (s'.mem.bytes x)) ov) ov
        runFast t ω base (k + 1) n { s' with mem := withBytes s'.mem base ov' } ov'
      | none => (s.world.events, .stuck (t.isa.pc s.regs), k)

/-- The trace and end of the image `b` of target `t`, or the loader model's refusal. -/
def runImage (t : Target) (ω : Oracle) (b : List UInt8) : Except String Run :=
  match t.fmt.load b with
  | some s =>
    let segs := (segmentsOf t b).map fun sg => (sg.vaddr, sg.bytes.toArray, sg.memSize)
    let base := baseByte segs
    .ok (runFast t ω base 0 200000 { s with mem := withBytes s.mem base ∅ } ∅)
  | none => .error "the loader model refuses the file"

/-- The input of every run. -/
def input : List UInt8 := "abc\ndefgh\nxyz".toUTF8.toList

/-- The outcome of a run, as one line. -/
def describe : Except String Run → String
  | .error e => e
  | .ok (evs, e, k) => s!"{evs.length} events, {repr e}, {k} instructions"

/-- The seeded bugs of the Windows routine. -/
def winBugs : List (String × X64.Win.Rt) :=
  [("slot", { slots := [80, 88, 104, 96] }),
   ("align", { frame := 72 }),
   ("shadow", { saved := 8 })]

/-- The seeded bugs of macOS: the routine with `read` and `write` numbered one too high, the
routine without the negation of a failed result, and an entry function that branches to `main`
without the start sequence. -/
def macPatch : String → Asm.Prog A64.arch → Asm.Prog A64.arch
  | "numbers" => fun A =>
    let A' := A64.Mac.patch A
    { A' with funs := A'.funs.map fun f =>
        if f.name = A64.Mac.sysSym then
          { f with entry := f.entry.map fun
              | .op (.addImm true true false 16 8 60 false) => .op (.addImm true true false 16 8 59 false)
              | i => i }
        else f }
  | "negate" => fun A =>
    let A' := A64.Mac.patch A
    { A' with funs := A'.funs.map fun f =>
        if f.name = A64.Mac.sysSym then
          { f with entry := f.entry.filter fun
              | .op (.addReg true true false 0 31 0) => false
              | _ => true }
        else f }
  | "start" => fun A =>
    let A' := A64.Mac.patch A
    { A' with funs := A'.funs.map fun f =>
        if f.name = A64.Mac.startSym then { f with entry := f.entry.drop A64.Mac.startIs.length }
        else f }
  | _ => A64.Mac.patch

/-- The names of the seeded macOS bugs. -/
def macBugs : List String := ["numbers", "negate", "start"]

/-- The seeded bugs of the routine of macOS through libSystem: `write` and `read` called through
each other's GOT slot, `x4` saved and not restored, and `errno` returned without negation. -/
def macLibBugs : List (String × A64.MacLib.Rt) :=
  [("slot", { slots := [8, 0, 16, 24] }),
   ("restore", { unrestored := [4] }),
   ("errno-sign", { negate := false })]

/-- The image of `p` for arm64 macOS through libSystem with routine settings `rt`, which the
compiler with the default options makes as it makes the image of a registered target. -/
def macLibImage (rt : A64.MacLib.Rt) (p : Program) : Except String (List UInt8) :=
  (Compile.runCands Thunk.get (macLibBackend {} rt) (Compile.front {} p arm64MacOSLib).cands
    (.error "compile: no program to compile")).map (·.1)

/-- The image of `p` for x64 Windows with routine settings `rt`. -/
def winImage (rt : X64.Win.Rt) (p : Program) : Except String (List UInt8) :=
  Compile.bytesOf ((x64Backend {}).platform x64Windows (X64.Win.patch rt)
    (fun n => X64.Win.linkConfig (n + X64.Win.sysStack))) p

/-- The image of `p` for arm64 macOS with seeded bug `bug`. -/
def macImage (bug : String) (p : Program) : Except String (List UInt8) :=
  Compile.bytesOf ((a64Backend {}).platform arm64MacOS (macPatch bug) A64.Mac.linkConfig) p

open Examples in
mp def statusInit : Unit :=
  let w := sysWrite 1 "hi\n"
  let _x := sysExit w
  ()

/-- `exit(write(1, "hi\n"))`, whose exit status is the result of its `write`, so that it shows the
result word a program receives. -/
def status : Program := ⟨Ty.unit, statusInit.exp, Examples.keepUnit.exp⟩

open Examples in
mp def badFdInit : Unit :=
  let w := sysWrite 9 "hi"
  let _x := sysExit w
  ()

/-- `exit(write(9, "hi"))`, which writes to a descriptor that is not open, so that on Linux and on
macOS it exits with status 247, the low byte of `-9`, the negated `EBADF`. -/
def badFd : Program := ⟨Ty.unit, badFdInit.exp, Examples.keepUnit.exp⟩

open Examples in
mp def liveInit : Unit :=
  let w := sysWrite 1 "a"
  let a1 := w * 3 + 1
  let a2 := w * 4 + 2
  let a3 := w * 5 + 3
  let a4 := w * 6 + 4
  let a5 := w * 7 + 5
  let a6 := w * 8 + 6
  let a7 := w * 9 + 7
  let a8 := w * 10 + 8
  let a9 := w * 11 + 9
  let a10 := w * 12 + 10
  let a11 := w * 13 + 11
  let a12 := w * 14 + 12
  let a13 := w * 15 + 13
  let a14 := w * 16 + 14
  let a15 := w * 17 + 15
  let a16 := w * 18 + 16
  let v := sysWrite 1 "b"
  let _x := sysExit (a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11 + a12 + a13 + a14 + a15 + a16 + v)
  ()

/-- A program that keeps sixteen values derived from the result of one `write` live across a
second `write` and exits with their sum, so that the register allocator keeps some of them in
caller-saved registers across a system call. -/
def live : Program := ⟨Ty.unit, liveInit.exp, Examples.keepUnit.exp⟩

/-- The image of `p` for target `t`, from its registered backend or, for `arm64MacOSLib`, from
`macLibBackend`. -/
def imageOf (t : Target) (p : Program) : Except String (List UInt8) :=
  if t.name = arm64MacOSLib.name then macLibImage {} p else (compile p t).map (·.data.toList)

/-- The trace of the image of `status` for `t` under `ω`, when the model runs it to `exit`. -/
def statusTrace (t : Target) (ω : Oracle) : Option (List Event) :=
  match imageOf t status with
  | .ok b => match runImage t ω b with
    | .ok (evs, .halted, _) => some evs
    | _ => none
  | .error _ => none

/-! When `write` fails with `-9`, the source and the macOS image exit with status `-9`, but the
Windows image exits with `2^64 - 1`, because `WriteFile` reports only that it failed. When the
failure is reported as `2^64 - 1`, which `Oracle.WinResults` allows, the Windows image agrees with
the source. -/

#guard statusTrace arm64MacOS (inputOracle input 1) = some (status.events (inputOracle input 1) 0)
#guard statusTrace arm64MacOSLib (inputOracle input 1) = some (status.events (inputOracle input 1) 0)
#guard (statusTrace x64Windows (inputOracle input 1)).map (·.getLast?.map (·.args)) =
  some (some [0 - 1])
#guard (status.events (inputOracle input 1) 0).getLast?.map (·.args) = some [0 - 9]
#guard statusTrace x64Windows (inputOracle input 1 (0 - 1)) =
  some (status.events (inputOracle input 1 (0 - 1)) 0)

/-- At a typical address the routine `mp_mac_sys` resolves to the instructions `A64.Mac.sysIs`
that the proof of `A64.Mac.sys_ok` runs. -/
example : Asm.resolveAt A64.arch (A64.Mac.sysFn.refAddr (fun _ => none) 0x100004000) 0x100004000
    A64.Mac.sysFn.code = some A64.Mac.sysIs := by rfl

/-- The programs of the tests: the registry's and `status`. -/
def progs : List (String × Program) :=
  Examples.registry.map (fun e => (e.name, e.prog)) ++ [("status", status), ("badfd", badFd), ("live", live)]

/-- Compares the model runs of every program on `plat` with those on `lin`, and returns the number
of disagreements. The traces and the halting must agree, and the platform's run may execute at
most `extra` more instructions per event, which is what the platform's cost model adds to an
extern call. -/
def compareAll (lin plat : Target) (extra : Nat) : IO Nat := do
  let ω := inputOracle input
  let mut bad := 0
  for (name, p) in progs do
    match imageOf lin p, imageOf plat p with
    | .ok bl, .ok bp =>
      let rl := runImage lin ω bl
      let rp := runImage plat ω bp
      let same := match rl, rp with
        | .ok (el, .halted, kl), .ok (ep, .halted, kp) => el == ep && kp ≤ kl + extra * ep.length
        | _, _ => false
      IO.println s!"{if same then "same" else "DIFFERENT"} {plat.name} {name}: {describe rp} (Linux: {describe rl})"
      unless same do bad := bad + 1
    | .error err, _ | _, .error err =>
      IO.println s!"DIFFERENT {plat.name} {name}: refused: {err}"
      bad := bad + 1
  return bad

/-- Whether a seeded image behaves differently from the good one under the model: another trace,
another end, or a refusal. -/
def caught (t : Target) (good bad : Except String (List UInt8)) : Bool :=
  let ω := inputOracle input 1
  match good, bad with
  | .ok g, .ok b => match runImage t ω g, runImage t ω b with
    | .ok rg, .ok rb => (rg.1, rg.2.1) != (rb.1, rb.2.1)
    | _, _ => true
  | .ok _, .error _ => true
  | _, _ => false

/-- The seeded bugs of target `t`, each a name and the image of a program with the bug, and the
image without a bug. -/
def bugsOf (t : Target) :
    List (String × (Program → Except String (List UInt8))) × (Program → Except String (List UInt8)) :=
  if t.name = x64Windows.name then (winBugs.map fun (n, rt) => (n, winImage rt), winImage {})
  else if t.name = arm64MacOSLib.name then
    (macLibBugs.map fun (n, rt) => (n, macLibImage rt), macLibImage {})
  else (macBugs.map fun n => (n, macImage n), macImage "")

/-- Runs every seeded bug of target `t` against the programs, up to the first that catches it, and
returns the number of bugs that none catches. -/
def selftest (t : Target) : IO Nat := do
  let mut missed := 0
  let (bugs, good) := bugsOf t
  for (n, bad) in bugs do
    match progs.find? fun (_, p) => caught t (good p) (bad p) with
    | some (name, _) => IO.println s!"caught {t.name} bug {n}: by {name}"
    | none => IO.println s!"MISSED {t.name} bug {n}"; missed := missed + 1
  return missed

/-- Writes a file. -/
def writeBytes (path : System.FilePath) (b : List UInt8) : IO Unit :=
  IO.FS.writeBinFile path ⟨b.toArray⟩

/-- Writes the images for the scripts into `dir`. -/
def emit (dir : System.FilePath) : IO UInt32 := do
  IO.FS.createDirAll dir
  let mut fails := 0
  for (name, p) in progs do
    for (t, ext) in [(x64Windows, "exe"), (x64Linux, "x64.elf"), (arm64MacOS, "macho"),
        (arm64MacOSLib, "lib.macho"), (arm64Linux, "a64.elf")] do
      -- Windows reports the failure of `write` as `2^64 - 1`, so `badfd` is only for arm64
      if name = "badfd" && (t.name = x64Windows.name || t.name = x64Linux.name) then continue
      match imageOf t p with
      | .ok b =>
        writeBytes (dir / s!"{name}.{ext}") b
        let cfg := if t.name = arm64MacOS.name then some MachO.Config.a64Macos
          else if t.name = arm64MacOSLib.name then some MachO.Config.a64MacosLib else none
        if let some c := cfg then
          match MachO.parse c 14 A64.Mac.stackTop b with
          | some img => IO.FS.writeFile (dir / s!"{name}.{ext}.model") (MachO.Tests.describe img c)
          | none => IO.eprintln s!"{name}: the Mach-O loader model refuses it"; fails := fails + 1
      | .error err => IO.eprintln s!"{name} for {t.name}: {err}"; fails := fails + 1
    for (n, rt) in winBugs do
      match winImage rt p with
      | .ok b => writeBytes (dir / s!"{n}-{name}.exe") b
      | .error err => IO.eprintln s!"{n}-{name}: {err}"; fails := fails + 1
    for n in macBugs do
      match macImage n p with
      | .ok b => writeBytes (dir / s!"{n}-{name}.macho") b
      | .error err => IO.eprintln s!"{n}-{name}: {err}"; fails := fails + 1
    for (n, rt) in macLibBugs do
      match macLibImage rt p with
      | .ok b => writeBytes (dir / s!"{n}-{name}.lib.macho") b
      | .error err => IO.eprintln s!"{n}-{name}: {err}"; fails := fails + 1
  return if fails = 0 then 0 else 1

/-- `modelCheck`: the model runs of the platforms against those of Linux, and with `selftest`
the seeded bugs. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | ["emit", dir] => emit dir
  | ["model", "win"] =>
    return if (← compareAll x64Linux x64Windows X64.Win.sysInstrs) = 0 then 0 else 1
  | ["model", "mac"] =>
    return if (← compareAll arm64Linux arm64MacOS A64.Mac.sysInstrs) = 0 then 0 else 1
  | ["model", "maclib"] =>
    return if (← compareAll arm64Linux arm64MacOSLib A64.MacLib.sysInstrs) = 0 then 0 else 1
  | ["selftest", "win"] => return if (← selftest x64Windows) = 0 then 0 else 1
  | ["selftest", "mac"] => return if (← selftest arm64MacOS) = 0 then 0 else 1
  | ["selftest", "maclib"] => return if (← selftest arm64MacOSLib) = 0 then 0 else 1
  | _ => IO.eprintln "usage: emit DIR | model win|mac|maclib | selftest win|mac|maclib"; return 2

end Millipede.Tests.Platforms
