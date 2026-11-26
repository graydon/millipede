module

public import Millipede.Top.SoundA64
public import Millipede.Object.Pe.Laws
public import Millipede.Object.MachO.Laws
public import Millipede.Target.A64.MacOSProof
public import Millipede.Target.A64.MacLib

@[expose] public section

/-!
# The Windows and macOS targets: what is proved and what is open

`x64Windows` and `arm64MacOS` compile a program as the Linux target of their ISA does and then
replace each system-call instruction by a call of a routine that the backend adds, with a start
sequence at the entry point (Millipede/Target/X64/Windows.lean, Millipede/Target/A64/MacOS.lean).
Their loader models start the process after the start sequence, and on Windows the model of
`kernel32.dll` lies on a page of its own, where the loader model points the import slots.

`arm64MacOSLib` is a second arm64 macOS target, which calls `write`, `read`, `_exit` and `__error`
of libSystem through the GOT that its Mach-O file holds (Millipede/Target/A64/MacLib.lean). Its
loader model maps the model of libSystem on a page of its own and fills the GOT with the addresses
of the model functions. No driver offers it, and no soundness statement names it yet.

This module proves what the loader models give for a file the writers made: the import slots
resolve to the model functions, and loading gives the linked image with the system's memory added
and the entry moved past the start sequence. The soundness of each target is open. On macOS its
statement is `CompileSound.Statement compile` at the target, and it follows from
`A64MacOS.Run.Statement`, the run of a linked image of the patched program from the loader's state,
through the passes that all backends share. From any state at `bl mp_mac_sys`, the macOS machine
ends where one Linux step through `svc #0` ends, up to `x16`, `x17`, `x30` and the flags, which
hold nothing live at a system call.

On Windows that statement is false, because `WriteFile` and `ReadFile` report a failure as false
and the routine then returns `2^64 - 1`, where the Linux model hands the program whatever result
word the oracle gives. A program that exits with the result of a `write`, under an oracle that
answers the `write` with `-9`, exits with status `-9` in the source and `-1` on the Windows model,
which Tests/Platforms.lean checks. The routine also caps the length of a transfer at `2^31 - 1`.
So the Windows statement holds only for oracles whose result words are below `2^63` or
`2^64 - 1`, and for programs whose data region is shorter than `2^31` bytes, so that every buffer
is shorter than the cap.
-/

namespace Millipede

namespace X64.Win

/-- The model's `kernel32.dll` has the four imported functions, at the addresses of the model
functions in order. -/
theorem resolve_k32 :
    Image.resolveAll k32Resolve Pe.Config.win64.dll Pe.Config.win64.funcs =
      some [k32Addr 0, k32Addr 1, k32Addr 2, k32Addr 3] := by decide

/-- Loading a file that the PE writer made from `img`, whose entry holds the start sequence that
jumps to `e`, gives the image padded as the writer pads it, with the headers, the import section
whose slots hold the model functions' addresses, the page of model code, and the entry `e`. -/
theorem fmt_load_write {img : Image} {bs : List UInt8} {e : UInt64}
    (h : fmt.write img = .ok bs) (hs : startAt (Pe.padImg img) = some e) :
    fmt.load bs = some ((((Pe.expected Pe.Config.win64 img).withImports
      [k32Addr 0, k32Addr 1, k32Addr 2, k32Addr 3]).withSystem [k32Page] e).init windows) :=
  Pe.loadSys_write h resolve_k32 hs

end X64.Win

namespace A64.Mac

/-- Loading a file that the Mach-O writer made from `img`, whose entry holds the start sequence
that branches to `e`, gives the image's initial state with the entry `e`. -/
theorem fmt_load_write {img : Image} {bs : List UInt8} {e : UInt64}
    (h : fmt.write img = .ok bs) (hs : startAt (MachO.padImage (2 ^ 14) img) = some e) :
    fmt.load bs = some ({ img with entry := e }.init macos) :=
  MachO.loadStart_write h hs

end A64.Mac

/-- The arm64 macOS target through libSystem, which bundles the arm64 ISA model, the process model
`A64.MacLib.macos`, Mach-O with the GOT and the model of libSystem, and the cost and frame models
of arm64 with the system-call routine added. No driver offers it yet: it is the format that the
arm64 macOS target will take once its soundness is proved through it. -/
def arm64MacOSLib : Target where
  name := "arm64-macos-lib"
  isa := A64.isa
  abi := A64.MacLib.macos
  fmt := A64.MacLib.fmt
  κ := A64.MacLib.κ
  φ := A64.φ

/-- The backend of `arm64MacOSLib`, which is the arm64 backend with the selector's platform
`A64.MacLib.plat rt`: a system call is `bl mp_mac_sys`, the routine of settings `rt` and the start
function follow the selected functions, the start function is the one the object exports, the budget is checked at `A64.MacLib.κ`, and the program
is linked by `A64.MacLib.linkConfig`. -/
def macLibBackend (o : Compile.Options := {}) (rt : A64.MacLib.Rt := {}) : Backend where
  target := arm64MacOSLib
  arch := A64.arch
  prep := Compile.a64Prep o
  select P := (RegAlloc.A64Reg.selectFb (Compile.a64K o) (Compile.a64C o) P o.sel (A64.MacLib.plat rt)).map
    A64.MacLib.startMain
  budgetOk P := RegAlloc.A64Reg.budgetOk (Compile.a64K o) (Compile.a64C o) P o.sel (A64.MacLib.plat rt)
    A64.MacLib.κ
  budgetMsg := "compile: the selected code needs more instructions per reactor step than the cost model A64.MacLib.κ charges"
  asm := A64.asm
  linkConfig P := A64.MacLib.linkConfig (Compile.linkConfigA64W
    (RegAlloc.A64Reg.kcUsed (Compile.a64K o) (Compile.a64C o) P o.sel (A64.MacLib.plat rt)).1
    (RegAlloc.A64Reg.kcUsed (Compile.a64K o) (Compile.a64C o) P o.sel (A64.MacLib.plat rt)).2 P).stackSize

namespace A64.MacLib

set_option maxRecDepth 20000 in
/-- The model's libSystem has the four imported functions, at the addresses of the model
functions in order. -/
theorem resolve_lib :
    Image.resolveAll libResolve MachO.libSystemPath MachO.Config.a64MacosLib.imports =
      some [libAddr 0, libAddr 1, libAddr 2, libAddr 3] := by decide

set_option maxRecDepth 20000 in
/-- Loading a file that the Mach-O writer made from `img`, whose entry holds the start sequence
that branches to `e`, gives the image with its GOT holding the model functions' addresses, the
model code and `errno` added, and the entry `e`. -/
theorem fmt_load_write {img : Image} {bs : List UInt8} {e : UInt64}
    (h : fmt.write img = .ok bs) (hs : Mac.startAt (MachO.padImage (2 ^ 14) img) = some e) :
    fmt.load bs = some ((img.withSystem [MachO.gotSeg MachO.Config.a64MacosLib (2 ^ 14) img
      [libAddr 0, libAddr 1, libAddr 2, libAddr 3], libPage, libData] e).init macos) :=
  MachO.loadSys_write h resolve_lib hs

end A64.MacLib

/-- An oracle whose result words a Windows function can report through `mp_win_sys`: each is
a count below `2^63`, or `2^64 - 1` for a failure. -/
def Oracle.WinResults (ω : Oracle) : Prop :=
  ∀ h c, (ω.answer h c).result.toNat < 2 ^ 63 ∨ (ω.answer h c).result = 0 - 1

/-- The soundness of the compiler for x64 Windows, the statement of `compile_sound` at
`x64Windows` for programs whose data region is shorter than `2^31` bytes and for the oracles of
`Oracle.WinResults`. -/
def X64Windows.Sound.Statement : Prop :=
  ∀ (p : Program) (b : ByteArray), compile p x64Windows = .ok b → p.Safe → p.memBytes < 2 ^ 31 →
    ∃ s₀, x64Windows.fmt.load b.data.toList = some s₀ ∧
      ∀ ω : Oracle, ω.WinResults →
        let m := Machine.run x64Windows s₀ ω
        m.NeverStuck ∧
        TraceEq m.trace (p.events ω) ∧
        m.StackWithin (p.stackBytes x64Windows.φ) ∧
        m.StepsWithin (p.events ω) (fun k => p.stepCost k ω x64Windows.κ)

/-- The soundness of the compiler for arm64 macOS, the statement of `compile_sound` at
`arm64MacOS`. -/
def A64MacOS.Sound.Statement : Prop := CompileSound.Statement compile arm64MacOS

/-- The machine-level part of the soundness on arm64 macOS. Take a program `p` that lowers to
`fp`, whose linearized program the arm64 backend selects as `A` within its budget, and link
objects of `patch A` with the macOS settings. Then the start sequence at the image's entry
branches to some `e`, and the macOS machine from the image's initial state with entry `e` never
gets stuck, has the source trace, keeps its stack within the Lin bound and runs each reactor step
within the steps that the source semantics takes in it at `arm64MacOS.κ`. -/
def A64MacOS.Run.Statement : Prop :=
  ∀ {p : Program} {fp : Flat.Prog} {A : Asm.Prog A64.arch} {objs : List Obj} {img : Image},
    Flat.lower p = .ok fp → Flat.MemHyp p →
    (a64Backend {}).select ((macBackend {}).prep (Lin.linearize fp p.memBytes)) = .ok A →
    (macBackend {}).budgetOk ((macBackend {}).prep (Lin.linearize fp p.memBytes)) = true →
    Asm.ObjectsOf (macBackend {}).asm (A64.Mac.patch A) objs →
    Link.link ((macBackend {}).linkConfig ((macBackend {}).prep (Lin.linearize fp p.memBytes)))
      objs = .ok img →
    ∃ e, A64.Mac.startAt (MachO.padImage (2 ^ 14) img) = some e ∧ ∀ ω : Oracle,
      let m := Machine.run arm64MacOS ({ img with entry := e }.init A64.Mac.macos) ω
      m.NeverStuck ∧ TraceEq m.trace (p.events ω) ∧
      m.StackWithin ((Lin.linearize fp p.memBytes).stackBytes arm64MacOS.φ) ∧
      m.StepsWithin (p.events ω) (fun k => p.stepSteps ω arm64MacOS.κ k)

namespace A64.Mac

/-- The macOS backend selects the patched program of what the arm64 backend selects. -/
theorem select_mac {P : Lin.Prog} {AP : Asm.Prog arch} (h : (macBackend {}).select P = .ok AP) :
    ∃ A, (a64Backend {}).select P = .ok A ∧ patch A = AP := by
  have e : (macBackend {}).select P = ((a64Backend {}).select P).map patch := rfl
  rw [e] at h
  revert h
  cases (a64Backend {}).select P with
  | error => intro h; cases h
  | ok A => intro h; cases h; exact ⟨A, rfl, rfl⟩

/-- The soundness on arm64 macOS follows from its machine-level part, through the passes that all
backends share. -/
theorem sound_of_run (h : A64MacOS.Run.Statement) : A64MacOS.Sound.Statement := by
  intro p b hc hs
  obtain ⟨B, hB, -, q, hq, hb⟩ := Compile.compile_spec hc
  have hreg : Backend.of? arm64MacOS {} = some (macBackend {}) := rfl
  rw [hreg] at hB; cases hB
  obtain ⟨fp, AP, obj, img, hm, hl, hA, hbud, ho, hk, hw⟩ := Compile.bytesOf_spec hb
  obtain ⟨A, hA', rfl⟩ := select_mac hA
  have hL := checks_lawful hm
  simp only [Compile.checks, Bool.and_eq_true] at hm
  have hH : Flat.MemHyp q := Flat.MemHyp.of_checks hl hm.2 hL (Opt.Sim.safe hq hs)
  have hst := Lin.lower_linearize_stackBytes_le arm64MacOS.φ hl q.memBytes
  have hw' : fmt.write img = .ok b.data.toList := hw
  obtain ⟨e, he, hrun⟩ := h hl hH hA' hbud (Asm.objectsOf_assemble ho) hk
  refine ⟨_, fmt_load_write hw' he, fun ω => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hrun ω
  refine ⟨h1, Opt.Sim.events hq ω ▸ h2,
    Machine.Exec.StackWithin.mono h3 (Nat.le_trans hst (Opt.Sim.stackBytes_le hq)), ?_⟩
  rw [← Opt.Sim.events hq ω]
  exact h4.mono fun k => Nat.le_trans (q.stepSteps_le_stepCost ω arm64MacOS.κ k)
    (Opt.Sim.stepCost_le hq k ω)

end A64.Mac

end Millipede
