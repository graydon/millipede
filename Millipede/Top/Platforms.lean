module

public import Millipede.Top.SoundA64
public import Millipede.Object.Pe.Laws
public import Millipede.Object.MachO.Laws
public import Millipede.Target.A64.MacLib

@[expose] public section

/-!
# The Windows and macOS targets: what is proved and what is open

`x64Windows` compiles a program as x64 Linux does and then replaces each system-call instruction
by a call of a routine that the backend adds, with a start sequence at the entry point
(Millipede/Target/X64/Windows.lean). `arm64MacOS` selects with the arm64 register selector on the
macOS platform, whose system calls are calls of a routine that calls `write`, `read`, `_exit` and
`__error` of libSystem through the GOT of its Mach-O file (Millipede/Target/A64/MacLib.lean). The
loader models start the process after the start sequence and map a model of the system library on
a page of its own, where the import slots point.

This module proves what the loader models give for a file the writers made: the import slots
resolve to the model functions, and loading gives the linked image with the system's memory added
and the entry moved past the start sequence. The soundness of each target is open.

On macOS the statement is `A64MacOS.Sound.Statement`, which is `CompileSound.Statement compile` at
the target. `A64.MacLib.sound` proves it from two statements about the platform. The first,
`A64.MacLib.SysCall.Statement`, says that the code of a system call runs as the shared extern
proofs require. The second, `A64.MacLib.Init.Statement`, says that the loader's state of a linked
image is a start of the simulation.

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

/-- The code of a system call on the macOS platform, `bl mp_mac_sys`, runs the routine and the
model of libSystem as `Sel.Ops.SysCall` requires of the selector at every number of register
locations it allows. -/
def A64.MacLib.SysCall.Statement : Prop :=
  RegAlloc.A64Reg.PlatOk (A64.MacLib.plat {})

/-- The loader's state of an image linked from objects of a program selected on the macOS platform,
with the start function as entry, is a start of the simulation. The start sequence at the image's
entry branches to some `e`, and the state that `fmt_load_write` gives for `e` satisfies `InitP` for
some symbol map, stack region and number of stack words. -/
def A64.MacLib.Init.Statement : Prop :=
  open A64.MacLib RegAlloc.A64Reg in
  ∀ {k c : Nat} {mb : Sel.Flags} {P : Lin.Prog} {A : Asm.Prog A64.arch} {objs : List Obj} {img : Image},
    k ≤ 10 ∧ c ≤ 14 → select k c P mb (plat {}) = .ok A →
    Asm.ObjectsOf A64.asm (startMain A) objs →
    Link.link (linkConfig (Compile.linkConfigA64W k c P).stackSize) objs = .ok img →
    ∃ e, A64.Mac.startAt (MachO.padImage (2 ^ 14) img) = some e ∧ ∃ σ lo N,
      InitP (plat {}) k c P A σ lo N
        ((img.withSystem [MachO.gotSeg MachO.Config.a64MacosLib (2 ^ 14) img
          [libAddr 0, libAddr 1, libAddr 2, libAddr 3], libPage, libData] e).init macos)

namespace A64.MacLib

open RegAlloc.A64Reg

/-- From any start of the simulation on the macOS platform, the macOS machine running the code
that the register selector selected for a lowered program never gets stuck, produces the source
program's events, keeps its stack within the bound of the selected program and runs each reactor
step within `p.stepSteps ω κ k` instructions, provided that the system-call code is lawful. -/
theorem run_of_init (hpl : SysCall.Statement) {k c : Nat} {mb : Sel.Flags} (hk : k ≤ 10 ∧ c ≤ 14)
    {p : Program} {fp : Flat.Prog} (hl : Flat.lower p = .ok fp) (hH : Flat.MemHyp p) {P' : Lin.Prog}
    (L : RegAlloc.Lock (Lin.linearize fp p.memBytes) P' k c) {A : Asm.Prog arch}
    (hA : select k c P' mb (plat {}) = .ok A) {C : Sel.Cert}
    (hb : Sel.budgetOk (counts k c mb (RegAlloc.Live.of P') (plat {})) κ P' C = true)
    {σ : String → Option UInt64} {lo N : Nat} {s₀ : State}
    (hI : InitP (plat {}) k c P' A σ lo N s₀) (ω : Oracle) :
    let m := Machine.run arm64MacOS s₀ ω
    m.NeverStuck ∧ TraceEq m.trace (p.events ω) ∧
      m.StackWithin (P'.stackBytes (A64.φ.words k c)) ∧
      m.StepsWithin (p.events ω) (fun k => p.stepSteps ω κ k) := by
  have hA' := select_ok (k := k) (c := c) (mb := mb) hA
  have hwf := L.wf (Lin.lower_linearize_wf hl p.memBytes)
  have hS : (pkgP (plat {}) k c mb _ A σ lo N).Laws :=
    Sel.pkg_laws A64.asm_laws hA' hwf (casesP hk hpl hA hwf hI.1.1.bound) (fun _ h => h.1.1.world)
      (fun _ h => by
        show (Sel.wa lo N - (_ : State).regs.x 31).toNat ≤ _; rw [h.1.1.sp]; simp)
      (by simp only [counts, A64.entryLen, A64.entryIs, List.length_cons]; omega)
      (entry_okP (plat {}) k c mb hk _ A σ lo N hA hI.1.1.bound)
  obtain ⟨h1, h2, h3⟩ := Sel.select_lower_sound (S' := pkgP (plat {}) k c mb _ A σ lo N) κ A64.laws
    hl hH L hS hI ω
  refine ⟨h1, h2, fun n s hn => ?_,
    Sel.select_lower_cost (S' := pkgP (plat {}) k c mb _ A σ lo N) hl hH L hS hb hI ω⟩
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hn
  show (s₀.regs.x 31 - t.1.regs.x 31).toNat ≤ _
  rw [hI.1.1.sp]
  exact h3 n t ht

/-- The selection of the macOS backend is the platform's selection with the start function as
entry. -/
theorem select_mac {P : Lin.Prog} {AP : Asm.Prog arch} (h : (macBackend {}).select P = .ok AP) :
    ∃ A, selectFb (Compile.a64K {}) (Compile.a64C {}) P {} (plat {}) = .ok A ∧ startMain A = AP := by
  have e : (macBackend {}).select P =
      (selectFb (Compile.a64K {}) (Compile.a64C {}) P {} (plat {})).map startMain := rfl
  rw [e] at h
  revert h
  cases selectFb (Compile.a64K {}) (Compile.a64C {}) P {} (plat {}) with
  | error => intro h; cases h
  | ok A => intro h; cases h; exact ⟨A, rfl, rfl⟩

/-- The Lin pass of the macOS backend, as a lock-step refinement at the register locations the
selection on the macOS platform uses. -/
def prep_lock (P : Lin.Prog) :
    RegAlloc.Lock P (Compile.a64MacPrep {} {} P)
      (kcUsed (Compile.a64K {}) (Compile.a64C {}) (Compile.a64MacPrep {} {} P) {} (plat {})).1
      (kcUsed (Compile.a64K {}) (Compile.a64C {}) (Compile.a64MacPrep {} {} P) {} (plat {})).2 :=
  Compile.prep_lock {} _ _ _ _ (fun _ h => kcUsed_of_ok h) rfl P

/-- The compiler is sound for arm64 macOS when the system-call code of the macOS platform is
lawful and the loader's state of a linked image is a start of the simulation. -/
theorem sound (hS : SysCall.Statement) (hI : Init.Statement) : A64MacOS.Sound.Statement := by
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
  let L := prep_lock (Lin.linearize fp q.memBytes)
  let kc := kcUsed (Compile.a64K {}) (Compile.a64C {})
    (Compile.a64MacPrep {} {} (Lin.linearize fp q.memBytes)) {} (plat {})
  have hkc : kc.1 ≤ 10 ∧ kc.2 ≤ 14 := by
    obtain ⟨h1, h2⟩ := kcUsed_le (Compile.a64K {}) (Compile.a64C {})
      (Compile.a64MacPrep {} {} (Lin.linearize fp q.memBytes)) {} (plat {})
    have e1 : Compile.a64K {} ≤ 10 := by unfold Compile.a64K; split <;> omega
    have e2 : Compile.a64C {} ≤ 14 := by unfold Compile.a64C; split <;> omega
    exact ⟨Nat.le_trans h1 e1, Nat.le_trans h2 e2⟩
  have hw' : fmt.write img = .ok b.data.toList := hw
  obtain ⟨e, he, σ, lo, N, hI0⟩ := hI hkc hA' (Asm.objectsOf_assemble ho) hk
  refine ⟨_, fmt_load_write hw' he, fun ω => ?_⟩
  have hb : Sel.budgetOk (counts kc.1 kc.2 {} (RegAlloc.Live.of (Compile.a64MacPrep {} {}
      (Lin.linearize fp q.memBytes))) (plat {})) κ (Compile.a64MacPrep {} {} (Lin.linearize fp q.memBytes))
      (Sel.potential (counts kc.1 kc.2 {} (RegAlloc.Live.of (Compile.a64MacPrep {} {}
        (Lin.linearize fp q.memBytes))) (plat {})) κ (Compile.a64MacPrep {} {} (Lin.linearize fp q.memBytes))).get
      = true := by
    simp only [macBackend, budgetOk] at hbud; exact hbud
  obtain ⟨h1, h2, h3, h4⟩ := run_of_init hS hkc hl hH L hA' hb hI0 ω
  refine ⟨h1, Opt.Sim.events hq ω ▸ h2,
    Machine.Exec.StackWithin.mono h3 (Nat.le_trans (L.stackBytes A64.φ)
      (Nat.le_trans hst (Opt.Sim.stackBytes_le hq))), ?_⟩
  rw [← Opt.Sim.events hq ω]
  exact h4.mono fun k => Nat.le_trans (q.stepSteps_le_stepCost ω arm64MacOS.κ k)
    (Opt.Sim.stepCost_le hq k ω)

end A64.MacLib

end Millipede
