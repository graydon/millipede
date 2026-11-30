module

public import Millipede.Top.SoundA64
public import Millipede.Object.Pe.Laws
public import Millipede.Target.X64.WinSys
public import Millipede.Object.MachO.Laws
public import Millipede.Target.A64.MacLibInit
public import Millipede.Target.A64.MacLibCall

@[expose] public section

/-!
# The soundness of the Windows and macOS targets

`x64Windows` selects with the x64 selector on the Windows platform, whose system calls are calls
of a routine that calls `ExitProcess`, `GetStdHandle`, `WriteFile` and `ReadFile` of kernel32.dll
through the import address table of its PE file (Millipede/Target/X64/Windows.lean). `arm64MacOS` selects with the arm64 register selector on the
macOS platform, whose system calls are calls of a routine that calls `write`, `read`, `_exit` and
`__error` of libSystem through the GOT of its Mach-O file (Millipede/Target/A64/MacLib.lean). The
loader models start the process after the start sequence and map a model of the system library on
a page of its own, where the import slots point.

This module proves what the loader models give for a file the writers made: the import slots
resolve to the model functions, and loading gives the linked image with the system's memory added
and the entry moved past the start sequence.

On macOS it proves `compile_sound_macos`, which is `CompileSound.Statement compile` at the target.
The proof rests on two facts about the macOS platform: the loader's state of a linked image is a
start of the simulation (`A64.MacLib.init_mac`), and the code of a system call runs the routine
and the model of libSystem as the shared extern proofs require (`A64.MacLib.platOk`).

On Windows `CompileSound.Statement` is false, because `WriteFile` and `ReadFile` report a failure
as false and the routine then returns `2^64 - 1`, where the Linux model hands the program whatever
result word the oracle gives. A program that exits with the result of a `write`, under an oracle
that answers the `write` with `-9`, exits with status `-9` in the source and `-1` on the Windows
model, which Tests/Platforms.lean checks. This module proves `compile_sound_windows`, which is
that statement for the oracles of `Oracle.WinResults`, whose result words are below `2^63` or
equal to `2^64 - 1`. The routine passes a length of at most `2^31 - 1` to `WriteFile` and
`ReadFile`, and the selector refuses a program whose transfers could be longer, so the theorem
needs no hypothesis on the data region. The proof rests on the same two facts as on macOS:
`X64.Win.init_win` and `X64.Win.platOk_win`.
-/

namespace Millipede

namespace X64.Win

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

namespace X64.Win

/-- From any start of the simulation on the Windows platform, the Windows machine running the code
that the x64 selector selected for a lowered program never gets stuck, produces the source
program's events, keeps its stack within the bound of the selected program and the routine's
stack, and runs each reactor step within `p.stepSteps oracle costModel k` instructions, for the oracles of
`Oracle.WinResults`, when the stack region has room for that bound. -/
theorem run_of_init {k c : Nat} {mb : Sel.Flags} (hk : KC k c)
    {p : Program} {fp : Flat.Prog} (hl : Flat.lower p = .ok fp) (hH : Flat.MemHyp p) {P' : Lin.Prog}
    (L : RegAlloc.Lock (Lin.linearize fp p.memBytes) P' k c) {A : Asm.Prog arch}
    (hA : select k c P' mb (plat {}) = .ok A) {C : Sel.Cert}
    (hb : Sel.budgetOk (counts k c mb (RegAlloc.Live.of P') (plat {})) costModel P' C = true)
    {symTab : String → Option UInt64} {lo N : Nat} {s₀ : State}
    (hI : InitP (plat {}) k c P' A symTab lo N s₀)
    (hN : P'.stackBytes (X64.frameModel.words k c) + sysStack ≤ 8 * N) (oracle : Oracle) (hQ : oracle.WinResults) :
    let m := Machine.run x64Windows s₀ oracle
    m.NeverStuck ∧ TraceEq m.trace (p.events oracle) ∧
      m.StackWithin (P'.stackBytes (X64.frameModel.words k c) + sysStack) ∧
      m.StepsWithin (p.events oracle) (fun k => p.stepSteps oracle costModel k) := by
  have hwf := L.wf (Lin.lower_linearize_wf hl p.memBytes)
  have hS : (pkgP (plat {}) k c mb P' A symTab lo N).Laws := pkgP_laws hk platOk_win hA hwf hN
  obtain ⟨h1, h2, h3⟩ := Sel.select_lower_sound (S' := pkgP (plat {}) k c mb _ A symTab lo N) costModel laws
    hl hH L hS (pkgP_fits hA hI.1 hl) hI oracle hQ
  refine ⟨h1, h2, fun n s hn => ?_,
    Machine.Exec.StepsWithin.of_instrs _ <| Sel.select_lower_cost (S' := pkgP (plat {}) k c mb _ A symTab lo N) hl hH L hS (pkgP_fits hA hI.1 hl)
      hb hI oracle hQ⟩
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hn
  show (s₀.regs.gpr .rsp - t.1.regs.gpr .rsp).toNat ≤ _
  rw [hI.1.sp]
  exact h3 n t ht

/-- The selection of the Windows backend is the platform's selection with the start function as
entry. -/
theorem select_win {P : Lin.Prog} {AP : Asm.Prog arch} (h : (winBackend {}).select P = .ok AP) :
    ∃ A, selectFb (Compile.x64K {}) (Compile.x64C {}) P ({} : Compile.Options).sel (plat {}) = .ok A ∧
      startMain A = AP := by
  have e : (winBackend {}).select P =
      (selectFb (Compile.x64K {}) (Compile.x64C {}) P ({} : Compile.Options).sel (plat {})).map
        startMain := rfl
  rw [e] at h
  revert h
  cases selectFb (Compile.x64K {}) (Compile.x64C {}) P ({} : Compile.Options).sel (plat {}) with
  | error => intro h; cases h
  | ok A => intro h; cases h; exact ⟨A, rfl, rfl⟩

/-- The Lin pass of the Windows backend, as a lock-step refinement at the register locations the
selection on the Windows platform uses. -/
def prep_lock (P : Lin.Prog) :
    RegAlloc.Lock P (Compile.x64WinPrep {} {} P)
      (kcUsed (Compile.x64K {}) (Compile.x64C {}) (Compile.x64WinPrep {} {} P)
        ({} : Compile.Options).sel (plat {})).1
      (kcUsed (Compile.x64K {}) (Compile.x64C {}) (Compile.x64WinPrep {} {} P)
        ({} : Compile.Options).sel (plat {})).2 :=
  Compile.prep_lock ({} : Compile.Options).noAbi _ _ _ _ (fun _ h => kcUsed_of_ok h) rfl P

/-- The compiler is sound for x64 Windows, for the oracles of `Oracle.WinResults`. -/
theorem _root_.Millipede.compile_sound_windows (p : Program) (b : ByteArray)
    (hc : compile p x64Windows = .ok b) (hs : p.Safe) :
    ∃ s₀, x64Windows.fmt.load b.data.toList = some s₀ ∧
      ∀ oracle : Oracle, oracle.WinResults →
        let m := Machine.run x64Windows s₀ oracle
        m.NeverStuck ∧
        TraceEq m.trace (p.events oracle) ∧
        m.StackWithin (p.stackBytes x64Windows.frameModel) ∧
        m.StepsWithin (p.events oracle) (fun k => p.stepCost k oracle x64Windows.costModel) := by
  obtain ⟨B, hB, -, q, hq, hb⟩ := Compile.compile_spec hc
  have hreg : Backend.of? x64Windows {} = some (winBackend {}) := rfl
  rw [hreg] at hB; cases hB
  obtain ⟨fp, AP, obj, img, hm, hl, hA, hbud, ho, hk, hw⟩ := Compile.bytesOf_spec hb
  obtain ⟨A, hA', rfl⟩ := select_win hA
  have hL := checks_lawful hm
  simp only [Compile.checks, Bool.and_eq_true] at hm
  have hH : Flat.MemHyp q := Flat.MemHyp.of_checks hl hm.2 hL (Opt.Sim.safe hq hs)
  have hst := Lin.lower_linearize_stackBytes_le x64Windows.frameModel hl q.memBytes
  let P' := Compile.x64WinPrep {} {} (Lin.linearize fp q.memBytes)
  let L := prep_lock (Lin.linearize fp q.memBytes)
  let kc := kcUsed (Compile.x64K {}) (Compile.x64C {}) P' ({} : Compile.Options).sel (plat {})
  have hkc : KC kc.1 kc.2 := by
    obtain ⟨h1, h2⟩ := kcUsed_le (Compile.x64K {}) (Compile.x64C {}) P' ({} : Compile.Options).sel
      (plat {})
    have e1 : Compile.x64K {} ≤ X64.maxK := by unfold Compile.x64K; (try split) <;> omega
    have e2 : Compile.x64C {} ≤ X64.maxC := by unfold Compile.x64C; decide
    exact ⟨Nat.le_trans h1 e1, Nat.le_trans h2 e2⟩
  have hw' : fmt.write img = .ok b.data.toList := hw
  obtain ⟨e, he, symTab, lo, N, hI0, hSN⟩ := init_win hA' ho hk (Nat.le_add_right _ _) hw'
  obtain ⟨fn, hfn⟩ : ∃ fn, P'.funs[P'.main]? = some fn :=
    ⟨_, List.getElem?_eq_getElem (Sel.select_spec (select_okP hA')).2.1⟩
  refine ⟨_, fmt_load_write hw' he, fun oracle hQ => ?_⟩
  have hb : Sel.budgetOk (counts kc.1 kc.2 ({} : Compile.Options).sel (RegAlloc.Live.of P') (plat {}))
      costModel P' (Sel.potential (counts kc.1 kc.2 ({} : Compile.Options).sel (RegAlloc.Live.of P')
        (plat {})) costModel P').get = true := by
    simp only [winBackend, budgetOk] at hbud; exact hbud
  obtain ⟨h1, h2, h3, h4⟩ := run_of_init hkc hl hH L hA' hb hI0
    (Nat.le_trans (Nat.le_of_eq rfl) hSN) oracle hQ
  refine ⟨h1, Opt.Sim.events hq oracle ▸ h2,
    Machine.Exec.StackWithin.mono h3 (Nat.le_trans (stackBytes_win hfn)
      (Nat.le_trans (L.stackBytes frameModel) (Nat.le_trans hst (Opt.Sim.stackBytes_le hq)))), ?_⟩
  rw [← Opt.Sim.events hq oracle]
  exact h4.mono fun k => Nat.le_trans (q.stepSteps_le_stepCost oracle x64Windows.costModel k)
    (Opt.Sim.stepCost_le hq k oracle)

end X64.Win

namespace A64.MacLib

open RegAlloc.A64Reg

/-- From any start of the simulation on the macOS platform, the macOS machine running the code
that the register selector selected for a lowered program never gets stuck, produces the source
program's events, keeps its stack within the bound of the selected program and runs each reactor
step within `p.stepSteps oracle costModel k` instructions. -/
theorem run_of_init {k c : Nat} {mb : Sel.Flags} (hk : k ≤ 10 ∧ c ≤ 14)
    {p : Program} {fp : Flat.Prog} (hl : Flat.lower p = .ok fp) (hH : Flat.MemHyp p) {P' : Lin.Prog}
    (L : RegAlloc.Lock (Lin.linearize fp p.memBytes) P' k c) {A : Asm.Prog arch}
    (hA : select k c P' mb (plat {}) = .ok A) {C : Sel.Cert}
    (hb : Sel.budgetOk (counts k c mb (RegAlloc.Live.of P') (plat {})) costModel P' C = true)
    {symTab : String → Option UInt64} {lo N : Nat} {s₀ : State}
    (hI : InitP (plat {}) k c P' A symTab lo N s₀) (oracle : Oracle) :
    let m := Machine.run arm64MacOS s₀ oracle
    m.NeverStuck ∧ TraceEq m.trace (p.events oracle) ∧
      m.StackWithin (P'.stackBytes (A64.frameModel.words k c)) ∧
      m.StepsWithin (p.events oracle) (fun k => p.stepSteps oracle costModel k) := by
  have hA' := select_ok (k := k) (c := c) (mb := mb) hA
  have hwf := L.wf (Lin.lower_linearize_wf hl p.memBytes)
  have hS : (pkgP (plat {}) k c mb _ A symTab lo N).Laws :=
    Sel.pkg_laws A64.asm_laws hA' hwf (casesP hk platOk hA hwf hI.1.1.bound) (fun _ h => h.1.1.world)
      (fun _ h => by
        show (Sel.wa lo N - (_ : State).regs.x 31).toNat ≤ _; rw [h.1.1.sp]; simp)
      (entry_okP (plat {}) k c mb hk _ A symTab lo N hA hI.1.1.bound)
  obtain ⟨h1, h2, h3⟩ := Sel.select_lower_sound (S' := pkgP (plat {}) k c mb _ A symTab lo N) costModel A64.laws
    hl hH L hS (pkg_fits hA hI.1.1 _ _ _ hl) hI oracle trivial
  refine ⟨h1, h2, fun n s hn => ?_,
    Machine.Exec.StepsWithin.of_instrs _ <| Sel.select_lower_cost (S' := pkgP (plat {}) k c mb _ A symTab lo N) hl hH L hS (pkg_fits hA hI.1.1 _ _ _ hl) hb hI oracle trivial⟩
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hn
  show (s₀.regs.x 31 - t.1.regs.x 31).toNat ≤ _
  rw [hI.1.1.sp]
  exact h3 n t ht

/-- The selection of the macOS backend is the platform's selection with the start function as
entry. -/
theorem select_mac {P : Lin.Prog} {AP : Asm.Prog arch} (h : (macBackend {}).select P = .ok AP) :
    ∃ A, selectFb (Compile.a64K ({} : Compile.Options).noAbi) (Compile.a64C {}) P {} (plat {}) = .ok A ∧ startMain A = AP := by
  have e : (macBackend {}).select P =
      (selectFb (Compile.a64K ({} : Compile.Options).noAbi) (Compile.a64C {}) P {} (plat {})).map startMain := rfl
  rw [e] at h
  revert h
  cases selectFb (Compile.a64K ({} : Compile.Options).noAbi) (Compile.a64C {}) P {} (plat {}) with
  | error => intro h; cases h
  | ok A => intro h; cases h; exact ⟨A, rfl, rfl⟩

/-- The Lin pass of the macOS backend, as a lock-step refinement at the register locations the
selection on the macOS platform uses. -/
def prep_lock (P : Lin.Prog) :
    RegAlloc.Lock P (Compile.a64MacPrep {} {} P)
      (kcUsed (Compile.a64K ({} : Compile.Options).noAbi) (Compile.a64C {}) (Compile.a64MacPrep {} {} P) {} (plat {})).1
      (kcUsed (Compile.a64K ({} : Compile.Options).noAbi) (Compile.a64C {}) (Compile.a64MacPrep {} {} P) {} (plat {})).2 :=
  Compile.prep_lock ({} : Compile.Options).noAbi _ _ _ _ (fun _ h => kcUsed_of_ok h) rfl P

/-- The compiler is sound for arm64 macOS. -/
theorem _root_.Millipede.compile_sound_macos : CompileSound.Statement compile arm64MacOS := by
  intro p b hc hs
  obtain ⟨B, hB, -, q, hq, hb⟩ := Compile.compile_spec hc
  have hreg : Backend.of? arm64MacOS {} = some (macBackend {}) := rfl
  rw [hreg] at hB; cases hB
  obtain ⟨fp, AP, obj, img, hm, hl, hA, hbud, ho, hk, hw⟩ := Compile.bytesOf_spec hb
  obtain ⟨A, hA', rfl⟩ := select_mac hA
  have hL := checks_lawful hm
  simp only [Compile.checks, Bool.and_eq_true] at hm
  have hH : Flat.MemHyp q := Flat.MemHyp.of_checks hl hm.2 hL (Opt.Sim.safe hq hs)
  have hst := Lin.lower_linearize_stackBytes_le arm64MacOS.frameModel hl q.memBytes
  let L := prep_lock (Lin.linearize fp q.memBytes)
  let kc := kcUsed (Compile.a64K ({} : Compile.Options).noAbi) (Compile.a64C {})
    (Compile.a64MacPrep {} {} (Lin.linearize fp q.memBytes)) {} (plat {})
  have hkc : kc.1 ≤ 10 ∧ kc.2 ≤ 14 := by
    obtain ⟨h1, h2⟩ := kcUsed_le (Compile.a64K ({} : Compile.Options).noAbi) (Compile.a64C {})
      (Compile.a64MacPrep {} {} (Lin.linearize fp q.memBytes)) {} (plat {})
    have e1 : Compile.a64K ({} : Compile.Options).noAbi ≤ 10 := by unfold Compile.a64K; (try split) <;> omega
    have e2 : Compile.a64C {} ≤ 14 := by unfold Compile.a64C; decide
    exact ⟨Nat.le_trans h1 e1, Nat.le_trans h2 e2⟩
  have hw' : fmt.write img = .ok b.data.toList := hw
  obtain ⟨e, he, symTab, lo, N, hI0⟩ := init_mac hkc hA' ho hk hw'
  refine ⟨_, fmt_load_write hw' he, fun oracle => ?_⟩
  have hb : Sel.budgetOk (counts kc.1 kc.2 {} (RegAlloc.Live.of (Compile.a64MacPrep {} {}
      (Lin.linearize fp q.memBytes))) (plat {})) costModel (Compile.a64MacPrep {} {} (Lin.linearize fp q.memBytes))
      (Sel.potential (counts kc.1 kc.2 {} (RegAlloc.Live.of (Compile.a64MacPrep {} {}
        (Lin.linearize fp q.memBytes))) (plat {})) costModel (Compile.a64MacPrep {} {} (Lin.linearize fp q.memBytes))).get
      = true := by
    simp only [macBackend, budgetOk] at hbud; exact hbud
  obtain ⟨h1, h2, h3, h4⟩ := run_of_init hkc hl hH L hA' hb hI0 oracle
  refine ⟨h1, Opt.Sim.events hq oracle ▸ h2,
    Machine.Exec.StackWithin.mono h3 (Nat.le_trans (L.stackBytes A64.frameModel)
      (Nat.le_trans hst (Opt.Sim.stackBytes_le hq))), ?_⟩
  rw [← Opt.Sim.events hq oracle]
  exact h4.mono fun k => Nat.le_trans (q.stepSteps_le_stepCost oracle arm64MacOS.costModel k)
    (Opt.Sim.stepCost_le hq k oracle)

end A64.MacLib

end Millipede
