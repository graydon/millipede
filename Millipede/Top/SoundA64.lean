module

public import Millipede.Top.Sound
public import Millipede.RegAlloc.A64RegSound
public import Millipede.Object.ModuleInitA64

@[expose] public section

/-!
# Soundness of the compiler on arm64 Linux

The composition of the passes is proved once for every lawful backend in `Top/Sound.lean`. This
file proves the laws of the arm64 backend, which are the ELF round trip, the loader's start, and
the simulation and instruction budget of the selected code at its register locations. From them
follows `compile_sound_arm64`, the statement `CompileSound.Statement compile arm64Linux` without
hypotheses.
-/

namespace Millipede

open RegAlloc.A64Reg in
/-- From any start of the arm64 loader, the arm64 machine running the code that the register
selector selected for a lowered program never gets stuck, produces the source program's events,
keeps its stack within the bound of the selected program and runs each reactor step within
`p.stepSteps oracle costModel k` instructions. `P'` is any lock-step refinement `L` of the
linearized program, and the selected code passes the budget check. -/
theorem A64.run_of_init {k c : Nat} {mb : Sel.Flags} (hk : k ≤ 10 ∧ c ≤ 14) {p : Program}
    {fp : Flat.Prog} (hl : Flat.lower p = .ok fp) (hH : Flat.MemHyp p) {P' : Lin.Prog}
    (L : RegAlloc.Lock (Lin.linearize fp p.memBytes) P' k c) {A : Asm.Prog A64.arch}
    (hA : select k c P' mb = .ok A) {C : Sel.Cert}
    (hb : Sel.budgetOk (counts k c mb (RegAlloc.Live.of P')) A64.costModel P' C = true)
    {symTab : String → Option UInt64} {lo N : Nat} {img : Image}
    (hI : A64.Init P' A symTab lo N k c (img.init A64.linux)) (oracle : Oracle) :
    let m := Machine.run arm64Linux (img.init A64.linux) oracle
    m.NeverStuck ∧ TraceEq m.trace (p.events oracle) ∧
      m.StackWithin (P'.stackBytes (A64.frameModel.words k c)) ∧
      m.StepsWithin (p.events oracle) (fun k => p.stepSteps oracle A64.costModel k) := by
  have hA' := select_ok (k := k) (c := c) (mb := mb) hA
  have hwf := L.wf (Lin.lower_linearize_wf hl p.memBytes)
  have hI' : RegAlloc.A64Reg.Init k c _ A symTab lo N (img.init A64.linux) :=
    ⟨hI, fun x hx => init_zero img hk hx⟩
  have hS : (pkg k c mb _ A symTab lo N).Laws :=
    Sel.pkg_laws A64.asm_laws hA' hwf (cases hk hA hwf hI.bound) (fun _ h => h.1.world)
      (fun _ h => by
        show (Sel.wa lo N - (_ : A64.State).regs.x 31).toNat ≤ _; rw [h.1.sp]; simp)
      (entry_ok k c mb hk _ A symTab lo N hA hI.bound)
  obtain ⟨h1, h2, h3⟩ := Sel.select_lower_sound (S' := pkg k c mb _ A symTab lo N) A64.costModel A64.laws hl hH
    L hS (pkg_fits hA hI _ _ _ hl) hI' oracle trivial
  refine ⟨h1, h2, fun n s hn => ?_,
    Machine.Exec.StepsWithin.of_instrs _ <| Sel.select_lower_cost (S' := pkg k c mb _ A symTab lo N) hl hH L hS (pkg_fits hA hI _ _ _ hl) hb hI' oracle trivial⟩
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hn
  show ((img.init A64.linux).regs.x 31 - t.1.regs.x 31).toNat ≤ _
  rw [hI.sp]
  exact h3 n t ht

open RegAlloc.A64Reg in
/-- The arm64 backend's laws, which are the ELF round trip, the loader's start, in which the
location registers are zero, and the simulation and cost of the selected code at the backend's
register locations, composed with the allocation's lock-step refinement. -/
theorem a64Backend_laws (o : Compile.Options) : (a64Backend o).Laws where
  load_write img bs hw := (Elf.a64Linux_laws A64.linux).load_write img bs hw
  run {p fp Q A objs img} hl hH hQ hA hbud ho hlk := by
    have L := Compile.prep_lock o _ _ hQ
    rw [Compile.a64Cls_k, Compile.a64Cls_c] at L
    have hk : Compile.a64K o ≤ 10 ∧ Compile.a64C o ≤ 14 :=
      ⟨by unfold Compile.a64K; (try split) <;> omega, by unfold Compile.a64C; decide⟩
    have hA := Compile.guarded_ok hA
    have hok : (select (Compile.a64K o) (Compile.a64C o) Q o.selA64).isOk = true := by
      rw [hA]; rfl
    have hbud : budgetOk (Compile.a64K o) (Compile.a64C o) Q o.selA64 = true := by
      rw [budgetOk_eq_fast, budgetOkFast, kcUsed_of_ok hok]; exact hbud
    unfold budgetOk at hbud
    rw [kcUsed_of_ok hok] at hbud
    obtain ⟨symTab, lo, N, hI⟩ := A64.init_of_link (select_ok (mb := o.selA64) hA) ho hlk
    rw [Sel.link_stackSize hlk]
    exact ⟨L.stackBytes _, A64.run_of_init (mb := o.selA64) hk hl hH L hA hbud hI⟩

/-- The compiler is sound for arm64 Linux, with no hypotheses. This is the statement of
`Millipede.compile_sound` at `arm64Linux`, the instance of `compile_sound_of_backend` at
`a64Backend`. -/
theorem compile_sound_arm64 : CompileSound.Statement compile arm64Linux :=
  compile_sound_of_backend a64Backend (a64Backend_laws {}) rfl

/-- `compile_sound_arm64` for every setting of the options. -/
theorem compileWith_sound_arm64 (o : Compile.Options) :
    CompileSound.Statement (compileWith o) arm64Linux :=
  compileWith_sound_of_backend o (a64Backend o) (a64Backend_laws o) rfl

end Millipede
