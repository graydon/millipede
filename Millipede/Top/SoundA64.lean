module

public import Millipede.Top.Sound
public import Millipede.RegAlloc.A64RegSound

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
`p.stepSteps ω κ k` instructions. `P'` is any lock-step refinement `L` of the linearized program,
and the selected code passes the budget check. -/
theorem A64.run_of_init {k c : Nat} {mb : Sel.Flags} (hk : k ≤ 10 ∧ c ≤ 14) {p : Program}
    {fp : Flat.Prog} (hl : Flat.lower p = .ok fp) (hH : Flat.MemHyp p) {P' : Lin.Prog}
    (L : RegAlloc.Lock (Lin.linearize fp p.memBytes) P' k c) {A : Asm.Prog A64.arch}
    (hA : select k c P' mb = .ok A) {C : Sel.Cert}
    (hb : Sel.budgetOk (counts k c mb (RegAlloc.Live.of P')) A64.κ P' C = true)
    {σ : String → Option UInt64} {lo N : Nat} {img : Image}
    (hI : A64.Init P' A σ lo N k c (img.init A64.linux)) (ω : Oracle) :
    let m := Machine.run arm64Linux (img.init A64.linux) ω
    m.NeverStuck ∧ TraceEq m.trace (p.events ω) ∧
      m.StackWithin (P'.stackBytes (A64.φ.words k c)) ∧
      m.StepsWithin (p.events ω) (fun k => p.stepSteps ω A64.κ k) := by
  have hA' := select_ok (k := k) (c := c) (mb := mb) hA
  have hwf := L.wf (Lin.lower_linearize_wf hl p.memBytes)
  have hI' : RegAlloc.A64Reg.Init k c _ A σ lo N (img.init A64.linux) :=
    ⟨hI, fun x hx => init_zero img hk hx⟩
  have hS : (pkg k c mb _ A σ lo N).Laws :=
    Sel.pkg_laws A64.asm_laws hA' hwf (cases hk hA hwf hI.bound) (fun _ h => h.1.world)
      (fun _ h => by
        show (Sel.wa lo N - (_ : A64.State).regs.x 31).toNat ≤ _; rw [h.1.sp]; simp)
      (by simp only [counts, A64.entryLen, A64.entryIs, List.length_cons]; omega)
      (entry_ok k c mb hk _ A σ lo N hA hI.bound)
  obtain ⟨h1, h2, h3⟩ := Sel.select_lower_sound (S' := pkg k c mb _ A σ lo N) A64.κ A64.laws hl hH
    L hS (pkg_fits hA hI _ _ _ hl) hI' ω trivial
  refine ⟨h1, h2, fun n s hn => ?_,
    Machine.Exec.StepsWithin.of_instrs _ <| Sel.select_lower_cost (S' := pkg k c mb _ A σ lo N) hl hH L hS (pkg_fits hA hI _ _ _ hl) hb hI' ω trivial⟩
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hn
  show ((img.init A64.linux).regs.x 31 - t.1.regs.x 31).toNat ≤ _
  rw [hI.sp]
  exact h3 n t ht

/-- The Lin pass of the arm64 backend, as a lock-step refinement at the register locations the
selection uses. -/
def Compile.a64Prep_lock (o : Compile.Options) (P : Lin.Prog) :
    RegAlloc.Lock P (Compile.a64Prep o P)
      (RegAlloc.A64Reg.kcUsed (Compile.a64K o) (Compile.a64C o) (Compile.a64Prep o P) o.selA64).1
      (RegAlloc.A64Reg.kcUsed (Compile.a64K o) (Compile.a64C o) (Compile.a64Prep o P) o.selA64).2 :=
  Compile.prep_lock o (Compile.a64Cls o (Compile.a64C o)) (Compile.a64Cls o 0) _
    (fun Q => RegAlloc.A64Reg.kcUsed (Compile.a64K o) (Compile.a64C o) Q o.selA64)
    (fun _ h => by
      have := RegAlloc.A64Reg.kcUsed_of_ok (Compile.guarded_isOk h)
      unfold Compile.a64Cls; cases o.abi <;> exact this) (Compile.a64Cls_c o 0) P

open RegAlloc.A64Reg in
/-- The arm64 backend's laws, which are the ELF round trip, the loader's start, in which the
location registers are zero, and the simulation and cost of the selected code at the register
locations actually used. -/
theorem a64Backend_laws (o : Compile.Options) : (a64Backend o).Laws where
  load_write img bs hw := (Elf.a64Linux_laws A64.linux).load_write img bs hw
  run {p fp A objs img} hl hH hA hbud ho hlk := by
    let L := Compile.a64Prep_lock o (Lin.linearize fp p.memBytes)
    let kc := kcUsed (Compile.a64K o) (Compile.a64C o) (Compile.a64Prep o (Lin.linearize fp p.memBytes)) o.selA64
    have hk : kc.1 ≤ 10 ∧ kc.2 ≤ 14 := by
      obtain ⟨h1, h2⟩ := kcUsed_le (Compile.a64K o) (Compile.a64C o)
        (Compile.a64Prep o (Lin.linearize fp p.memBytes)) o.selA64
      have e1 : Compile.a64K o ≤ 10 := by unfold Compile.a64K; split <;> (try split) <;> omega
      have e2 : Compile.a64C o ≤ 14 := by unfold Compile.a64C; split <;> omega
      exact ⟨Nat.le_trans h1 e1, Nat.le_trans h2 e2⟩
    have hA := Compile.guarded_ok hA
    obtain ⟨σ, lo, N, hI⟩ := A64.init_of_link (select_ok (k := kc.1) (c := kc.2) (mb := o.selA64) hA) ho hlk
    rw [Sel.link_stackSize hlk]
    exact ⟨L.stackBytes _, A64.run_of_init (mb := o.selA64) hk hl hH L hA hbud hI⟩

/-- The compiler is sound for arm64 Linux, with no hypotheses. This is the statement of
`Millipede.compile_sound` at `arm64Linux`, the instance of `compile_sound_of_backend` at
`a64Backend`. -/
theorem compile_sound_arm64 : CompileSound.Statement compile arm64Linux :=
  compile_sound_of_backend a64Backend (a64Backend_laws {}) rfl

/-- `compile_sound` and `compile_sound_arm64` for every setting of the options, including register
allocation turned off. -/
theorem compileWith_sound (o : Compile.Options) :
    CompileSound.Statement (compileWith o) x64Linux ∧
      CompileSound.Statement (compileWith o) arm64Linux :=
  ⟨compileWith_sound_of_backend o (x64Backend o) (x64Backend_laws o) rfl,
    compileWith_sound_of_backend o (a64Backend o) (a64Backend_laws o) rfl⟩

end Millipede
