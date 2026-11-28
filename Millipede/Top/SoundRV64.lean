module

public import Millipede.Top.StackTight
public import Millipede.Top.PathBound
public import Millipede.Target.RV64.Init

@[expose] public section

/-!
# Soundness of the compiler on RV64 Linux

The composition of the passes is proved once for every lawful backend in `Top/Sound.lean`. This
file proves the laws of the RV64 backend, which are the ELF round trip, the loader's start, and
the simulation and instruction budget of the selected code at its register locations. From them
follows `compile_sound_rv64`, the statement `CompileSound.Statement compile rv64Linux` without
hypotheses, and with it the stack bound of the image, `compile_stack_tight_rv64`, and the bound of
each reactor step by the source's steps, `compile_path_rv64`.
-/

namespace Millipede

open RV64.Select RegAlloc in
/-- From any start of the RV64 loader, the RV64 machine running the code that the selector
selected for a lowered program never gets stuck, produces the source program's events, keeps its
stack within the bound of the selected program and runs each reactor step within
`p.stepSteps ω κ k` instructions. `P'` is any lock-step refinement `L` of the linearized program,
and the selected code passes the budget check. -/
theorem RV64.run_of_init {k c : Nat} {mb : Sel.Flags} (hk : k ≤ 12 ∧ c ≤ 10) {p : Program}
    {fp : Flat.Prog} (hl : Flat.lower p = .ok fp) (hH : Flat.MemHyp p) {P' : Lin.Prog}
    (L : Lock (Lin.linearize fp p.memBytes) P' k c) {A : Asm.Prog RV64.arch}
    (hA : select k c P' mb = .ok A) {C : Sel.Cert}
    (hb : Sel.budgetOk (counts k c mb (Live.of P') (farOf k c P' mb)) RV64.κ P' C = true)
    {σ : String → Option UInt64} {lo N : Nat} {img : Image}
    (hI : Init P' A σ lo N k c (img.init RV64.linux)) (ω : Oracle) :
    let m := Machine.run rv64Linux (img.init RV64.linux) ω
    m.NeverStuck ∧ TraceEq m.trace (p.events ω) ∧
      m.StackWithin (P'.stackBytes (φ.words k c)) ∧
      m.StepsWithin (p.events ω) (fun k => p.stepSteps ω RV64.κ k) := by
  have hwf := L.wf (Lin.lower_linearize_wf hl p.memBytes)
  have hS : (pkg k c mb _ A σ lo N).Laws :=
    Sel.pkg_laws RV64.asm_laws (select_ok hA) hwf (cases hk hA hwf hI.bound) (fun _ h => h.world)
      (fun _ h => by
        show (Sel.wa lo N - (_ : RV64.State).regs.x RV64.Reg.sp).toNat ≤ _; rw [h.sp]; simp)
      (by simp only [counts, entryLen]; omega) (entry_ok k c mb hk _ A σ lo N hA)
  obtain ⟨h1, h2, h3⟩ := Sel.select_lower_sound (S' := pkg k c mb _ A σ lo N) RV64.κ RV64.laws hl hH
    L hS (pkg_fits hA hI _ _ _ hl) hI ω trivial
  refine ⟨h1, h2, fun n s hn => ?_,
    Machine.Exec.StepsWithin.of_instrs _ <| Sel.select_lower_cost (S' := pkg k c mb _ A σ lo N) hl hH L hS (pkg_fits hA hI _ _ _ hl) hb hI ω trivial⟩
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hn
  show ((img.init RV64.linux).regs.x RV64.Reg.sp - t.1.regs.x RV64.Reg.sp).toNat ≤ _
  rw [hI.sp]
  exact h3 n t ht

/-- The Lin pass of the RV64 backend, as a lock-step refinement at the register locations the
selection uses. -/
def Compile.rv64Prep_lock (o : Compile.Options) (P : Lin.Prog) :
    RegAlloc.Lock P (Compile.rv64Prep o P)
      (RV64.Select.kcUsed (Compile.rv64K o) (Compile.rv64C o) (Compile.rv64Prep o P) o.selRV64).1
      (RV64.Select.kcUsed (Compile.rv64K o) (Compile.rv64C o) (Compile.rv64Prep o P) o.selRV64).2 :=
  Compile.prep_lock o (Compile.rv64Cls o (Compile.rv64C o)) (Compile.rv64Cls o 0) _
    (fun Q => RV64.Select.kcUsed (Compile.rv64K o) (Compile.rv64C o) Q o.selRV64)
    (fun _ h => by
      have := RV64.Select.kcUsed_of_ok (Compile.guarded_isOk h)
      unfold Compile.rv64Cls; cases o.abi <;> exact this) (Compile.rv64Cls_c o 0) P

open RV64.Select in
/-- The RV64 backend's laws, which are the ELF round trip, the loader's start, in which the
location registers are zero, and the simulation and cost of the selected code at the register
locations actually used. -/
theorem rv64Backend_laws (o : Compile.Options) : (rv64Backend o).Laws where
  load_write img bs hw := (Elf.rv64Linux_laws RV64.linux).load_write img bs hw
  run {p fp A objs img} hl hH hA hbud ho hlk := by
    let L := Compile.rv64Prep_lock o (Lin.linearize fp p.memBytes)
    let kc := kcUsed (Compile.rv64K o) (Compile.rv64C o)
      (Compile.rv64Prep o (Lin.linearize fp p.memBytes)) o.selRV64
    have hk : kc.1 ≤ 12 ∧ kc.2 ≤ 10 := by
      obtain ⟨h1, h2⟩ := kcUsed_le (Compile.rv64K o) (Compile.rv64C o)
        (Compile.rv64Prep o (Lin.linearize fp p.memBytes)) o.selRV64
      have e1 : Compile.rv64K o ≤ 12 := by unfold Compile.rv64K; split <;> (try split) <;> omega
      have e2 : Compile.rv64C o ≤ 10 := by unfold Compile.rv64C; split <;> omega
      exact ⟨Nat.le_trans h1 e1, Nat.le_trans h2 e2⟩
    have hA := Compile.guarded_ok hA
    obtain ⟨σ, lo, N, hI⟩ := init_of_link hk (select_ok (k := kc.1) (c := kc.2) (mb := o.selRV64) hA)
      ho hlk
    rw [Sel.link_stackSize hlk]
    exact ⟨L.stackBytes _, RV64.run_of_init (mb := o.selRV64) hk hl hH L hA hbud hI⟩

/-- The compiler is sound for RV64 Linux, with no hypotheses. This is the statement of
`Millipede.compile_sound` at `rv64Linux`, the instance of `compile_sound_of_backend` at
`rv64Backend`. -/
theorem compile_sound_rv64 : CompileSound.Statement compile rv64Linux :=
  compile_sound_of_backend rv64Backend (rv64Backend_laws {}) rfl

/-- `compile_sound_rv64` for every setting of the options, including register allocation turned
off. -/
theorem compileWith_sound_rv64 (o : Compile.Options) :
    CompileSound.Statement (compileWith o) rv64Linux :=
  compileWith_sound_of_backend o (rv64Backend o) (rv64Backend_laws o) rfl

/-- `compile_stack_tight` for RV64 Linux. -/
theorem compile_stack_tight_rv64 : CompileStack.Statement compile rv64Linux :=
  compileWith_stack_of_backend {} rv64Backend (rv64Backend_laws {}) rfl

/-- `CompilePath.Statement` for `compile`, which runs every Core pass, on RV64 Linux. -/
theorem compile_path_rv64 : CompilePath.Statement compile rv64Linux :=
  compileWith_path_of_backend {} rv64Backend (rv64Backend_laws {}) rfl
    (show rv64Linux.κ.prim ≤ rv64Linux.κ.div by decide)

end Millipede
