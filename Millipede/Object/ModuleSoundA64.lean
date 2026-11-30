module

public import Millipede.Object.ModuleSound
public import Millipede.Object.ModuleInitA64
public import Millipede.Top.SoundA64

@[expose] public section

/-!
# Soundness of the compiler that compiles module by module on arm64

The arm64 case of `compileModular_sound`: the modules' passes, the arm64 selector and its budget
check, and the link of the renamed objects give every clause of `compile_sound` on arm64 Linux.
-/

namespace Millipede

open Millipede.Mod

namespace Mod

open RegAlloc.A64Reg in
/-- On arm64, any refinement of the linearized program by an allocated program whose selection and
budget check are given, linked into an image whose start is the starting condition of the
selected program, has the conclusion of `compile_sound` for the file of the image. -/
theorem a64_sound_of_parts {p : Program} {fp : Flat.Prog} {k c : Nat} {P' : Lin.Prog}
    {mb : Sel.Flags} {A : Asm.Prog A64.arch} {N : Sel.Cert} {img : Image}
    {bs : List UInt8} (hm : Compile.checks p = true) (hl : Flat.lower p = .ok fp) (hs : p.Safe)
    (hk : k ≤ 10 ∧ c ≤ 14) (L : RegAlloc.Lock (Lin.linearize fp p.memBytes) P' k c)
    (hA : select k c P' mb = .ok A)
    (hb : Sel.budgetOk (counts k c mb (RegAlloc.Live.of P')) A64.costModel P' N = true)
    (hI : ∃ symTab lo N0, A64.Init P' A symTab lo N0 k c (img.init A64.linux))
    (hw : arm64Linux.fmt.write img = .ok bs) : SoundFor arm64Linux p bs := by
  have hL := checks_lawful hm
  simp only [Compile.checks, Bool.and_eq_true] at hm
  have hH : Flat.MemHyp p := Flat.MemHyp.of_checks hl hm.2 hL hs
  have hst := Lin.lower_linearize_stackBytes_le arm64Linux.frameModel hl p.memBytes
  refine ⟨_, (Elf.a64Linux_laws A64.linux).load_write img _ hw, fun oracle => ?_⟩
  obtain ⟨symTab, lo, N0, hI⟩ := hI
  obtain ⟨h1, h2, h3, h4⟩ := A64.run_of_init hk hl hH L hA hb hI oracle
  exact ⟨h1, h2, h3.mono (Nat.le_trans (L.stackBytes _) hst),
    h4.mono fun k => p.stepSteps_le_stepCost oracle _ k⟩

end Mod

/-- The statement of `compile_sound` for the compiler that compiles module by module on arm64
Linux, for every setting of the options, every assignment of functions to modules and every set of
further functions that the modules hold. -/
def Mod.compileModular_sound_arm64.Statement : Prop :=
  ∀ (o : Compile.Options) (modOf : String → String) (top : String) (extras : FnTable),
    CompileSound.Statement (compileModular o modOf top extras) arm64Linux

/-- The compiler that compiles module by module is sound on arm64 Linux. -/
theorem compileModular_sound_arm64 : Mod.compileModular_sound_arm64.Statement := by
  intro o modOf top extras p b hc hs
  obtain ⟨T, srcs, Q, ρ, cov, outs, bs, fp, q, hT, hq, hm, hl, hR, hin, hQ, hlast, hca, hlk, rfl,
    rfl⟩ := compileModular_spec hc
  obtain rfl : T = a64Tgt o := by simpa [Tgt.of?, x64Linux, arm64Linux] using hT.symm
  obtain ⟨s, hs', ht⟩ := (Option.any_eq_true _ _).1 hlast
  obtain ⟨pss, R⟩ := Run.of_compileAll hca
  have hmain := R.main_succ hs' ht
  obtain ⟨L⟩ := R.lock (R.main_lt hs' ht)
  obtain ⟨A, hA, hAm, hAb, hf, hd⟩ := R.a64_select (combined srcs).1 (by omega)
  obtain ⟨img, hli, hw⟩ := Link.bind_ok hlk
  obtain ⟨keep, hk, objs, H⟩ := R.link hs' ht hli a64_renLaws hf hd hAb
  have hlv := R.live_of (combined srcs).1 (by omega)
  have hlv' : RegAlloc.Live.of { (combined srcs).1 with funs := funsP srcs pss } =
      some (RegAlloc.Live.compute { (combined srcs).1 with funs := funsP srcs pss }) := by
    rw [hlv, compute_eq]; rfl
  obtain ⟨A', hA', KS⟩ := a64_select_keepOnly hk hlv' (R.a64_far _) (symAgree_unrank _ _ _) hA
  obtain ⟨ho, hent, hlink⟩ := H A' KS
  have hk' : Compile.a64K o ≤ 10 ∧ Compile.a64C o ≤ 14 :=
    ⟨by unfold Compile.a64K; (try split) <;> omega, by unfold Compile.a64C; decide⟩
  exact SoundFor.of_sim hq (a64_sound_of_parts hm hl (Opt.Sim.safe hq hs) hk'
    (Lin.Renum.lockAfter ((hR.lockBack hin hQ).lock.trans L) (Lin.keepOnly_renum hk)
      fun hw => (Lin.keepOnly_renum hk).wf (fun _ _ hj => Lin.keepOnly_onto hj) hw) hA'
    (a64_budget_keepOnly hk hlv' (R.a64_far _) (R.a64_budget _ hmain hs' ht))
    (a64_init (RegAlloc.A64Reg.select_ok hA') ho hlink rfl rfl hent rfl) hw)


/-- `compileModular_sound` and `compileModular_sound_arm64` together. -/
theorem compileModular_sound_both (o : Compile.Options) (modOf : String → String) (top : String)
    (extras : FnTable) :
    CompileSound.Statement (compileModular o modOf top extras) x64Linux ∧
      CompileSound.Statement (compileModular o modOf top extras) arm64Linux :=
  ⟨compileModular_sound o modOf top extras, compileModular_sound_arm64 o modOf top extras⟩

end Millipede
