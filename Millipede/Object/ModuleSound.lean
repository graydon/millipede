import Millipede.Top.SoundA64
import Millipede.Object.ModuleLink

/-!
# Soundness of the compiler that compiles module by module

`compileModular` lowers a program, splits it into modules, checks that the program the modules
make together renumbers the linearized program, compiles each module and links the objects.
`compileModular_spec` says what a successful run did. The modules' passes give a refinement of the
program the modules make together by the allocated program they make together, which the
backend's selector selects and whose budget check passes with the modules' potentials. The linked
objects are the objects of that selected program, renamed into the names of the linked program,
and the link reserves the program's stack bound and enters at its entry function, so the loader's
start of the image is the starting condition that the backend's theorems assume. The lowering's
soundness and the renumbering's refinement `Lin.Renum.lock` then give every clause of
`compile_sound` for the linked bytes, which is `compileModular_sound`.
-/

namespace Millipede

open Millipede.Mod

/-! ## The checks of the driver -/

/-- What a successful `compileModular` did. -/
theorem compileModular_spec {o : Compile.Options} {modOf : String → String} {top : String}
    {extras : FnTable} {p : Program} {t : Target} {b : ByteArray}
    (h : compileModular o modOf top extras p t = .ok b) :
    ∃ T srcs Q π outs bs fp, Tgt.of? t o = some T ∧ Compile.checks p = true ∧
      Flat.lower p = .ok fp ∧ Lin.Renum (Lin.linearize fp p.memBytes) Q π ∧ Q.Wf ∧
      srcs.getLast?.any (·.top.isSome) = true ∧ Mod.compileAll T o srcs = .ok outs ∧
      Mod.link T outs = .ok bs ∧ Q = (Mod.combined srcs).1 ∧ b = ⟨bs.toArray⟩ := by
  unfold compileModular at h
  cases hT : Tgt.of? t o with
  | none => rw [hT] at h; cases h
  | some T =>
    rw [hT] at h
    simp only at h
    obtain ⟨l, hl, h⟩ := Link.bind_ok h
    unfold Compile.lowerAt at hl
    cases hm : Compile.checks p with
    | false => simp [hm] at hl; cases hl
    | true =>
      simp only [hm, Bool.true_eq_false, ↓reduceIte] at hl
      obtain ⟨fp, hfp, hl⟩ := Link.bind_ok hl
      cases hl
      obtain ⟨srcs, hs, h⟩ := Link.bind_ok h
      obtain ⟨names, -, h⟩ := Link.bind_ok h
      split at h
      · rename_i hck
        simp only [Bool.and_eq_true] at hck
        split at h
        · rename_i hlast
          obtain ⟨outs, ho, h⟩ := Link.bind_ok h
          obtain ⟨bs, hb, h⟩ := Link.bind_ok h
          cases h
          exact ⟨T, srcs, _, _, outs, bs, fp, rfl, rfl, hfp, Lin.Renum.of_check hck.1,
            RegAlloc.wfCheck_sound hck.2, hlast, ho, hb, rfl, rfl⟩
        · cases h
      · cases h

/-! ## The image of a run of the backend's passes -/

/-- The conclusion of `compile_sound` for program `p`, target `t` and bytes `bs`. -/
def SoundFor (t : Target) (p : Program) (bs : List UInt8) : Prop :=
  ∃ s₀, t.fmt.load bs = some s₀ ∧ ∀ ω : Oracle,
    let m := Machine.run t s₀ ω
    m.NeverStuck ∧ TraceEq m.trace (p.events ω) ∧ m.StackWithin (p.stackBytes t.φ) ∧
      m.StepsWithin (p.events ω) (fun k => p.stepCost k ω t.κ)

/-- On x64, any refinement of the linearized program by an allocated program whose selection and
budget check are given, linked into an image whose start is the starting condition of the
selected program, has the conclusion of `compile_sound` for the file of the image. -/
theorem x64_sound_of_parts {p : Program} {fp : Flat.Prog} {k c : Nat} {P' : Lin.Prog}
    {mb : Sel.Flags} {A : Asm.Prog X64.arch} {N : Sel.Cert} {img : Image}
    {bs : List UInt8} (hm : Compile.checks p = true) (hl : Flat.lower p = .ok fp) (hs : p.Safe)
    (hk : X64.KC k c) (L : RegAlloc.Lock (Lin.linearize fp p.memBytes) P' k c)
    (hA : X64.select k c P' mb = .ok A)
    (hb : Sel.budgetOk (X64.counts k c mb (RegAlloc.Live.of P')) X64.κ P' N = true)
    (hI : ∃ σ lo N0, X64.Init k c P' A σ lo N0 (img.init X64.linux))
    (hw : x64Linux.fmt.write img = .ok bs) : SoundFor x64Linux p bs := by
  have hL := checks_lawful hm
  simp only [Compile.checks, Bool.and_eq_true] at hm
  have hH : Flat.MemHyp p := Flat.MemHyp.of_checks hl hm.2 hL hs
  have hst := Lin.lower_linearize_stackBytes_le x64Linux.φ hl p.memBytes
  refine ⟨_, (Elf.x64Linux_laws X64.linux).load_write img _ hw, fun ω => ?_⟩
  obtain ⟨σ, lo, N0, hI⟩ := hI
  obtain ⟨h1, h2, h3⟩ := X64.select_lower_sound hk p fp hl hH L hA hI ω
  refine ⟨h1, h2, ?_, Machine.Exec.StepsWithin.mono (X64.select_lower_cost hk p fp hl hH L hA hb hI ω)
    fun k => p.stepSteps_le_stepCost ω _ k⟩
  refine Machine.Exec.StackWithin.mono (fun n s hn => ?_) hst
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hn
  show ((img.init X64.linux).regs.gpr .rsp - t.1.regs.gpr .rsp).toNat ≤ _
  rw [hI.sp]
  exact h3 n t ht

open RegAlloc.A64Reg in
/-- On arm64, any refinement of the linearized program by an allocated program whose selection and
budget check are given, linked into an image whose start is the starting condition of the
selected program, has the conclusion of `compile_sound` for the file of the image. -/
theorem a64_sound_of_parts {p : Program} {fp : Flat.Prog} {k c : Nat} {P' : Lin.Prog}
    {mb : Sel.Flags} {A : Asm.Prog A64.arch} {N : Sel.Cert} {img : Image}
    {bs : List UInt8} (hm : Compile.checks p = true) (hl : Flat.lower p = .ok fp) (hs : p.Safe)
    (hk : k ≤ 10 ∧ c ≤ 14) (L : RegAlloc.Lock (Lin.linearize fp p.memBytes) P' k c)
    (hA : select k c P' mb = .ok A)
    (hb : Sel.budgetOk (counts k c mb (RegAlloc.Live.of P')) A64.κ P' N = true)
    (hI : ∃ σ lo N0, A64.Init P' A σ lo N0 k c (img.init A64.linux))
    (hw : arm64Linux.fmt.write img = .ok bs) : SoundFor arm64Linux p bs := by
  have hL := checks_lawful hm
  simp only [Compile.checks, Bool.and_eq_true] at hm
  have hH : Flat.MemHyp p := Flat.MemHyp.of_checks hl hm.2 hL hs
  have hst := Lin.lower_linearize_stackBytes_le arm64Linux.φ hl p.memBytes
  refine ⟨_, (Elf.a64Linux_laws A64.linux).load_write img _ hw, fun ω => ?_⟩
  have hA' := select_ok (k := k) (c := c) (mb := mb) hA
  obtain ⟨σ, lo, N0, hI⟩ := hI
  have hwf := L.wf (Lin.lower_linearize_wf hl p.memBytes)
  have hI' : Init k c _ A σ lo N0 (img.init A64.linux) := ⟨hI, fun x hx => init_zero img hk hx⟩
  have hlaws : (pkg k c mb _ A σ lo N0).Laws :=
    Sel.pkg_laws A64.asm_laws hA' hwf (cases hk hA hwf hI.bound) (fun _ h => h.1.world)
      (fun _ h => by
        show (Sel.wa lo N0 - (_ : A64.State).regs.x 31).toNat ≤ _; rw [h.1.sp]; simp)
      (by simp only [counts, A64.entryLen, A64.entryIs, List.length_cons]; omega)
      (entry_ok k c mb hk _ A σ lo N0 hA hI.bound)
  obtain ⟨h1, h2, h3⟩ := Sel.select_lower_sound (S' := pkg k c mb _ A σ lo N0) A64.κ A64.laws hl hH
    L hlaws hI' ω
  refine ⟨h1, h2, ?_, Machine.Exec.StepsWithin.mono
    (Sel.select_lower_cost (S' := pkg k c mb _ A σ lo N0) hl hH L hlaws hb hI' ω)
    fun k => p.stepSteps_le_stepCost ω _ k⟩
  refine Machine.Exec.StackWithin.mono (fun n s hn => ?_) hst
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hn
  show ((img.init A64.linux).regs.x 31 - t.1.regs.x 31).toNat ≤ _
  rw [hI.sp]
  exact Nat.le_trans (h3 n t ht) (L.stackBytes _)

/-! ## The statement -/

/-! ## The link of the modules -/

namespace Mod

variable {T : Tgt} {o : Compile.Options} {srcs : List Src} {outs : List Out} {pss : List Passes}

/-- What the link of the modules that `compileAll` compiled ran, when the module that holds the
entry comes last: the objects are linked in the order of the modules, they are objects of each
selected program that `hf`, `hd` and `hb` describe, renamed into the names of the linked program,
and the link enters at the entry function and reserves the stack bound of the program the modules
make together. -/
theorem Run.link (R : Run T o srcs outs pss) {s : Src} (hlast : srcs.getLast? = some s)
    (ht : s.top.isSome = true) {img : Image} (hli : linkImage T outs = .ok img)
    {ren : (String → String) → T.arch.SInstr → T.arch.SInstr} (RL : RenLaws T.asm ren)
    {A : Asm.Prog T.arch}
    (hf : ∀ f ∈ A.funs, ∃ m s out ps sel, ModSel T srcs outs pss m s out ps sel ∧
      ∃ r ∈ sel, renFn ren (globName srcs outs) f = renFn ren (fwdOf s out) r.1)
    (hd : ∀ d ∈ A.data, ∃ m s out ps sel, ModSel T srcs outs pss m s out ps sel ∧
      ∃ r ∈ sel, ∃ e ∈ r.2, (globName srcs outs d.1, d.2) = (fwdOf s out e.1, e.2))
    (hb : A.bss = [(Sel.memSym, (combined srcs).1.mem)]) :
    Asm.ObjectsOf T.asm (renP ren (globName srcs outs) A) (outs.map (·.obj)) ∧
      globName srcs outs (Sel.fnSym (combined srcs).1.main) = entrySym ∧
      Link.link (T.linkCfg entrySym ({ (combined srcs).1 with funs := funsP srcs pss }.stackBytes
        (T.target.φ.words T.k T.c))) (outs.map (·.obj)) = .ok img := by
  obtain ⟨hcl, hnd, hio⟩ := linkImage_ok hli
  obtain ⟨hon, main, hmn, hlink⟩ := hio (R.in_order hnd)
  rw [expList_names] at hnd
  have he := R.entry_name hlast ht
  have hmain : main = (combined srcs).1.main := by
    rw [idxOf_get (by rw [fnsOf_names hcl]; exact hnd) (by rw [fnsOf_names hcl]; exact he)] at hmn
    exact (Option.some.inj hmn).symm
  rw [hmain, R.fc_eq hcl hnd, stackOf_eq _ { (combined srcs).1 with funs := funsP srcs pss }] at hlink
  rw [List.getElem?_map] at he
  obtain ⟨sg, hsg, hname⟩ := Option.map_eq_some_iff.1 he
  exact ⟨R.objectsOf RL hf hd hb hlast ht hon, by rw [globName_fnSym hsg, hname], hlink⟩

end Mod

/-! ## The statement -/

/-- The compiler that compiles module by module is sound on both targets, for every setting of the
options, every assignment of functions to modules and every set of further functions. -/
theorem compileModular_sound : Mod.compileModular_sound.Statement := by
  intro o modOf top extras
  constructor
  · intro p b hc hs
    obtain ⟨T, srcs, Q, π, outs, bs, fp, hT, hm, hl, hR, hQ, hlast, hca, hlk, rfl, rfl⟩ :=
      compileModular_spec hc
    obtain rfl : T = x64Tgt o := by simpa [Tgt.of?] using hT.symm
    obtain ⟨s, hs', ht⟩ := (Option.any_eq_true _ _).1 hlast
    obtain ⟨pss, R⟩ := Run.of_compileAll hca
    have hmain := R.main_succ hs' ht
    obtain ⟨L⟩ := R.lock (R.main_lt hs' ht)
    obtain ⟨A, hA, hAm, hAb, hf, hd⟩ := R.x64_select (combined srcs).1 (by omega)
    obtain ⟨img, hli, hw⟩ := Link.bind_ok hlk
    obtain ⟨ho, hent, hlink⟩ := R.link hs' ht hli x64_renLaws hf hd hAb
    have hk : X64.KC (Compile.x64K o) (Compile.x64C o) :=
      ⟨by unfold Compile.x64K; split <;> (try split) <;> omega,
        by unfold Compile.x64C; split <;> omega⟩
    exact x64_sound_of_parts hm hl hs hk ((hR.lock fun _ => hQ).trans L) hA
      (R.x64_budget _ hmain hs' ht) (x64_init hA ho hlink rfl rfl hent rfl) hw
  · intro p b hc hs
    obtain ⟨T, srcs, Q, π, outs, bs, fp, hT, hm, hl, hR, hQ, hlast, hca, hlk, rfl, rfl⟩ :=
      compileModular_spec hc
    obtain rfl : T = a64Tgt o := by simpa [Tgt.of?, x64Linux, arm64Linux] using hT.symm
    obtain ⟨s, hs', ht⟩ := (Option.any_eq_true _ _).1 hlast
    obtain ⟨pss, R⟩ := Run.of_compileAll hca
    have hmain := R.main_succ hs' ht
    obtain ⟨L⟩ := R.lock (R.main_lt hs' ht)
    obtain ⟨A, hA, hAm, hAb, hf, hd⟩ := R.a64_select (combined srcs).1 (by omega)
    obtain ⟨img, hli, hw⟩ := Link.bind_ok hlk
    obtain ⟨ho, hent, hlink⟩ := R.link hs' ht hli a64_renLaws hf hd hAb
    have hk : Compile.a64K o ≤ 10 ∧ Compile.a64C o ≤ 14 :=
      ⟨by unfold Compile.a64K; split <;> omega, by unfold Compile.a64C; split <;> omega⟩
    exact a64_sound_of_parts hm hl hs hk ((hR.lock fun _ => hQ).trans L) hA
      (R.a64_budget _ hmain hs' ht)
      (a64_init (RegAlloc.A64Reg.select_ok hA) ho hlink rfl rfl hent rfl) hw

end Millipede
