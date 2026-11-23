import Millipede.Top.SoundA64
import Millipede.Object.ModuleProof

/-!
# Soundness of the compiler that compiles module by module, from the agreement of the modules

`compileModular` lowers a program, splits it into modules, checks that the program the modules make
together renumbers the linearized program, compiles each module and links the objects.
`compileModular_spec` says what a successful run did. The lowering's soundness, the renumbering's
refinement `Lin.Renum.lock` and the backend's theorems for a target then give every clause of
`compile_sound` for the linked image, once the modules' compiles are shown to be one run of the
backend's passes on the program they make together: a refinement of it by an allocated program
whose selection, budget check, objects and link give the image. `Mod.modulesX64.Statement` and
`Mod.modulesA64.Statement` state that agreement for each target, and `compileModular_sound_of`
derives the statement of soundness from them.
-/

namespace Millipede

open Millipede.Mod

/-- What a successful `compileModular` did. -/
theorem compileModular_spec {o : Compile.Options} {modOf : String → String} {top : String}
    {extras : FnTable} {p : Program} {t : Target} {b : ByteArray}
    (h : compileModular o modOf top extras p t = .ok b) :
    ∃ T srcs Q π outs bs fp, Tgt.of? t o = some T ∧ Compile.checks p = true ∧
      Flat.lower p = .ok fp ∧ Lin.Renum (Lin.linearize fp p.memBytes) Q π ∧ Q.Wf ∧
      (Mod.combined srcs).1 = Q ∧ Mod.compileAll T o srcs = .ok outs ∧ Mod.link T outs = .ok bs ∧
      b = ⟨bs.toArray⟩ := by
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
        obtain ⟨outs, ho, h⟩ := Link.bind_ok h
        obtain ⟨bs, hb, h⟩ := Link.bind_ok h
        cases h
        exact ⟨T, srcs, _, _, outs, bs, fp, rfl, rfl, hfp, Lin.Renum.of_check hck.1,
          RegAlloc.wfCheck_sound hck.2, rfl, ho, hb, rfl⟩
      · cases h

/-! ## The modules as one run of the backend -/

/-- The modules' compiles for x64 are one run of the x64 backend's passes on the program the
modules make together: a refinement of it by an allocated program, with register locations the
selector accepts, whose selection, budget check against some certificate, objects and link give
the bytes that `Mod.link` writes. -/
def Mod.modulesX64.Statement : Prop :=
  ∀ (o : Compile.Options) (T : Tgt) (srcs : List Src) (outs : List Out) (bs : List UInt8),
    Tgt.of? x64Linux o = some T → Mod.compileAll T o srcs = .ok outs → Mod.link T outs = .ok bs →
    (Mod.combined srcs).1.Wf →
    ∃ (k c : Nat) (P' : Lin.Prog) (A : Asm.Prog X64.arch) (objs : List Obj) (img : Image)
      (N : Sel.Cert), X64.KC k c ∧ Nonempty (RegAlloc.Lock (Mod.combined srcs).1 P' k c) ∧
      X64.select k c P' o.sel = .ok A ∧
      Sel.budgetOk (X64.counts k c o.sel (RegAlloc.Live.of P')) X64.κ P' N = true ∧
      Asm.ObjectsOf X64.asm A objs ∧ Link.link (Compile.linkConfigW k c P') objs = .ok img ∧
      x64Linux.fmt.write img = .ok bs

/-- The same agreement for arm64. -/
def Mod.modulesA64.Statement : Prop :=
  ∀ (o : Compile.Options) (T : Tgt) (srcs : List Src) (outs : List Out) (bs : List UInt8),
    Tgt.of? arm64Linux o = some T → Mod.compileAll T o srcs = .ok outs → Mod.link T outs = .ok bs →
    (Mod.combined srcs).1.Wf →
    ∃ (k c : Nat) (P' : Lin.Prog) (A : Asm.Prog A64.arch) (objs : List Obj) (img : Image)
      (N : Sel.Cert), k ≤ 10 ∧ c ≤ 14 ∧ Nonempty (RegAlloc.Lock (Mod.combined srcs).1 P' k c) ∧
      RegAlloc.A64Reg.select k c P' o.sel = .ok A ∧
      Sel.budgetOk (RegAlloc.A64Reg.counts k c o.sel (RegAlloc.Live.of P')) A64.κ P' N = true ∧
      Asm.ObjectsOf A64.asm A objs ∧ Link.link (Compile.linkConfigA64W k c P') objs = .ok img ∧
      arm64Linux.fmt.write img = .ok bs

/-! ## The image of a run of the backend's passes -/

/-- The conclusion of `compile_sound` for program `p`, target `t` and bytes `bs`. -/
def SoundFor (t : Target) (p : Program) (bs : List UInt8) : Prop :=
  ∃ s₀, t.fmt.load bs = some s₀ ∧ ∀ ω : Oracle,
    let m := Machine.run t s₀ ω
    m.NeverStuck ∧ TraceEq m.trace (p.events ω) ∧ m.StackWithin (p.stackBytes t.φ) ∧
      m.StepsWithin (p.events ω) (fun k => p.stepCost k ω t.κ)

/-- On x64, any refinement of the linearized program by an allocated program whose selection,
budget check, objects, link and file are given has the conclusion of `compile_sound`. -/
theorem x64_sound_of_parts {p : Program} {fp : Flat.Prog} {k c : Nat} {P' : Lin.Prog}
    {mb : Sel.Flags} {A : Asm.Prog X64.arch} {N : Sel.Cert} {objs : List Obj} {img : Image}
    {bs : List UInt8} (hm : Compile.checks p = true) (hl : Flat.lower p = .ok fp) (hs : p.Safe)
    (hk : X64.KC k c) (L : RegAlloc.Lock (Lin.linearize fp p.memBytes) P' k c)
    (hA : X64.select k c P' mb = .ok A)
    (hb : Sel.budgetOk (X64.counts k c mb (RegAlloc.Live.of P')) X64.κ P' N = true)
    (ho : Asm.ObjectsOf X64.asm A objs) (hk' : Link.link (Compile.linkConfigW k c P') objs = .ok img)
    (hw : x64Linux.fmt.write img = .ok bs) : SoundFor x64Linux p bs := by
  have hL := checks_lawful hm
  simp only [Compile.checks, Bool.and_eq_true] at hm
  have hH : Flat.MemHyp p := Flat.MemHyp.of_checks hl hm.2 hL hs
  have hst := Lin.lower_linearize_stackBytes_le x64Linux.φ hl p.memBytes
  refine ⟨_, (Elf.x64Linux_laws X64.linux).load_write img _ hw, fun ω => ?_⟩
  obtain ⟨σ, lo, N0, hI⟩ := X64.init_of_link hA ho hk'
  obtain ⟨h1, h2, h3⟩ := X64.select_lower_sound hk p fp hl hH L hA hI ω
  refine ⟨h1, h2, ?_, Machine.Exec.StepsWithin.mono (X64.select_lower_cost hk p fp hl hH L hA hb hI ω)
    fun k => p.stepSteps_le_stepCost ω _ k⟩
  refine Machine.Exec.StackWithin.mono (fun n s hn => ?_) hst
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hn
  show ((img.init X64.linux).regs.gpr .rsp - t.1.regs.gpr .rsp).toNat ≤ _
  rw [hI.sp]
  exact h3 n t ht

open RegAlloc.A64Reg in
/-- On arm64, any refinement of the linearized program by an allocated program whose selection,
budget check, objects, link and file are given has the conclusion of `compile_sound`. -/
theorem a64_sound_of_parts {p : Program} {fp : Flat.Prog} {k c : Nat} {P' : Lin.Prog}
    {mb : Sel.Flags} {A : Asm.Prog A64.arch} {N : Sel.Cert} {objs : List Obj} {img : Image}
    {bs : List UInt8} (hm : Compile.checks p = true) (hl : Flat.lower p = .ok fp) (hs : p.Safe)
    (hk : k ≤ 10 ∧ c ≤ 14) (L : RegAlloc.Lock (Lin.linearize fp p.memBytes) P' k c)
    (hA : select k c P' mb = .ok A)
    (hb : Sel.budgetOk (counts k c mb (RegAlloc.Live.of P')) A64.κ P' N = true)
    (ho : Asm.ObjectsOf A64.asm A objs)
    (hk' : Link.link (Compile.linkConfigA64W k c P') objs = .ok img)
    (hw : arm64Linux.fmt.write img = .ok bs) : SoundFor arm64Linux p bs := by
  have hL := checks_lawful hm
  simp only [Compile.checks, Bool.and_eq_true] at hm
  have hH : Flat.MemHyp p := Flat.MemHyp.of_checks hl hm.2 hL hs
  have hst := Lin.lower_linearize_stackBytes_le arm64Linux.φ hl p.memBytes
  refine ⟨_, (Elf.a64Linux_laws A64.linux).load_write img _ hw, fun ω => ?_⟩
  have hA' := select_ok (k := k) (c := c) (mb := mb) hA
  obtain ⟨σ, lo, N0, hI⟩ := A64.init_of_link hA' ho hk'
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

/-! ## The statement from the agreement of the modules -/

/-- The compiler that compiles module by module is sound on both targets, for every setting of the
options, every assignment of functions to modules and every set of further functions, when the
modules' compiles are one run of the backend's passes on the program they make together. -/
theorem compileModular_sound_of (hx : Mod.modulesX64.Statement) (ha : Mod.modulesA64.Statement) :
    Mod.compileModular_sound.Statement := by
  intro o modOf top extras
  constructor
  · intro p b hc hs
    obtain ⟨T, srcs, Q, π, outs, bs, fp, hT, hm, hl, hR, hQ, rfl, ho, hb, rfl⟩ :=
      compileModular_spec hc
    obtain ⟨k, c, P', A, objs, img, N, hk, ⟨L⟩, hA, hbud, hob, hlk, hw⟩ :=
      hx o T srcs outs bs hT ho hb hQ
    exact x64_sound_of_parts hm hl hs hk ((hR.lock fun _ => hQ).trans L) hA hbud hob hlk hw
  · intro p b hc hs
    obtain ⟨T, srcs, Q, π, outs, bs, fp, hT, hm, hl, hR, hQ, rfl, ho, hb, rfl⟩ :=
      compileModular_spec hc
    obtain ⟨k, c, P', A, objs, img, N, hk1, hk2, ⟨L⟩, hA, hbud, hob, hlk, hw⟩ :=
      ha o T srcs outs bs hT ho hb hQ
    exact a64_sound_of_parts hm hl hs ⟨hk1, hk2⟩ ((hR.lock fun _ => hQ).trans L) hA hbud hob hlk hw

end Millipede
