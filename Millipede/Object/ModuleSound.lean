import Millipede.Top.SoundA64
import Millipede.Object.ModuleProof

/-!
# Soundness of the compiler that compiles module by module

`compileModular` lowers a program, splits it into modules, checks that the program the modules
make together renumbers the linearized program, compiles each module, links the objects, and
checks with `Mod.agree` that the linked bytes are those of the whole-program backend after
allocation on that program. `compileModular_spec` says what a successful run did. The checks of
`Mod.agree` give a refinement of the program the modules make together by an allocated program,
together with the selection, budget check, object, link and file of that allocated program. The
lowering's soundness, the renumbering's refinement `Lin.Renum.lock` and the backend's theorems for
a target then give every clause of `compile_sound` for the linked bytes, which is
`compileModular_sound`.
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
      Mod.agree T o srcs outs Q bs = .ok () ∧ b = ⟨bs.toArray⟩ := by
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
        obtain ⟨outs, -, h⟩ := Link.bind_ok h
        obtain ⟨bs, -, h⟩ := Link.bind_ok h
        obtain ⟨u, hu, h⟩ := Link.bind_ok h
        cases h
        exact ⟨T, srcs, _, _, outs, bs, fp, rfl, rfl, hfp, Lin.Renum.of_check hck.1,
          RegAlloc.wfCheck_sound hck.2, hu, rfl⟩
      · cases h

/-- A program `P'` refines `Q` when it comes from a refinement `Q1` of `Q` by a branch rewrite
`Qb` and an allocation, each of which is the identity when it is off (`b`, `r`) and is accepted
by its whole-program checker when it is on. -/
theorem Mod.lock_seq {Q Q1 Qb P' : Lin.Prog} {k c : Nat} {FS : Array (Array (List RegAlloc.Branch.Fact))}
    {maps : Array (Array RegAlloc.LocMap)} (L1 : RegAlloc.Lock Q Q1 0 0) {b r : Bool}
    (hb : b = false → Qb = Q1) (hr : r = false → P' = Qb)
    (hc : ((!b || RegAlloc.Branch.check Q1 Qb FS) &&
      (!r || (RegAlloc.check Qb P' maps && RegAlloc.frameOk k c Qb P'))) = true) :
    Nonempty (RegAlloc.Lock Q P' k c) := by
  have L2 : RegAlloc.Lock Q1 Qb 0 0 := by
    cases b
    · rw [hb rfl]; exact RegAlloc.Lock.id Q1 0 0
    · simp only [Bool.and_eq_true, Bool.not_true, Bool.false_or] at hc
      exact RegAlloc.Branch.lockOfCheck hc.1
  have L3 : RegAlloc.Lock Qb P' k c := by
    cases r
    · rw [hr rfl]; exact RegAlloc.Lock.id Qb k c
    · simp only [Bool.and_eq_true, Bool.not_true, Bool.false_or] at hc
      exact RegAlloc.lockOfCheck hc.2.1 hc.2.2
  exact ⟨L1.trans (L2.trans L3)⟩

/-- A conditional whose result is `.ok y` took its first branch, which gives `y`. -/
theorem Mod.ite_ok {α : Type} {c : Prop} [Decidable c] {x y : α} {e : String}
    (h : (if c then Except.ok x else Except.error e) = Except.ok y) : c ∧ x = y := by
  split at h
  · cases h; exact ⟨‹_›, rfl⟩
  · cases h

/-- The program that `Mod.allocated` accepts refines the program the modules make together. -/
theorem Mod.lock_of_allocated {o : Compile.Options} {k c : Nat} {srcs : List Src}
    {pss : List Passes} {Q P' : Lin.Prog} (h : Mod.allocated o k c srcs pss Q = .ok P') :
    Nonempty (RegAlloc.Lock Q P' k c) := by
  obtain ⟨hc, rfl⟩ := Mod.ite_ok h
  have L1 : RegAlloc.Lock Q (if o.idOps then RegAlloc.idOps Q else Q) 0 0 := by
    split
    · exact RegAlloc.Lock.idOps Q
    · exact RegAlloc.Lock.id Q 0 0
  exact Mod.lock_seq L1 (fun h => by simp [h]) (fun h => by simp [h]) hc

/-- A check by `Mod.agree` gives an allocated program that refines the program the modules make
together and from which the whole-program backend makes the linked bytes. -/
theorem Mod.agree_ok {T : Tgt} {o : Compile.Options} {srcs : List Src} {outs : List Out}
    {Q : Lin.Prog} {bs : List UInt8} (h : Mod.agree T o srcs outs Q bs = .ok ()) :
    ∃ P', Nonempty (RegAlloc.Lock Q P' T.k T.c) ∧ T.whole P' = .ok bs := by
  unfold Mod.agree at h
  obtain ⟨pss, -, h⟩ := Link.bind_ok h
  obtain ⟨P', hP, h⟩ := Link.bind_ok h
  obtain ⟨bs', hw, h⟩ := Link.bind_ok h
  split at h
  · rename_i he
    simp only [beq_iff_eq] at he
    exact ⟨P', Mod.lock_of_allocated hP, he ▸ hw⟩
  · cases h

/-- What the whole-program x64 backend did when it made `bs` from `P`. -/
theorem Mod.x64_whole {o : Compile.Options} {P : Lin.Prog} {bs : List UInt8}
    (h : (x64Tgt o).whole P = .ok bs) :
    ∃ (A : Asm.Prog X64.arch) (N : Sel.Cert) (obj : Obj) (img : Image),
      X64.select (Compile.x64K o) (Compile.x64C o) P o.sel = .ok A ∧
      Sel.budgetOk (X64.counts (Compile.x64K o) (Compile.x64C o) o.sel (RegAlloc.Live.of P))
        X64.κ P N = true ∧
      Asm.assemble X64.asm A = .ok obj ∧
      Link.link (Compile.linkConfigW (Compile.x64K o) (Compile.x64C o) P) [obj] = .ok img ∧
      x64Linux.fmt.write img = .ok bs := by
  obtain ⟨A, hA, h⟩ := Link.bind_ok h
  dsimp only at h
  split at h
  case isFalse => cases h
  rename_i hb
  obtain ⟨obj, ho, h⟩ := Link.bind_ok h
  obtain ⟨img, hi, h⟩ := Link.bind_ok h
  have hok : (X64.select (Compile.x64K o) (Compile.x64C o) P o.sel).isOk = true := by rw [hA]; rfl
  have hb' : X64.budgetOk (Compile.x64K o) (Compile.x64C o) X64.κ P o.sel = true := by
    rw [X64.budgetOk_eq_fast]; unfold X64.budgetOkFast; rw [X64.kcUsed_of_ok hok]
    simpa using hb
  unfold X64.budgetOk at hb'
  rw [X64.kcUsed_of_ok hok] at hb'
  exact ⟨A, _, obj, img, hA, hb', ho, hi, h⟩

/-- What the whole-program arm64 backend did when it made `bs` from `P`. -/
theorem Mod.a64_whole {o : Compile.Options} {P : Lin.Prog} {bs : List UInt8}
    (h : (a64Tgt o).whole P = .ok bs) :
    ∃ (A : Asm.Prog A64.arch) (N : Sel.Cert) (obj : Obj) (img : Image),
      RegAlloc.A64Reg.select (Compile.a64K o) (Compile.a64C o) P o.sel = .ok A ∧
      Sel.budgetOk (RegAlloc.A64Reg.counts (Compile.a64K o) (Compile.a64C o) o.sel
        (RegAlloc.Live.of P)) A64.κ P N = true ∧
      Asm.assemble A64.asm A = .ok obj ∧
      Link.link (Compile.linkConfigA64W (Compile.a64K o) (Compile.a64C o) P) [obj] = .ok img ∧
      arm64Linux.fmt.write img = .ok bs := by
  obtain ⟨A, hA, h⟩ := Link.bind_ok h
  dsimp only at h
  split at h
  case isFalse => cases h
  rename_i hb
  obtain ⟨obj, ho, h⟩ := Link.bind_ok h
  obtain ⟨img, hi, h⟩ := Link.bind_ok h
  have hok : (RegAlloc.A64Reg.select (Compile.a64K o) (Compile.a64C o) P o.sel).isOk = true := by
    rw [hA]; rfl
  have hb' : RegAlloc.A64Reg.budgetOk (Compile.a64K o) (Compile.a64C o) P o.sel = true := by
    rw [RegAlloc.A64Reg.budgetOk_eq_fast]; unfold RegAlloc.A64Reg.budgetOkFast
    rw [RegAlloc.A64Reg.kcUsed_of_ok hok]
    simpa using hb
  unfold RegAlloc.A64Reg.budgetOk at hb'
  rw [RegAlloc.A64Reg.kcUsed_of_ok hok] at hb'
  exact ⟨A, _, obj, img, hA, hb', ho, hi, h⟩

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

/-! ## The statement -/

/-- The compiler that compiles module by module is sound on both targets, for every setting of the
options, every assignment of functions to modules and every set of further functions. -/
theorem compileModular_sound : Mod.compileModular_sound.Statement := by
  intro o modOf top extras
  constructor
  · intro p b hc hs
    obtain ⟨T, srcs, Q, π, outs, bs, fp, hT, hm, hl, hR, hQ, hag, rfl⟩ := compileModular_spec hc
    obtain rfl : T = x64Tgt o := by simpa [Tgt.of?] using hT.symm
    obtain ⟨P', ⟨L⟩, hw⟩ := Mod.agree_ok hag
    obtain ⟨A, N, obj, img, hA, hbud, hob, hlk, hwr⟩ := Mod.x64_whole hw
    have hk : X64.KC (Compile.x64K o) (Compile.x64C o) :=
      ⟨by unfold Compile.x64K; split <;> (try split) <;> omega,
        by unfold Compile.x64C; split <;> omega⟩
    exact x64_sound_of_parts hm hl hs hk ((hR.lock fun _ => hQ).trans L) hA hbud
      (Asm.objectsOf_assemble hob) hlk hwr
  · intro p b hc hs
    obtain ⟨T, srcs, Q, π, outs, bs, fp, hT, hm, hl, hR, hQ, hag, rfl⟩ := compileModular_spec hc
    obtain rfl : T = a64Tgt o := by simpa [Tgt.of?, x64Linux, arm64Linux] using hT.symm
    obtain ⟨P', ⟨L⟩, hw⟩ := Mod.agree_ok hag
    obtain ⟨A, N, obj, img, hA, hbud, hob, hlk, hwr⟩ := Mod.a64_whole hw
    have hk : Compile.a64K o ≤ 10 ∧ Compile.a64C o ≤ 14 :=
      ⟨by unfold Compile.a64K; split <;> omega, by unfold Compile.a64C; split <;> omega⟩
    exact a64_sound_of_parts hm hl hs hk ((hR.lock fun _ => hQ).trans L) hA hbud
      (Asm.objectsOf_assemble hob) hlk hwr

end Millipede
