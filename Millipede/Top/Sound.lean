module

public import Millipede.Target.X64.Pipeline
public import Millipede.Object.ModuleInit
public import Millipede.Compile.LowerOf
public import Millipede.RegAlloc.Sound

@[expose] public section

/-!
# Soundness of the compiler

`compile_sound` says that for every program that `compile` compiles for `x64Linux` and that is
`Safe`, the bytes load, and for every oracle the machine never gets stuck, has exactly the source's
event trace, keeps its stack within `p.stackBytes X64.frameModel`, and in reactor step `k` does at
most `p.stepCost k oracle X64.costModel` work beyond the kernel's declared cost of its system calls.
It has no hypotheses.

The theorem is proved once for every lawful backend by `compile_sound_of_backend`, which composes
the passes that all backends share. These are the Core passes, the checks, the memory refinement
of every term the lowering accepts, and the stack bound of linearization. A backend proves its
`Backend.Laws`, which are the round trip of its loader and the simulation, loader start and
instruction budget of its selected code. `compile_sound` is the instance for x64, and
`compile_sound_arm64` in `Top/SoundA64.lean` is the instance for arm64.

The design is described in doc/design/trust.md.
-/

namespace Millipede

/-- The building blocks of a program, which are its lenses, constructors and splits, agree with
the layouts. -/
def Program.Lawful (p : Program) : Prop := p.init.Lawful ∧ p.step.Lawful

/-- What a backend proves. `load_write` says that the target's loader model maps the bytes its
writer produced to the image's initial state. `run` says that for an image the backend produced from
a lowered program `p` that meets the hypotheses of the memory refinement, through the program `Q`
that the passes before selection made, the image's stack size is at most the Lin bound, and the
machine from the image's initial state never gets stuck, has the source trace, keeps its stack
within the image's stack size, and runs each reactor step within the steps
`p.stepSteps oracle costModel k` that the source semantics takes in it. It holds for every list of
objects of the selected program. -/
structure Backend.Laws (B : Backend) : Prop where
  load_write : ∀ img bs, B.target.fmt.write img = .ok bs →
    B.target.fmt.load bs = some (img.init B.target.abi)
  run : ∀ {p : Program} {fp : Flat.Prog} {Q : Lin.Prog} {A : Asm.Prog B.arch} {objs : List Obj}
    {img : Image}, Flat.lower p = .ok fp → Flat.MemHyp p →
    B.prep (Lin.linearize fp p.memBytes) = .ok Q → B.select Q = .ok A → B.budgetOk Q = true →
    Asm.ObjectsOf B.asm A objs → Link.link (B.linkConfig Q) objs = .ok img →
    img.stackSize ≤ (Lin.linearize fp p.memBytes).stackBytes B.target.frameModel ∧
    ∀ oracle : Oracle, let m := Machine.run B.target (img.init B.target.abi) oracle
      m.NeverStuck ∧ TraceEq m.trace (p.events oracle) ∧ m.StackWithin img.stackSize ∧
      m.StepsWithin (p.events oracle) (fun k => p.stepSteps oracle B.target.costModel k)

namespace Compile

/-- What a successful pipeline of backend `B` did, pass by pass. -/
theorem bytesOf_spec {B : Backend} {p : Program} {bs : List UInt8} (h : bytesOf B p = .ok bs) :
    ∃ fp Q A obj img, checks p = true ∧ Flat.lower p = .ok fp ∧
      B.prep (Lin.linearize fp p.memBytes) = .ok Q ∧ B.select Q = .ok A ∧ B.budgetOk Q = true ∧
      B.assemble A = .ok obj ∧ Link.link (B.linkConfig Q) [obj] = .ok img ∧
      B.target.fmt.write img = .ok bs := by
  unfold bytesOf lowerAt at h
  cases hm : checks p with
  | false => simp [hm] at h; cases h
  | true =>
    simp only [hm, Bool.true_eq_false, ↓reduceIte] at h
    cases hl : Flat.lower p with
    | error => simp [hl] at h; cases h
    | ok fp =>
    simp only [hl, bind, Except.bind, pure, Except.pure] at h
    unfold backOf at h
    obtain ⟨img, hb, hw⟩ := Link.bind_ok h
    unfold backendOf at hb
    rw [Lin.linearizeTab_hoist] at hb
    obtain ⟨Q, hQ, hb⟩ := Link.bind_ok hb
    obtain ⟨A, hA, hb⟩ := Link.bind_ok hb
    cases hbud : B.budgetOk Q with
    | false => simp [hbud] at hb; cases hb
    | true =>
      simp only [hbud, Bool.true_eq_false, ↓reduceIte] at hb
      obtain ⟨obj, ho, hk⟩ := Link.bind_ok hb
      exact ⟨fp, Q, A, obj, img, rfl, rfl, hQ, hA, hbud, ho, hk, hw⟩

/-- What a successful `compileWith o` did, which is the pipeline of the backend registered for `t`
under `o`, run either on the source or on the result of the Core passes. -/
theorem compile_spec {o : Options} {p : Program} {t : Target} {b : ByteArray}
    (h : compileWith o p t = .ok b) :
    ∃ B, Backend.of? t o = some B ∧ checks p = true ∧ ∃ q, q.Sim t.costModel t.frameModel p ∧
      bytesOf B q = .ok b.data.toList := by
  unfold compileWith at h
  cases hr : compileRun o p t with
  | error => rw [hr] at h; cases h
  | ok r =>
    rw [hr] at h; cases h
    obtain ⟨bs, c⟩ := r
    cases hB : Backend.of? t o with
    | none => simp [compileRun, back, hB] at hr
    | some B =>
      obtain ⟨hb, hc⟩ := compileRun_spec hB hr
      refine ⟨B, rfl, ?_, _, c.optimize_sim t.costModel t.frameModel p, hb⟩
      rcases hc with hc | rfl
      · exact hc
      · rw [Opt.Config.optimize_none] at hb
        obtain ⟨-, -, -, -, -, hm, -⟩ := bytesOf_spec hb
        exact hm

end Compile

/-- `compile` refuses every program that the borrow checker rejects. -/
theorem compile_wf {o : Compile.Options} {p : Program} {t : Target} {b : ByteArray}
    (hc : compileWith o p t = .ok b) : p.wf = true := by
  obtain ⟨B, -, hm, -⟩ := Compile.compile_spec hc
  simp only [Compile.checks, Bool.and_eq_true] at hm
  exact hm.2

/-- Every program that passes the checks before lowering is lawful, because the checks require
every building block to carry a certificate of its law, and a certified term is lawful. -/
theorem checks_lawful {p : Program} (hm : Compile.checks p = true) : p.Lawful := by
  simp only [Compile.checks, Bool.and_eq_true] at hm
  exact ⟨p.init.lawful_of_certified hm.1.1, p.step.lawful_of_certified hm.1.2⟩

/-- Every program that `compile` accepts is lawful. -/
theorem compile_lawful {o : Compile.Options} {p : Program} {t : Target} {b : ByteArray}
    (hc : compileWith o p t = .ok b) : p.Lawful := by
  obtain ⟨B, -, hm, -⟩ := Compile.compile_spec hc
  exact checks_lawful hm

/-- A stack bound holds for every larger bound. -/
theorem Machine.Exec.StackWithin.mono {t : Target} {m : Machine.Exec t} {a b : Nat} (h : m.StackWithin a)
    (hab : a ≤ b) : m.StackWithin b := fun n s hs => Nat.le_trans (h n s hs) hab

/-- A step bound holds for every larger bound. -/
theorem Machine.Exec.StepsWithin.mono {t : Target} {m : Machine.Exec t} {ev : Nat → List Event}
    {a b : Nat → Nat} (h : m.StepsWithin ev a) (hab : ∀ k, a k ≤ b k) : m.StepsWithin ev b := by
  obtain ⟨marks, h0, h⟩ := h
  exact ⟨marks, h0, fun k => ⟨(h k).1, (h k).2.1, Nat.le_trans (h k).2.2 (Nat.add_le_add_right (hab k) _)⟩⟩

/-- The composition behind `compile_sound`. Let `q` be a program that the Core passes made of
`p` and that passes the checks, and let the passes of a lawful backend take it to the selected
program `A`. Then any objects of `A` that link to an image the writer turns into `bs` give the
conclusions of `compile_sound` for `p`, whether they are the one object of the whole program or
the objects of a split. -/
theorem Compile.sound_of_objects {B : Backend} (hB : B.Laws) {p q : Program}
    (hq : q.Sim B.target.costModel B.target.frameModel p) (hs : p.Safe) {fp : Flat.Prog} {A : Asm.Prog B.arch}
    {objs : List Obj} {img : Image} {bs : List UInt8} (hm : checks q = true)
    (hl : Flat.lower q = .ok fp) {Q : Lin.Prog} (hQ : B.prep (Lin.linearize fp q.memBytes) = .ok Q)
    (hA : B.select Q = .ok A) (hbud : B.budgetOk Q = true) (ho : Asm.ObjectsOf B.asm A objs)
    (hk : Link.link (B.linkConfig Q) objs = .ok img)
    (hw : B.target.fmt.write img = .ok bs) :
    ∃ s₀, B.target.fmt.load bs = some s₀ ∧ ∀ oracle : Oracle,
      let m := Machine.run B.target s₀ oracle
      m.NeverStuck ∧ TraceEq m.trace (p.events oracle) ∧ m.StackWithin (p.stackBytes B.target.frameModel) ∧
        m.StepsWithin (p.events oracle) (fun k => p.stepCost k oracle B.target.costModel) := by
  have hL := checks_lawful hm
  simp only [checks, Bool.and_eq_true] at hm
  have hH : Flat.MemHyp q := Flat.MemHyp.of_checks hl hm.2 hL (Opt.Sim.safe hq hs)
  have hst := Lin.lower_linearize_stackBytes_le B.target.frameModel hl q.memBytes
  refine ⟨_, hB.load_write img _ hw, fun oracle => ?_⟩
  obtain ⟨hsz, hrun⟩ := hB.run hl hH hQ hA hbud ho hk
  obtain ⟨h1, h2, h3, h4⟩ := hrun oracle
  refine ⟨h1, Opt.Sim.events hq oracle ▸ h2,
    h3.mono (Nat.le_trans hsz (Nat.le_trans hst (Opt.Sim.stackBytes_le hq))), ?_⟩
  rw [← Opt.Sim.events hq oracle]
  exact h4.mono fun k => Nat.le_trans (q.stepSteps_le_stepCost oracle B.target.costModel k)
    (Opt.Sim.stepCost_le hq k oracle)

/-- `compile_sound` for every lawful backend. If `B` is the backend registered for its target
under options `o`, then `CompileSound.Statement (compileWith o) B.target` holds, for every
configuration of the Core passes and of register allocation, with or without the fallback. -/
theorem compileWith_sound_of_backend (o : Compile.Options) (B : Backend) (hB : B.Laws)
    (hreg : Backend.of? B.target o = some B) : CompileSound.Statement (compileWith o) B.target := by
  intro p b hc hs
  obtain ⟨B', hB', -, q, hq, h⟩ := Compile.compile_spec hc
  rw [hreg] at hB'; cases hB'
  obtain ⟨fp, Q, A, obj, img, hm, hl, hQ, hA, hbud, ho, hk, hw⟩ := Compile.bytesOf_spec h
  exact Compile.sound_of_objects hB hq hs hm hl hQ hA hbud (Asm.objectsOf_assemble ho) hk hw

/-- `compile_sound_of_backend` at the default options. -/
theorem compile_sound_of_backend (B : Backend) (hB : B.Laws) (hreg : Backend.of? B.target = some B) :
    CompileSound.Statement compile B.target :=
  compileWith_sound_of_backend {} B hB hreg

/-- The Lin passes before the allocation are a refinement counted in whole frames:
the identity operations as moves (`RegAlloc.Lock.idOps`) when `o.idOps`, then the branches on
comparisons (`RegAlloc.Branch.lock`) when `o.branches`. -/
def Compile.pre_lock (o : Compile.Options) (P : Lin.Prog) : RegAlloc.Lock P (Compile.pre o P) 0 0 :=
  let L₁ : RegAlloc.Lock P (if o.idOps then RegAlloc.idOps P else P) 0 0 :=
    if h : o.idOps then by simp only [h, ite_true]; exact RegAlloc.Lock.idOps P
    else by simp only [h]; exact RegAlloc.Lock.id P 0 0
  if h : o.branches then by
    unfold Compile.pre; simp only [h, ite_true]; exact L₁.trans (RegAlloc.Branch.lock _)
  else by unfold Compile.pre; simp only [h]; exact L₁

/-- The Lin passes of the options are a refinement at the register locations of `cl`, when they
accept the program: `pre_lock`, then the allocation's `alloc_lock`. -/
def Compile.prep_lock (o : Compile.Options) (cl : RegAlloc.Alloc.Classes) (P : Lin.Prog)
    {Q : Lin.Prog} (h : Compile.prep o cl P = .ok Q) : RegAlloc.Lock P Q cl.k cl.c :=
  (Compile.pre_lock o P).trans
    (RegAlloc.alloc_lock { cl with callerFirst := o.allocCf, copies := o.copies } (Compile.pre o P) h)

/-- The x64 backend's laws, for every setting of the options. They are the ELF round trip, the
loader's start, in which the location registers are zero, and the simulation and cost of the
selected code at the backend's register locations, composed with the allocation's lock-step
refinement. -/
theorem x64Backend_laws (o : Compile.Options) : (x64Backend o).Laws where
  load_write img bs hw := (Elf.x64Linux_laws X64.linux).load_write img bs hw
  run {p fp Q A objs img} hl hH hQ hA hbud ho hk := by
    have L := Compile.prep_lock o _ _ hQ
    rw [Compile.x64Cls_k, Compile.x64Cls_c] at L
    have hkc : X64.KC (Compile.x64K o) (Compile.x64C o) :=
      ⟨by unfold Compile.x64K; (try split) <;> omega, by unfold Compile.x64C; decide⟩
    have hA := Compile.guarded_ok hA
    have hok : (X64.select (Compile.x64K o) (Compile.x64C o) Q o.selX64).isOk = true := by
      rw [hA]; rfl
    have hbud : X64.budgetOk (Compile.x64K o) (Compile.x64C o) X64.costModel Q o.selX64 = true := by
      rw [X64.budgetOk_eq_fast, X64.budgetOkFast, X64.kcUsed_of_ok hok]; exact hbud
    unfold X64.budgetOk at hbud
    rw [X64.kcUsed_of_ok hok] at hbud
    obtain ⟨symTab, lo, N, hI⟩ := X64.init_of_link hA ho hk
    rw [Sel.link_stackSize hk]
    exact ⟨L.stackBytes _, X64.run_of_init hkc hl hH L hA hbud hI⟩

/-- The compiler is sound for x64 Linux, with no hypotheses. For every program that compiles for
`x64Linux` and is `Safe`, the bytes load, and for every oracle the machine never gets stuck, has
exactly the source's event trace, keeps its stack within `p.stackBytes X64.frameModel`, and in
reactor step `k` does at most `p.stepCost k oracle X64.costModel` work beyond the kernel's declared
cost of its system calls. -/
theorem compile_sound : CompileSound.Statement compile x64Linux :=
  compile_sound_of_backend x64Backend (x64Backend_laws {}) rfl

/-- `compile_sound` for every setting of the options. -/
theorem compileWith_sound (o : Compile.Options) : CompileSound.Statement (compileWith o) x64Linux :=
  compileWith_sound_of_backend o (x64Backend o) (x64Backend_laws o) rfl

end Millipede
