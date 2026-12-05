module

public import Millipede.Link.C.DriveC

@[expose] public section

/-!
# The run of a root module that calls C functions from the loader's start

The module that holds the entry function runs from the loader's start, with `main` at the bottom of
the stack. Its selected code first runs `main`'s entry sequence and then follows the module's run of
`CStep`, in which the C code answers each call of a C function. This file joins the two for a module
selected on a platform `Compile.cPlatOf al err`.

Theorem map. `main_beginC` runs `main`'s entry sequence to Lin's start `mainLinC`, related by
`cExtPkg`, as EntryRun's `main_begin` does on the platform `{}`. `ORcMain` adds the loader's start to
the relation `ORcSp`, `cDriveLawsMain` gives the driver's laws on it from `main_beginC` and
`orcC_step`, and `cDriveMain` runs the generic driver `drive` from the loader's start.
-/

namespace Millipede.Comp.X64

open Millipede.X64 (Regs)

section EntryC
variable {al : Lin.Prog → Bool} {err : String} {k c : Nat} {mb : Sel.Flags} {P : Lin.Prog} {A : Asm.Prog Millipede.X64.arch}
  {symTab : String → Option UInt64} {lo N : Nat} {lf : RegAlloc.LiveFn} {Ctx : Memory → Prop}
  {costModel : CostModel} {Ct : Sel.Cert} {fns : List CFn}

variable (al err k c mb P A symTab lo N lf) in
/-- Lin's start for a root module selected on `cPlatOf al err` and loaded at machine state `m₀`: `main` at
the bottom, its block in the top words of the stack region, the loader's bytes as the heap and the
stack oracle of the module's machine run from `m₀`. -/
noncomputable abbrev mainLinC (oracle : Oracle) (m₀ : MState Regs) : Lin.State :=
  P.init ((cConv al err k c mb .main lf).start P lo
    (Sel.ownRun Millipede.X64.linux (cConv al err k c mb .main lf) P A symTab oracle m₀).oracle m₀.mem.bytes
    (Millipede.X64.rootWord k c P N))

variable (al err k c mb P lf) in
/-- The instructions of `main`'s entry sequence. -/
abbrev entryLen : Nat := (Millipede.X64.counts k c mb (lf.live P) (Compile.cPlatOf al err)).entry P

open Millipede.X64 in
/-- From the loader's start `m₀`, `main`'s entry sequence runs to a state related by `cExtPkg` to
Lin's start `mainLinC`, within the stack bound throughout. The entry sequence passes no counted
call, so Lin's start sits at the beginning of the module's machine run, and Lin's heap is the
loader's memory, so it agrees with `m₀` outside the stack window. -/
theorem main_beginC (hsel : SelectedWith k c mb lf P A (Compile.cPlatOf al err)) (hcm : Sel.HasCode P P.main)
    {oracle : Oracle} {m₀ : State} (hI : Init k c P A symTab lo N m₀) :
    ∃ m₁, M.run oracle (m₀, 0) (entryLen al err k c mb P lf) = some (m₁, entryLen al err k c mb P lf) ∧
      RunAll oracle (Sel.SpBound (cConv al err k c mb .main lf) P lo N) (m₀, 0) (entryLen al err k c mb P lf) ∧
      (cExtPkg al err k c mb P A symTab lo N .main lf).Match oracle m₀
        (mainLinC al err k c mb P A symTab lo N lf oracle m₀) (m₁, entryLen al err k c mb P lf) := by
  obtain ⟨m₁, fn, f, a, j, L, hM⟩ := sim_entryW (pl := (Compile.cPlatOf al err)) hsel hcm
    ⟨hI, trivial, fun _ _ h => h.elim⟩
    (oracle := oracle) (so := (Sel.ownRun linux (cConv al err k c mb .main lf) P A symTab oracle m₀).oracle) 0
  have hL : M.run oracle (m₀, 0) (entryLen al err k c mb P lf) = some (m₁, entryLen al err k c mb P lf) := by
    simpa using L.run
  -- the entry leg passes no counted entry, so Lin's start sits in the machine run
  have h0 : (Sel.ownRun linux (cConv al err k c mb .main lf) P A symTab oracle m₀).state 0 = some (m₀, 0) := rfl
  have hst := Sel.machRun_state_add h0 hL
  rw [Nat.zero_add] at hst
  have hcnt := Sel.entryCount_none (Sel.ownRun linux (cConv al err k c mb .main lf) P A symTab oracle m₀)
    (k := 0) (n := entryLen al err k c mb P lf) fun i hi => by
      obtain ⟨t, ht⟩ := Sel.M_run_mid (A := arch) (abi := linux) (oracle := oracle) (m' := m₁) (m := m₀)
        (c := 0) (n' := i) (by rw [Nat.zero_add]; exact hL) (Nat.le_of_lt hi)
      exact (Sel.machRun_entryAt (Sel.machRun_state_add h0 ht)).trans
        (Sel.quiet_of_noCall (P := P) (AP := A) (symTab := symTab) L.quiet i hi _ ht)
  rw [Nat.zero_add] at hcnt
  exact ⟨m₁, hL, L.all.mono fun x ⟨i, h1, h2, h3⟩ => Sel.spBound_of_match hM h1 h2 h3,
    ⟨hI.distinct, _, ((cConv al err k c mb .main lf).flex P).refl _, ⟨hst, rfl, (hcnt.trans rfl).symm⟩,
      fn, f, a, j, hM⟩, fun _ _ => rfl⟩

variable (al err k c mb P A symTab lo N lf Ctx Ct) in
/-- The driver's relation of a root module from the loader's start `m₀` (proof-only): `ORcSp` below
`main`, or the loader's start itself with Lin's start `mainLinC`, at the potential of the entry
sequence and of Lin's start. -/
def ORcMain (oracle : Oracle) (m₀ : MState Regs) (s : Lin.State) (t : MX.State) (q : Int) : Prop :=
  ORcSp al err k c mb P A symTab lo N lf Ctx Ct .main oracle m₀ s t q ∨
    (s = mainLinC al err k c mb P A symTab lo N lf oracle m₀ ∧ t = (m₀, 0) ∧
      q = (entryLen al err k c mb P lf : Int) + Sel.pot P Ct s)

/-- The driver's laws for a root module from the loader's start `m₀`, whose memory is in the
context and at which Lin's start has its potential certified: the loader's start runs the entry
sequence (`main_beginC`) and then a step of the module's run (`orcC_step`), and every later state
steps by `orcC_step`. -/
theorem cDriveLawsMain {exts : List (String × CExt)}
    (H : CArm al err k c mb P A symTab lo N lf Ctx costModel Ct .main fns) (hC : CFnsOf exts P fns)
    {oracle : Oracle} {m₀ : MState Regs} (hI : Millipede.X64.Init k c P A symTab lo N m₀)
    (hc : Ctx m₀.mem) (hp : Sel.PotOk P Ct (mainLinC al err k c mb P A symTab lo N lf oracle m₀))
    {Inv : Lin.State → Prop} (I : CReachLaws costModel P fns oracle Inv) :
    DriveLaws oracle (CStep costModel P fns oracle) Inv
      (ORcMain al err k c mb P A symTab lo N lf Ctx Ct oracle m₀) (Sel.ticksAt P)
      (cExtPkg al err k c mb P A symTab lo N .main lf).SpOk where
  events s t q h := by
    rcases h with h | ⟨rfl, rfl, -⟩
    · exact (cDriveLaws (m₀ := m₀) H hC I).events s t q h
    · show m₀.world.events = World.init.events
      rw [hI.world]
  step s t q hI' h := by
    rcases h with h | ⟨rfl, rfl, rfl⟩
    · obtain ⟨s', e, t', q', hst, hI'', hrun, hR', hle, hall, hμ⟩ :=
        (cDriveLaws (m₀ := m₀) H hC I).step s t q hI' h
      exact ⟨s', e, t', q', hst, hI'', hrun, .inl hR', hle, hall, hμ⟩
    · -- the loader's start: the entry sequence, then one step of the module's run
      obtain ⟨m₁, hrun₀, hall₀, hM⟩ := main_beginC H.sel (H.code _) (oracle := oracle) hI
      have hc₁ : Ctx m₁.mem := H.stable _ _ (Millipede.X64.run_frame _ _ _ hrun₀) hc
      have hsp₁ := hall₀ _ (Nat.le_refl _) _ hrun₀
      obtain ⟨s', e, t', q', hst, hrun, hR', hle, hall, hμ⟩ :=
        orcC_step H hC (.inl ⟨_, hM, hp, rfl, hc₁⟩) hsp₁ (I.progress _ hI')
      refine ⟨s', entryLen al err k c mb P lf + e, t', q', hst, I.keep _ s' hI' hst,
        (Sem.run_add_of (S := MX) hrun₀ e).trans hrun, .inl ⟨hR', hall e (Nat.le_refl _) _ hrun⟩, ?_,
        hall₀.add hrun₀ hall, fun h0 => hμ (by omega)⟩
      simp only at hle ⊢
      omega

/-- A root module that calls C functions, started by the loader at `m₀` with `main` at the bottom,
runs as a run of `CStep` from Lin's start `mainLinC`, when `m₀` is a loader's start (`Init`) whose
memory is in the context, Lin's start has its potential certified and lies in the invariant of the
reached states. The machine never gets stuck and keeps its stack within the bound, the machine at
time `τ i` has the events of `run i`, every trace of the machine is a prefix of the events of some
`run i`, and the instructions between two times plus the potentials are paid by the Lin clock's
advance, with the entry sequence's instructions and the start's potential paid at the start. -/
theorem cDriveMain {exts : List (String × CExt)}
    (H : CArm al err k c mb P A symTab lo N lf Ctx costModel Ct .main fns) (hC : CFnsOf exts P fns)
    {oracle : Oracle} {m₀ : MState Regs} (hI : Millipede.X64.Init k c P A symTab lo N m₀)
    (hc : Ctx m₀.mem) (hp : Sel.PotOk P Ct (mainLinC al err k c mb P A symTab lo N lf oracle m₀))
    {Inv : Lin.State → Prop} (I : CReachLaws costModel P fns oracle Inv)
    (hI₀ : Inv (mainLinC al err k c mb P A symTab lo N lf oracle m₀)) :
    let m := Machine.run x64Linux m₀ oracle
    ∃ (run : Nat → Lin.State) (τ : Nat → Nat) (Q : Nat → Int),
      run 0 = mainLinC al err k c mb P A symTab lo N lf oracle m₀ ∧
      (∀ i, CStep costModel P fns oracle (run i) (run (i + 1))) ∧ (∀ i, Inv (run i)) ∧
      Q 0 = (entryLen al err k c mb P lf : Int) + Sel.pot P Ct (mainLinC al err k c mb P A symTab lo N lf oracle m₀) ∧
      m.NeverStuck ∧
      (∀ n s, m.state n = some s → (cExtPkg al err k c mb P A symTab lo N .main lf).SpOk s) ∧
      τ 0 = 0 ∧ (∀ i j, i ≤ j → τ i ≤ τ j) ∧
      (∀ i, ∃ t, MX.run oracle (m₀, 0) (τ i) = some t ∧
        ORcMain al err k c mb P A symTab lo N lf Ctx Ct oracle m₀ (run i) t (Q i)) ∧
      (∀ i, m.trace (τ i) = (run i).world.events) ∧
      (∀ n, ∃ i, m.trace n <+: (run i).world.events) ∧
      ∀ i j, i ≤ j → (m.instrs (τ j) : Int) + Q j + (run i).clock ≤ m.instrs (τ i) + Q i + (run j).clock := by
  have hsp : (cExtPkg al err k c mb P A symTab lo N .main lf).SpOk m₀ := by
    show (Sel.wa lo N - m₀.regs.gpr .rsp).toNat ≤ _
    rw [hI.sp, UInt64.sub_self]
    exact Nat.zero_le _
  exact drive (cDriveLawsMain H hC hI hc hp I)
    (Sel.M_mono (A := Millipede.X64.arch) Millipede.X64.linux Millipede.X64.laws) hI₀
    (.inr ⟨rfl, rfl, rfl⟩) hsp

end EntryC

end Millipede.Comp.X64
