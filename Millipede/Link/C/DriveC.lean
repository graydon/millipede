module

public import Millipede.Link.C.OpenRunC

@[expose] public section

/-!
# The run of a module that calls C functions

A module selected on a platform `Compile.cPlatOf al err` runs, from any machine state related to a Lin
state, as a run of `CStep`, in which the C code answers each call of a C function. This is the
module's counterpart of the whole-program driver `cDrive`: it takes the module's facts `CArm` and
the laws `CReachLaws` of the Lin states the run reaches, which say that every `CStep` keeps them
and that Lin steps from each of them under every oracle, and leaves the start of the run, the entry
sequence or an outside caller's call, to the caller.

Theorem map. `cDriveLaws` gives the driver's laws `DriveLaws` from `orcC_step`, with the relation
`ORcC` and the stack bound, and `cDriveC` runs the generic driver `drive` on them.
-/

namespace Millipede.Comp.X64

open Millipede.X64 (Regs)

section DriveC
variable {al : Lin.Prog → Bool} {err : String} {k c : Nat} {mb : Sel.Flags} {P : Lin.Prog} {A : Asm.Prog Millipede.X64.arch}
  {symTab : String → Option UInt64} {lo N : Nat} {lf : RegAlloc.LiveFn} {Ctx : Memory → Prop}
  {costModel : CostModel} {Ct : Sel.Cert} {bt : Sel.Bottom} {fns : List CFn}

/-- The laws of the Lin states that a module's run reaches under the oracle `oracle`
(proof-only evidence): every `CStep` keeps the invariant `Inv`, and from each state of `Inv` Lin
takes a step under every oracle, as a safe source program gives. -/
structure CReachLaws (costModel : CostModel) (P : Lin.Prog) (fns : List CFn) (oracle : Oracle)
    (Inv : Lin.State → Prop) : Prop where
  /-- a step that the C code answers keeps the invariant -/
  keep : ∀ s s', Inv s → CStep costModel P fns oracle s s' → Inv s'
  /-- Lin steps from every state of the invariant, whatever the oracle -/
  progress : ∀ s, Inv s → ∀ o, ∃ s₁, Lin.step costModel P o s = some s₁

variable (al err k c mb P A symTab lo N lf Ctx Ct bt) in
/-- `ORcC` with the machine's stack within the bound (proof-only). -/
def ORcSp (oracle : Oracle) (m₀ : MState Regs) (s : Lin.State) (t : MX.State) (q : Int) : Prop :=
  ORcC al err k c mb P A symTab lo N lf Ctx Ct bt oracle m₀ s t q ∧
    (cExtPkg al err k c mb P A symTab lo N bt lf).SpOk t.1

/-- The driver's laws for a module that calls C functions: related states have one trace, and from
a related state of the invariant the machine runs along a `CStep` (`orcC_step`), paid by the
potential and the clock's advance, keeping the stack within the bound and making progress in the
ticks ahead. -/
theorem cDriveLaws {exts : List (String × CExt)} (H : CArm al err k c mb P A symTab lo N lf Ctx costModel Ct bt fns)
    (hC : CFnsOf exts P fns) {oracle : Oracle} {m₀ : MState Regs} {Inv : Lin.State → Prop}
    (I : CReachLaws costModel P fns oracle Inv) :
    DriveLaws oracle (CStep costModel P fns oracle) Inv
      (ORcSp al err k c mb P A symTab lo N lf Ctx Ct bt oracle m₀) (Sel.ticksAt P)
      (cExtPkg al err k c mb P A symTab lo N bt lf).SpOk where
  events s t q h := by
    rcases h.1 with ⟨cl, hM, -⟩ | ⟨-, hw, -⟩
    · exact congrArg World.events (Sel.pkg_run _ _ _ _ hM.1).2
    · exact congrArg World.events hw
  step s t q hI h := by
    obtain ⟨s', e, t', q', hst, hrun, hR', hle, hall, hμ⟩ :=
      orcC_step H hC h.1 h.2 (I.progress s hI)
    exact ⟨s', e, t', q', hst, I.keep s s' hI hst, hrun, ⟨hR', hall e (Nat.le_refl _) _ hrun⟩, hle,
      hall, hμ⟩

/-- A module that calls C functions, started from a machine state `m₀` related by `ORcC` to a Lin
state `s₀` of the invariant, with the stack within the bound, runs as a run of `CStep`. There are
Lin states `run i`, each a `CStep` after the one before, machine times `τ i` and potentials `Q i`
such that the machine never gets stuck and keeps its stack within the bound, the machine at time
`τ i` is related to `run i` and has its events, every trace of the machine is a prefix of the events
of some `run i`, and the instructions between two times plus the potentials are paid by the Lin
clock's advance. -/
theorem cDriveC {exts : List (String × CExt)} (H : CArm al err k c mb P A symTab lo N lf Ctx costModel Ct bt fns)
    (hC : CFnsOf exts P fns) {oracle : Oracle} {Inv : Lin.State → Prop}
    (I : CReachLaws costModel P fns oracle Inv) {s₀ : Lin.State} {m₀ : MState Regs} {q₀ : Int}
    (hI : Inv s₀) (hR : ORcC al err k c mb P A symTab lo N lf Ctx Ct bt oracle m₀ s₀ (m₀, 0) q₀)
    (hsp : (cExtPkg al err k c mb P A symTab lo N bt lf).SpOk m₀) :
    let m := Machine.run x64Linux m₀ oracle
    ∃ (run : Nat → Lin.State) (τ : Nat → Nat) (Q : Nat → Int),
      run 0 = s₀ ∧ (∀ i, CStep costModel P fns oracle (run i) (run (i + 1))) ∧ (∀ i, Inv (run i)) ∧
      Q 0 = q₀ ∧ m.NeverStuck ∧
      (∀ n s, m.state n = some s → (cExtPkg al err k c mb P A symTab lo N bt lf).SpOk s) ∧
      τ 0 = 0 ∧ (∀ i j, i ≤ j → τ i ≤ τ j) ∧
      (∀ i, ∃ t, MX.run oracle (m₀, 0) (τ i) = some t ∧
        ORcC al err k c mb P A symTab lo N lf Ctx Ct bt oracle m₀ (run i) t (Q i)) ∧
      (∀ i, m.trace (τ i) = (run i).world.events) ∧
      (∀ n, ∃ i, m.trace n <+: (run i).world.events) ∧
      ∀ i j, i ≤ j → (m.instrs (τ j) : Int) + Q j + (run i).clock ≤ m.instrs (τ i) + Q i + (run j).clock := by
  intro m
  obtain ⟨run, τ, Q, h0, hst, hI', hQ, hns, hsp', hτ, hmono, hrel, htr, hpre, hacc⟩ :=
    drive (cDriveLaws (m₀ := m₀) H hC I)
      (Sel.M_mono (A := Millipede.X64.arch) Millipede.X64.linux Millipede.X64.laws) hI ⟨hR, hsp⟩ hsp
  exact ⟨run, τ, Q, h0, hst, hI', hQ, hns, hsp', hτ, hmono,
    fun i => let ⟨t, ht, hR'⟩ := hrel i; ⟨t, ht, hR'.1⟩, htr, hpre, hacc⟩

end DriveC

end Millipede.Comp.X64
