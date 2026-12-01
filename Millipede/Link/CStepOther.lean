module

public import Millipede.Link.CCallStep

@[expose] public section

/-!
# One step of the driver at a step that is not a call of a C function

The driver of a program with C calls relates a Lin state to a machine state up to the Lin state's
clock, because a C call advances the clock by its declared cost, which the machine's simulation of
the call does not see. This module defines that relation, `CRel`, and proves the driver's step at
every Lin step but a C call: the machine runs the backend's code for the instruction to a state
related to the successor, paid by the potential and the clock's advance, and its memory stays in
the context `Ctx`.

## Theorem map

- `step_clock` shifts a Lin step to a state with another clock, from `step_swap`.
- `cOther_step` is the step. It runs the instruction by the backend's cases on `cPlat` (`casesP`,
  `Sel.Cases.step`), accounts for it by `Sel.rc_match_of`, runs the entry sequence first from the
  start (`sim_entryP`), steps a halted machine in place, and keeps the context by
  `Millipede.X64.run_frame`.
-/

namespace Millipede.Comp.X64

open Millipede.X64 (Regs)

/-- A Lin step from a state with any other clock reaches the same successor, with the clock
shifted by the same amount. -/
theorem step_clock {costModel : CostModel} {D : UInt64} {P : Lin.Prog} {oracle : Oracle}
    {s s' : Lin.State} (cl : Nat) (h : Lin.step costModel D P oracle s = some s') :
    Lin.step costModel D P oracle { s with clock := cl } =
      some { s' with clock := cl + (s'.clock - s.clock) } := by
  have hsw := step_swap (oracle' := oracle) (w := s.world) (cl := cl) rfl (fun _ _ => rfl) h
  obtain ⟨⟨t, ht⟩, -⟩ := Lin.step_mono costModel D P oracle s s' h
  have hw : (⟨s.world.events ++ s'.world.events.drop s.world.events.length, s'.world.halted⟩ :
      World) = s'.world := by
    rw [← ht, List.drop_left, ht]
  rw [hw] at hsw
  simpa using hsw

/-- The x64 package of the shared simulation on the platform `cPlat`, which accepts C calls. -/
abbrev cPkg (k c : Nat) (mb : Sel.Flags) (P : Lin.Prog) (A : Asm.Prog Millipede.X64.arch)
    (symTab : String → Option UInt64) (lo N : Nat) : Sel.SimPkg (A := Millipede.X64.arch) Millipede.X64.linux P :=
  Millipede.X64.pkgP Compile.cPlat k c mb P A symTab lo N

/-- The driver's relation for a program with C calls, which is proof-only: the machine's memory is
in the context `Ctx`, its stack is within the bound `Sel.SpBound`, and the machine state is related at potential `q` by the backend's relation
`Sel.Rc` to the Lin state `s` with some clock. The clock is free because a C call advances Lin's
clock by its declared cost. -/
def CRel (k c : Nat) (mb : Sel.Flags) (P : Lin.Prog) (A : Asm.Prog Millipede.X64.arch)
    (symTab : String → Option UInt64) (lo N : Nat) (Ctx : Memory → Prop) (Nc : Sel.Cert)
    (s : Lin.State) (t : MX.State) (q : Int) : Prop :=
  Ctx t.1.mem ∧ Sel.SpBound (Millipede.X64.conv k c mb Compile.cPlat) P lo N t.1 ∧ ∃ cl : Nat, Sel.Rc (cPkg k c mb P A symTab lo N) Nc { s with clock := cl } t q

/-- `CRel` away from the start, which is proof-only: the machine's memory is in `Ctx`, its stack is
within `Sel.SpBound`, and the machine state is related by `Sel.RcRun` to the Lin state `s` with
some clock, so it runs the code of `s` or has halted with it. -/
def CRun (k c : Nat) (mb : Sel.Flags) (P : Lin.Prog) (A : Asm.Prog Millipede.X64.arch)
    (symTab : String → Option UInt64) (lo N : Nat) (Ctx : Memory → Prop) (Nc : Sel.Cert)
    (s : Lin.State) (t : MX.State) (q : Int) : Prop :=
  Ctx t.1.mem ∧ Sel.SpBound (Millipede.X64.conv k c mb Compile.cPlat) P lo N t.1 ∧
    ∃ cl : Nat, Sel.RcRun (cPkg k c mb P A symTab lo N) Nc { s with clock := cl } t q

/-- `CRun` is `CRel` away from the start. -/
theorem CRun.rel {k c : Nat} {mb : Sel.Flags} {P : Lin.Prog} {A : Asm.Prog Millipede.X64.arch}
    {symTab : String → Option UInt64} {lo N : Nat} {Ctx : Memory → Prop} {Nc : Sel.Cert}
    {s : Lin.State} {t : MX.State} {q : Int} (h : CRun k c mb P A symTab lo N Ctx Nc s t q) :
    CRel k c mb P A symTab lo N Ctx Nc s t q :=
  let ⟨h1, h2, cl, h3⟩ := h; ⟨h1, h2, cl, .inl h3⟩

/-- The driver's step at a Lin step that is not a call of a C function. Take a program selected on
`cPlat` within a stack region of `N` words, whose potentials are certified by `Nc`, and a Lin step
from `s` related by `CRel` to machine state `t` at potential `q`, where `s`, when running, is not at
a C call. Then the machine runs to a state related to the successor, the instructions plus the new
potential are paid by the old potential and the clock's advance, every state of the run keeps the
stack within the bound, and a run of no instruction decreases the ticks ahead. The proof shifts
the step to the related state's clock (`step_clock`), runs it by the backend's cases on `cPlat`
and accounts for it by `Sel.rc_match_of`; from the start it runs the entry sequence first. -/
theorem cOther_step {k c : Nat} {mb : Sel.Flags} {P : Lin.Prog} {A : Asm.Prog Millipede.X64.arch}
    {symTab : String → Option UInt64} {lo N : Nat} {Ctx : Memory → Prop} {Nc : Sel.Cert}
    {costModel : CostModel} (hk : Millipede.X64.KC k c)
    (hsel : Millipede.X64.select k c P mb Compile.cPlat = .ok A) (hwf : P.Wf)
    (hB : P.stackBytes (Millipede.X64.frameModel.words k c) ≤ 8 * N) (hCtx : Stable Ctx)
    (hb : Sel.funsOk ((Millipede.X64.counts k c mb (RegAlloc.Live.of P) Compile.cPlat).ins P)
      (RegAlloc.retLen P) costModel Nc 0 P.funs = true)
    {oracle : Oracle} {s s' : Lin.State} {t : MX.State} {q : Int}
    (hR : CRel k c mb P A symTab lo N Ctx Nc s t q)
    (hnc : s.world.halted = false → ∀ fn, P.funs[s.fn]? = some fn → ∀ sym nr d args n,
      fn.code[s.pc]? ≠ some (.ext sym nr d args (some n)))
    (hs : Lin.step costModel ((Millipede.X64.conv k c mb Compile.cPlat).base symTab) P oracle s = some s') :
    ∃ e t' q', MX.run oracle t e = some t' ∧ CRun k c mb P A symTab lo N Ctx Nc s' t' q' ∧
      (t'.2 : Int) + q' + s.clock ≤ t.2 + q + s'.clock ∧
      Sel.RunAll (A := Millipede.X64.arch) Millipede.X64.linux oracle
        (Sel.SpBound (Millipede.X64.conv k c mb Compile.cPlat) P lo N) t e ∧
      (e = 0 → Sel.ticksAt P s' < Sel.ticksAt P s) := by
  obtain ⟨hc, hsp, cl, hRc⟩ := hR
  obtain ⟨-, hmono⟩ := Lin.step_mono _ _ _ _ _ _ hs
  have hs₀ := step_clock cl hs
  -- the backend's step from a state related by `Match`
  have key : ∀ (m : MState Regs) (cy : Nat), (cPkg k c mb P A symTab lo N).Match
      { s with clock := cl } m → Sel.PotOk P Nc { s with clock := cl } →
      ∃ n t' q', MX.run oracle (m, cy) n = some t' ∧
        Sel.RcRun (cPkg k c mb P A symTab lo N) Nc { s' with clock := cl + (s'.clock - s.clock) } t' q' ∧
        (t'.2 : Int) + q' + (cl : Nat) ≤ cy + Sel.pot P Nc { s with clock := cl } +
          ((cl + (s'.clock - s.clock) : Nat) : Int) ∧
        Sel.RunAll (A := Millipede.X64.arch) Millipede.X64.linux oracle
          (Sel.SpBound (Millipede.X64.conv k c mb Compile.cPlat) P lo N) (m, cy) n ∧
        (n = 0 → Sel.ticksAt P s' < Sel.ticksAt P s) := by
    intro m cy hM hp
    have hh := (Sel.pkg_run _ _ hM).1
    obtain ⟨n, t', q', h1, h2, h3, h4, h5⟩ := Sel.rc_match_of Sel.pkg_run hb hM hp hs₀ cy
      ((Millipede.X64.casesP hk (Millipede.X64.platOk_linuxC true) (.of_select hsel) hwf
        (by first | exact hB | exact Nat.le_trans (Nat.le_of_eq rfl) hB | simpa [Millipede.X64.conv] using hB)).step Millipede.X64.asmLaws (Millipede.X64.select_okP hsel) hwf oracle
        costModel _ _ m cy trivial hM hs₀ (fun _ g _ _ _ _ => Millipede.X64.select_code hsel g)
        (fun _ => hnc hh))
    exact ⟨n, t', q', h1, h2, h3, h4, h5⟩
  -- the context is kept along every run
  have hctx : ∀ e t', MX.run oracle t e = some t' → Ctx t'.1.mem :=
    fun e t' h => hCtx _ _ (Millipede.X64.run_frame _ _ _ h) hc
  obtain ⟨m, cy⟩ := t
  rcases hRc with (⟨hM, hp, rfl⟩ | ⟨hh, hw, rfl⟩) | ⟨hinit, hI, hp, rfl⟩
  · -- a running related state: the backend's step
    obtain ⟨n, t', q', hrun, hR', hle, hall, hn0⟩ := key m cy hM hp
    exact ⟨n, t', q', hrun, ⟨hctx _ _ hrun, hall n (Nat.le_refl _) t' hrun, _, hR'⟩,
      by omega, hall, hn0⟩
  · -- a halted state: the machine steps in place
    have hh' : s.world.halted = true := hh
    have hs' : s' = s := by
      rw [Lin.step_halted _ _ _ _ _ hh'] at hs; exact (Option.some.inj hs).symm
    subst hs'
    have hm := Sel.M_step_halted (abi := Millipede.X64.linux) (oracle := oracle) (t := (m, cy))
      (by show m.world.halted = true; rw [hw]; exact hh)
    refine ⟨1, (m, cy), 0, Sem.run_one hm, ⟨hc, hsp, cl, .inr ⟨hh, hw, rfl⟩⟩, by simp,
      Sel.RunAll.one hsp hm hsp, fun h => absurd h (by omega)⟩
  · -- the start: the entry sequence, then the backend's step
    obtain ⟨m₁, fn, f, a, j, hst, hM₁, hall₁⟩ := Millipede.X64.sim_entryP (oracle := oracle) hsel hI cy
    have hsp₁ : Sel.SpBound (Millipede.X64.conv k c mb Compile.cPlat) P lo N m₁ :=
      Sel.spBound_of_match hM₁ (Nat.le_refl _) (Sel.matchAt_room hM₁).1 hM₁.sp
    have hallE : Sel.RunAll (A := Millipede.X64.arch) Millipede.X64.linux oracle
        (Sel.SpBound (Millipede.X64.conv k c mb Compile.cPlat) P lo N) (m, cy)
        ((Millipede.X64.counts k c mb (RegAlloc.Live.of P) Compile.cPlat).entry P) :=
      hall₁.mono fun x hx => hx.elim (fun h => by
          show (Sel.wa lo N - x.regs.gpr .rsp).toNat ≤ _; rw [h, hI.1.sp]; simp)
        (fun h => Sel.spBound_of_match hM₁ (Nat.le_refl _) (Sel.matchAt_room hM₁).1 (h.trans hM₁.sp))
    rw [← hinit] at hM₁
    obtain ⟨n, t', q', hrun, hR', hle, hall, hn0⟩ :=
      key m₁ _ ⟨_, RegAlloc.Flex.refl _ _, fn, f, a, j, hM₁⟩ hp
    refine ⟨_ + n, t', q', by rw [Sem.run_add_of hst]; exact hrun, ⟨hctx _ _ (by rw [Sem.run_add_of hst]; exact hrun),
      hall n (Nat.le_refl _) t' hrun, _, hR'⟩, ?_, hallE.add hst hall, fun h => hn0 (by omega)⟩
    have he : (cPkg k c mb P A symTab lo N).counts.entry P =
        (Millipede.X64.counts k c mb (RegAlloc.Live.of P) Compile.cPlat).entry P := rfl
    dsimp only; rw [he]; omega

end Millipede.Comp.X64
