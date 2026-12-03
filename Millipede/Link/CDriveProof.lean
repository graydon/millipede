module

public import Millipede.Link.CReach
public import Millipede.Target.X64.AbiAlign

@[expose] public section

/-!
# The machine's run of a program with C calls

This module proves `CDrive.Statement`: the selected code of a program with C calls on x64 Linux
follows a run of `CStep` under the C-ABI conformance `CAbi`. A program with C calls takes a step
that is a relation, because the C code answers each call, so the machine is run along a run of
that relation, chosen step by step. The relation of a Lin state to a machine state is the
backend's relation for the package `X64.pkgP` on `cPlat`, with the Lin clock free, because a C call
advances the clock by its declared cost.

## Theorem map

- `drive` runs the machine along a run of a step relation under the laws `DriveLaws` of one step:
  it chooses the run, the times grow without bound because a step that runs no instruction
  decreases a measure, and the potentials pay for the instructions.
- `cStep_clock` shifts a `CStep` to a state with another clock, and `cStep_flex` carries a `CStep`
  of a state to a state that differs from it only in dead locations.
- `cRel_match` runs the entry sequence from the start (`cPkg_entry`), so a running related state is
  matched by the package's `Match` with its potential certified.
- `cOther_step` is the driver's step at a step that is not a C call, by the backend's cases on
  `cPlat` (`cPkg_step`), and `cCall_drive` the step at a C call, by `ccallSim` from the matched
  state (`cCall_step`) carried back by `cStep_flex` and `cStep_clock`.
- `cStep_sep` keeps the blocks of the run apart, so the reached states are `CReach` states, which
  take a Lin step by `cReach_progress`.
- `cDrive` assembles the laws and proves `CDrive.Statement` by `drive`, `cRun` closes
  `CRun.Statement` with `cEnv`, and `ccallSound` closes `CCallSound.Statement`.
-/

namespace Millipede.Comp.X64

open Millipede.X64 (Regs)

/-- The x64 Linux machine with its instruction counter. -/
abbrev MX : Sem := Sel.M (A := Millipede.X64.arch) Millipede.X64.linux

/-- The laws of one step of the machine's run along the step relation `Step`, which are
proof-only evidence. `R s t q` relates Lin state `s` to machine state `t` at potential `q`, and
`Inv` is an invariant of the Lin states reached. -/
structure DriveLaws (oracle : Oracle) (Step : Lin.State → Lin.State → Prop) (Inv : Lin.State → Prop)
    (R : Lin.State → MX.State → Int → Prop) (μ : Lin.State → Nat) (SpOk : MState Regs → Prop) :
    Prop where
  /-- related states have the same events -/
  events : ∀ s t q, R s t q → t.1.world.events = s.world.events
  /-- from related states, a step of `Step` is matched by a run of the machine that the potential
  and the clock's advance pay for, that keeps `SpOk`, and that runs an instruction unless the
  measure decreases -/
  step : ∀ s t q, Inv s → R s t q → ∃ s' e t' q', Step s s' ∧ Inv s' ∧
    MX.run oracle t e = some t' ∧ R s' t' q' ∧ (t'.2 : Int) + q' + s.clock ≤ t.2 + q + s'.clock ∧
    Sel.RunAll (A := Millipede.X64.arch) Millipede.X64.linux oracle SpOk t e ∧ (e = 0 → μ s' < μ s)

namespace Drive

variable {oracle : Oracle} {Step : Lin.State → Lin.State → Prop} {Inv : Lin.State → Prop}
  {R : Lin.State → MX.State → Int → Prop} {μ : Lin.State → Nat} {SpOk : MState Regs → Prop}

/-- A configuration of the driver, which is data: the Lin state, the machine state, the potential
and the machine time. -/
structure Cfg where
  /-- the Lin state -/
  s : Lin.State
  /-- the machine state with its instruction counter -/
  t : MX.State
  /-- the potential -/
  q : Int
  /-- the machine time -/
  τ : Nat

/-- A configuration reached from the machine's start `t₀`: the invariant and the relation hold,
the machine reaches `t` at time `τ`, and every machine state up to it meets `SpOk`. -/
def Good (oracle : Oracle) (Inv : Lin.State → Prop) (R : Lin.State → MX.State → Int → Prop)
    (SpOk : MState Regs → Prop) (t₀ : MX.State) (c : Cfg) : Prop :=
  Inv c.s ∧ R c.s c.t c.q ∧ MX.run oracle t₀ c.τ = some c.t ∧
    Sel.RunAll (A := Millipede.X64.arch) Millipede.X64.linux oracle SpOk t₀ c.τ

/-- What a step of the driver gives: the next good configuration, a step of `Step`, a later time,
the potential's accounting and progress. -/
def Next (oracle : Oracle) (Step : Lin.State → Lin.State → Prop) (Inv : Lin.State → Prop)
    (R : Lin.State → MX.State → Int → Prop) (μ : Lin.State → Nat) (SpOk : MState Regs → Prop)
    (t₀ : MX.State) (c c' : Cfg) : Prop :=
  Good oracle Inv R SpOk t₀ c' ∧ Step c.s c'.s ∧ c.τ ≤ c'.τ ∧
    (c'.t.2 : Int) + c'.q + c.s.clock ≤ c.t.2 + c.q + c'.s.clock ∧ (c'.τ = c.τ → μ c'.s < μ c.s)

theorem next_ex (h : DriveLaws oracle Step Inv R μ SpOk) {t₀ : MX.State} (c : Cfg)
    (hc : Good oracle Inv R SpOk t₀ c) : ∃ c', Next oracle Step Inv R μ SpOk t₀ c c' := by
  obtain ⟨hI, hR, hrun, hall⟩ := hc
  obtain ⟨s', e, t', q', hS, hI', hr, hR', hle, hall', hμ⟩ := h.step c.s c.t c.q hI hR
  refine ⟨⟨s', t', q', c.τ + e⟩, ⟨hI', hR', by rw [Sem.run_add_of hrun]; exact hr, ?_⟩, hS,
    Nat.le_add_right _ _, hle, fun he => hμ (by simp at he; omega)⟩
  exact hall.add hrun hall'

/-- The driver's configurations, chosen step by step from a good start. -/
noncomputable def seq (h : DriveLaws oracle Step Inv R μ SpOk) (t₀ : MX.State)
    (c₀ : {c // Good oracle Inv R SpOk t₀ c}) : Nat → {c // Good oracle Inv R SpOk t₀ c}
  | 0 => c₀
  | i + 1 =>
    let c := seq h t₀ c₀ i
    ⟨Classical.choose (next_ex h c.1 c.2), (Classical.choose_spec (next_ex h c.1 c.2)).1⟩

theorem seq_next (h : DriveLaws oracle Step Inv R μ SpOk) (t₀ : MX.State)
    (c₀ : {c // Good oracle Inv R SpOk t₀ c}) (i : Nat) :
    Next oracle Step Inv R μ SpOk t₀ (seq h t₀ c₀ i).1 (seq h t₀ c₀ (i + 1)).1 :=
  Classical.choose_spec (next_ex h (seq h t₀ c₀ i).1 (seq h t₀ c₀ i).2)

theorem tau_mono (h : DriveLaws oracle Step Inv R μ SpOk) (t₀ : MX.State)
    (c₀ : {c // Good oracle Inv R SpOk t₀ c}) {i j : Nat} (hij : i ≤ j) :
    (seq h t₀ c₀ i).1.τ ≤ (seq h t₀ c₀ j).1.τ := by
  induction hij with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (seq_next h t₀ c₀ _).2.2.1

/-- The machine times grow: after any configuration a later one has a later time, because a run
of steps at one time decreases the measure each step. -/
theorem tau_grows (h : DriveLaws oracle Step Inv R μ SpOk) (t₀ : MX.State)
    (c₀ : {c // Good oracle Inv R SpOk t₀ c}) (i : Nat) :
    ∃ j, (seq h t₀ c₀ i).1.τ < (seq h t₀ c₀ j).1.τ := by
  -- if the time stayed fixed for `n` steps, the measure would have dropped by `n`
  have key : ∀ n, (∀ j, (seq h t₀ c₀ j).1.τ ≤ (seq h t₀ c₀ i).1.τ) →
      μ (seq h t₀ c₀ (i + n)).1.s + n ≤ μ (seq h t₀ c₀ i).1.s := by
    intro n hall
    induction n with
    | zero => simp
    | succ n ih =>
      have hn := seq_next h t₀ c₀ (i + n)
      have e1 := tau_mono h t₀ c₀ (Nat.le_add_right i n)
      have e2 := hall (i + n + 1)
      have e3 := hall (i + n)
      have := hn.2.2.2.2 (by have := hn.2.2.1; omega)
      rw [show i + (n + 1) = i + n + 1 by omega]
      omega
  refine Classical.byContradiction fun hne => ?_
  have hall : ∀ j, (seq h t₀ c₀ j).1.τ ≤ (seq h t₀ c₀ i).1.τ := fun j =>
    Nat.le_of_not_lt fun hlt => hne ⟨j, hlt⟩
  have := key (μ (seq h t₀ c₀ i).1.s + 1) hall
  omega

theorem tau_unbounded (h : DriveLaws oracle Step Inv R μ SpOk) (t₀ : MX.State)
    (c₀ : {c // Good oracle Inv R SpOk t₀ c}) : ∀ B, ∃ i, B ≤ (seq h t₀ c₀ i).1.τ
  | 0 => ⟨0, Nat.zero_le _⟩
  | B + 1 => by
    obtain ⟨i, hi⟩ := tau_unbounded h t₀ c₀ B
    obtain ⟨j, hj⟩ := tau_grows h t₀ c₀ i
    exact ⟨j, by omega⟩

/-- The potential's accounting from configuration `i` to a later configuration `j`. -/
theorem acct (h : DriveLaws oracle Step Inv R μ SpOk) (t₀ : MX.State)
    (c₀ : {c // Good oracle Inv R SpOk t₀ c}) {i j : Nat} (hij : i ≤ j) :
    ((seq h t₀ c₀ j).1.t.2 : Int) + (seq h t₀ c₀ j).1.q + (seq h t₀ c₀ i).1.s.clock ≤
      (seq h t₀ c₀ i).1.t.2 + (seq h t₀ c₀ i).1.q + (seq h t₀ c₀ j).1.s.clock := by
  induction hij with
  | refl => omega
  | @step j' _ ih =>
    have := (seq_next h t₀ c₀ j').2.2.2.1
    simp only [Nat.succ_eq_add_one] at *; omega

end Drive

open Drive in
/-- The machine runs along a run of `Step` from a good start. From a Lin state `s₀` and the machine
state `m₀` at time `0`, related at potential `q₀`, under laws `DriveLaws`, there are a run of
`Step` from `s₀` whose states keep `Inv`, monotone machine times `τ` from `0` and potentials `Q` such that the machine never
gets stuck, every machine state meets `SpOk`, the machine at time `τ i` is related to Lin state
`i` at potential `Q i` and its trace is that state's events, every trace of the machine is a prefix
of some Lin state's events, and the instructions from time `τ i` to `τ j` plus `Q j` are at most
`Q i` plus the Lin clock's advance. The proof chooses the configurations step by step and gets
progress from the measure. -/
theorem drive {oracle : Oracle} {Step : Lin.State → Lin.State → Prop} {Inv : Lin.State → Prop}
    {R : Lin.State → MX.State → Int → Prop} {μ : Lin.State → Nat} {SpOk : MState Regs → Prop}
    (h : DriveLaws oracle Step Inv R μ SpOk) (hmono : MX.Mono) {s₀ : Lin.State} {m₀ : MState Regs}
    {q₀ : Int} (hI : Inv s₀) (hR : R s₀ (m₀, 0) q₀) (hsp : SpOk m₀) :
    let m := Machine.run x64Linux m₀ oracle
    ∃ (run : Nat → Lin.State) (τ : Nat → Nat) (Q : Nat → Int),
      run 0 = s₀ ∧ (∀ i, Step (run i) (run (i + 1))) ∧ (∀ i, Inv (run i)) ∧ Q 0 = q₀ ∧
      m.NeverStuck ∧ (∀ n s, m.state n = some s → SpOk s) ∧
      τ 0 = 0 ∧ (∀ i j, i ≤ j → τ i ≤ τ j) ∧
      (∀ i, ∃ t, MX.run oracle (m₀, 0) (τ i) = some t ∧ R (run i) t (Q i)) ∧
      (∀ i, m.trace (τ i) = (run i).world.events) ∧
      (∀ n, ∃ i, m.trace n <+: (run i).world.events) ∧
      ∀ i j, i ≤ j → (m.instrs (τ j) : Int) + Q j + (run i).clock ≤ m.instrs (τ i) + Q i + (run j).clock := by
  intro m
  let c₀ : {c // Good oracle Inv R SpOk (m₀, 0) c} :=
    ⟨⟨s₀, (m₀, 0), q₀, 0⟩, hI, hR, rfl, Sel.RunAll.zero hsp⟩
  let c := seq h (m₀, 0) c₀
  have hrun : ∀ i, MX.run oracle (m₀, 0) (c i).1.τ = some (c i).1.t := fun i => (c i).2.2.2.1
  have htr : ∀ i, m.trace (c i).1.τ = (c i).1.s.world.events := fun i => by
    show MX.traceAt oracle (m₀, 0) _ = _
    unfold Sem.traceAt; rw [hrun i]; exact h.events _ _ _ (c i).2.2.1
  have hcl : ∀ i, m.instrs (c i).1.τ = (c i).1.t.2 := fun i => by
    show MX.clockAt oracle (m₀, 0) _ = _
    unfold Sem.clockAt; rw [hrun i]; rfl
  have hsome : ∀ n, (MX.run oracle (m₀, 0) n).isSome := fun n => by
    obtain ⟨i, hi⟩ := tau_unbounded h (m₀, 0) c₀ n
    exact Sem.run_isSome_of_le hi (by rw [hrun i]; rfl)
  refine ⟨fun i => (c i).1.s, fun i => (c i).1.τ, fun i => (c i).1.q, rfl,
    fun i => (seq_next h (m₀, 0) c₀ i).2.1, fun i => (c i).2.1, rfl, hsome, ?_, rfl,
    fun i j hij => tau_mono h (m₀, 0) c₀ hij, fun i => ⟨_, hrun i, (c i).2.2.1⟩, htr, ?_,
    fun i j hij => by rw [hcl i, hcl j]; exact acct h (m₀, 0) c₀ hij⟩
  · intro n s hs
    obtain ⟨i, hi⟩ := tau_unbounded h (m₀, 0) c₀ n
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hs
    exact (c i).2.2.2.2 n hi t ht
  · intro n
    obtain ⟨i, hi⟩ := tau_unbounded h (m₀, 0) c₀ n
    exact ⟨i, by rw [← htr i]; exact Sem.traceAt_mono hmono hi (hsome _)⟩

/-! ## Small facts -/

/-- `budgetAt` is the budget check of the certificate it computes. -/
theorem budgetAt_eq (k c : Nat) (costModel : CostModel) (P : Lin.Prog) (mb : Sel.Flags)
    (pl : Millipede.X64.Plat) :
    Millipede.X64.budgetAt (k, c) costModel P mb pl =
      Sel.budgetOk (Millipede.X64.counts k c mb (RegAlloc.Live.of P) pl) costModel P
        (Sel.potential (Millipede.X64.counts k c mb (RegAlloc.Live.of P) pl) costModel P).get := by
  have h := Millipede.X64.instrsArr_agreeP k c mb (RegAlloc.Live.of P) P pl
  simp only [Millipede.X64.budgetAt, Sel.budgetOk, Sel.potential, Millipede.X64.counts,
    RegAlloc.natAt_retLens_eq, Sel.potentialOf_congr h, Sel.funsOk_congr h]
  rfl

theorem fitOut_length : ∀ (caps : List Nat) (bss : List (List UInt8)),
    (fitOut caps bss).length = caps.length
  | [], _ => rfl
  | _ :: caps, [] => by simp [fitOut, fitOut_length caps []]
  | _ :: caps, _ :: bss => by simp [fitOut, fitOut_length caps bss]

theorem fitOut_nil : ∀ caps : List Nat, fitOut caps [] = List.replicate caps.length []
  | [] => rfl
  | _ :: caps => by simp [fitOut, fitOut_nil caps, List.replicate_succ]

/-- The declared cost of a C call depends only on its event: two calls with the same event under
some replies have the same cost. -/
theorem costAt_eq_of_event {x : CFn} {args args' : List Flat.ExtArg} {f f' : Flat.Frame}
    {h h' : Flat.Heap} {r r' : Reply}
    (he : (cCallOf x.sym args f h).event r = (cCallOf x.sym args' f' h').event r') :
    x.costAt args f h = x.costAt args' f' h' := by
  unfold CFn.costAt
  simp only [Call.event, Event.mk.injEq] at he ⊢
  obtain ⟨h1, h2, h3, -, h5⟩ := he
  have hl := congrArg List.length h5
  rw [fitOut_length, fitOut_length] at hl
  rw [h1, h2, h3, fitOut_nil, fitOut_nil, hl]

/-! ## States that differ only in dead locations -/

/-- The share of the potential, the certification and the frames of suspended activations that
the lock-step relation keeps, because it keeps their functions and positions. -/
theorem stackRel_same {P : Lin.Prog} {maps : Array (Array RegAlloc.LocMap)} {N : Sel.Cert}
    {frameModel : FrameModel} : ∀ (g : Nat) (st st' : List Lin.Act),
    RegAlloc.StackRel P maps g st st' →
      Sel.stackPot P N g st' = Sel.stackPot P N g st ∧ (Sel.StackOk P N g st ↔ Sel.StackOk P N g st') ∧
      (st'.map fun a => P.frameBytes frameModel a.fn).sum = (st.map fun a => P.frameBytes frameModel a.fn).sum
  | _, [], [], _ => by simp [Sel.stackPot, Sel.StackOk]
  | _, [], _ :: _, h => h.elim
  | _, _ :: _, [], h => h.elim
  | g, a :: st, b :: st', hs => by
    obtain ⟨hf, hp, -, h⟩ := hs
    obtain ⟨i1, i2, i3⟩ := stackRel_same a.fn st st' h
    simp only [Sel.stackPot, Sel.StackOk, List.map_cons, List.sum_cons, hf, hp]
    exact ⟨by rw [i1], ⟨fun ⟨h1, h2⟩ => ⟨h1, i2.1 h2⟩, fun ⟨h1, h2⟩ => ⟨h1, i2.2 h2⟩⟩, by rw [i3]⟩

/-- States related up to dead locations have the same clock, potential, certification and
stack depth. -/
theorem flex_same {P : Lin.Prog} {N : Sel.Cert} {frameModel : FrameModel} {a b : Lin.State}
    (h : (RegAlloc.Live.flex P).R a b) :
    b.clock = a.clock ∧ Sel.pot P N b = Sel.pot P N a ∧ (Sel.PotOk P N a ↔ Sel.PotOk P N b) ∧
      b.depth frameModel P = a.depth frameModel P := by
  change RegAlloc.Live.R P (RegAlloc.Live.of P) a b at h
  cases hl : RegAlloc.Live.of P with
  | none => rw [hl] at h; cases h; exact ⟨rfl, rfl, Iff.rfl, rfl⟩
  | some lv =>
    rw [hl] at h
    obtain ⟨i1, i2, i3⟩ := stackRel_same (N := N) (frameModel := frameModel) _ _ _ h.stack
    refine ⟨h.clock, ?_, ?_, ?_⟩
    · simp only [Sel.pot, h.fn, h.pc, i1]
    · simp only [Sel.PotOk, h.fn, h.pc, i2]
    · simp only [Lin.State.depth, h.fn, i3]

/-- Setting the same world and clock in two states related up to dead locations keeps them
related. -/
theorem flex_set {P : Lin.Prog} {a b : Lin.State} (h : (RegAlloc.Live.flex P).R a b) (w : World)
    (cl : Nat) : (RegAlloc.Live.flex P).R { a with world := w, clock := cl } { b with world := w, clock := cl } := by
  change RegAlloc.Live.R P (RegAlloc.Live.of P) a b at h
  change RegAlloc.Live.R P (RegAlloc.Live.of P) _ _
  cases hl : RegAlloc.Live.of P with
  | none => rw [hl] at h; cases h; rfl
  | some lv => rw [hl] at h; exact ⟨h.fn, h.pc, h.mem, rfl, rfl, h.frame, h.stack, h.blocks⟩

/-- Setting the same clock in two states related up to dead locations keeps them related. -/
theorem flex_clock {P : Lin.Prog} {a b : Lin.State} (h : (RegAlloc.Live.flex P).R a b) (cl : Nat) :
    (RegAlloc.Live.flex P).R { a with clock := cl } { b with clock := cl } := by
  change RegAlloc.Live.R P (RegAlloc.Live.of P) a b at h
  change RegAlloc.Live.R P (RegAlloc.Live.of P) _ _
  cases hl : RegAlloc.Live.of P with
  | none => rw [hl] at h; cases h; rfl
  | some lv => rw [hl] at h; exact ⟨h.fn, h.pc, h.mem, h.world, rfl, h.frame, h.stack, h.blocks⟩

/-! ## Moving a `CStep` -/

/-- A Lin step from a state with any other clock reaches the same successor, with the clock
shifted by the same amount. -/
theorem step_clock {costModel : CostModel} {P : Lin.Prog} {oracle : Oracle}
    {s s' : Lin.State} (cl : Nat) (h : Lin.step costModel P oracle s = some s') :
    Lin.step costModel P oracle { s with clock := cl } =
      some { s' with clock := cl + (s'.clock - s.clock) } := by
  have hsw := step_swap (oracle' := oracle) (w := s.world) (cl := cl) rfl (fun _ _ => rfl) h
  obtain ⟨⟨t, ht⟩, -⟩ := Lin.step_mono costModel P oracle s s' h
  have hw : (⟨s.world.events ++ s'.world.events.drop s.world.events.length, s'.world.halted⟩ :
      World) = s'.world := by
    rw [← ht, List.drop_left, ht]
  rw [hw] at hsw
  simpa using hsw

/-- A `CStep` does not move the clock back. -/
theorem CStep.clock_le {costModel : CostModel} {P : Lin.Prog} {fns : List CFn}
    {oracle : Oracle} {s s' : Lin.State} (h : CStep costModel P fns oracle s s') : s.clock ≤ s'.clock := by
  cases h with
  | lin _ hs => exact (Lin.step_mono _ _ _ _ _ hs).2
  | cCall _ _ _ _ _ hs => have := (Lin.step_mono _ _ _ _ _ hs).2; simp only; omega

/-- A `CStep` keeps the lent blocks. -/
theorem CStep.lent {costModel : CostModel} {P : Lin.Prog} {fns : List CFn}
    {oracle : Oracle} {s s' : Lin.State} (h : CStep costModel P fns oracle s s') :
    s'.blocks.lent = s.blocks.lent := by
  cases h with
  | lin _ hs => exact Lin.step_lent hs
  | cCall _ _ _ _ _ hs => have := Lin.step_lent hs; exact this

/-- A `CStep` from a running state to a halted one keeps the blocks. -/
theorem CStep.halt_blocks {costModel : CostModel} {P : Lin.Prog} {fns : List CFn}
    {oracle : Oracle} {s s' : Lin.State} (h : CStep costModel P fns oracle s s')
    (hh : s.world.halted = false) (hh' : s'.world.halted = true) : s'.blocks = s.blocks := by
  cases h with
  | lin _ hs => exact Lin.step_halt_blocks hs hh hh'
  | cCall _ _ _ hat _ hs =>
    obtain ⟨_, hw⟩ := step_cCall_world hat hs
    have := Lin.step_halt_blocks hs hh (by rw [hw]; exact hh'); exact this

/-- A state that a run of `CStep` reaches has separate blocks. -/
theorem CReach.sep {costModel : CostModel} {P : Lin.Prog} {fns : List CFn} {start : Millipede.Start}
    {s : Lin.State} (h : CReach costModel P fns start s) : s.blocks.Sep := by
  cases h with
  | init hs => exact hs
  | step _ _ hs => exact hs

/-- A state that a run of `CStep` reaches lends no block. -/
theorem CReach.lent {costModel : CostModel} {P : Lin.Prog} {fns : List CFn} {start : Millipede.Start}
    {s : Lin.State} (h : CReach costModel P fns start s) : s.blocks.lent = [] := by
  induction h with
  | init _ => rfl
  | step _ hst _ ih => rw [hst.lent, ih]

/-- A `CStep` from a state with any other clock reaches the same successor, with the clock
shifted by the same amount. -/
theorem cStep_clock {costModel : CostModel} {P : Lin.Prog} {fns : List CFn}
    {oracle : Oracle} {s s' : Lin.State} (cl : Nat) (h : CStep costModel P fns oracle s s') :
    CStep costModel P fns oracle { s with clock := cl } { s' with clock := cl + (s'.clock - s.clock) } := by
  cases h with
  | lin hnc hs => exact .lin hnc (step_clock cl hs)
  | cCall r es hx hat hk hs =>
    rename_i s₁ x d args n
    have hle := (Lin.step_mono _ _ _ _ _ hs).2
    have h := CStep.cCall (s := { s with clock := cl }) (oracle := oracle) r es hx hat hk (step_clock cl hs)
    have e : cl + (s₁.clock + x.costAt args s.frame s.mem - s.clock) =
        cl + (s₁.clock - s.clock) + x.costAt args s.frame s.mem := by
      omega
    simp only [e]
    exact h

/-- A `CStep` of a state `b` is matched by a `CStep` of a state `a` that differs from `b` only in
dead locations, when `a` takes a Lin step under every oracle, and the successors differ only in
dead locations. -/
theorem cStep_flex {costModel : CostModel} {P : Lin.Prog} {fns : List CFn}
    {oracle : Oracle} {a b b' : Lin.State} (hR : (RegAlloc.Live.flex P).R a b)
    (hprog : ∀ o, ∃ a₁, Lin.step costModel P o a = some a₁) (h : CStep costModel P fns oracle b b') :
    ∃ a', CStep costModel P fns oracle a a' ∧ (RegAlloc.Live.flex P).R a' b' := by
  obtain ⟨hfn, hpc, hw⟩ := (RegAlloc.Live.flex P).same hR
  cases h with
  | lin hnc hs =>
    obtain ⟨a₁, ha⟩ := hprog oracle
    obtain ⟨b₁, hb, hR₁⟩ := (RegAlloc.Live.flex P).step hR ha
    rw [hs] at hb; cases hb
    refine ⟨a₁, .lin (fun hh fn hf sym nr d args n hi => ?_) ha, hR₁⟩
    exact hnc (by rw [hw]; exact hh) fn (by rw [hfn]; exact hf) sym nr d args n (by rw [hpc]; exact hi)
  | cCall r es hx hat hk hs =>
    rename_i s₁ x d args n
    obtain ⟨a₁, ha⟩ := hprog (Oracle.const r)
    obtain ⟨b₁, hb, hR₁⟩ := (RegAlloc.Live.flex P).step hR ha
    rw [hs] at hb; cases hb
    have hatA : CCallAt P a x d args n := by
      obtain ⟨hh, fn, hf, hi⟩ := hat
      exact ⟨by rw [← hw]; exact hh, fn, by rw [← hfn]; exact hf, by rw [← hpc]; exact hi⟩
    -- the two calls have the same event, so the same declared cost
    obtain ⟨ra, hwa⟩ := step_cCall_world hatA ha
    obtain ⟨rb, hwb⟩ := step_cCall_world hat hs
    have hw₁ := ((RegAlloc.Live.flex P).same hR₁).2.2
    rw [hwa, hwb, hw] at hw₁
    have hev := (List.append_cancel_left (World.mk.inj hw₁).1)
    simp only [List.cons.injEq, and_true] at hev
    have hcost := costAt_eq_of_event hev
    have hcl := (flex_same (N := fun _ _ => none) (frameModel := Millipede.X64.frameModel) hR₁).1
    refine ⟨_, .cCall r es hx hatA hk ha, ?_⟩
    have := flex_set hR₁ ⟨a.world.events ++ es, x.noreturn⟩ (a₁.clock + x.costAt args a.frame a.mem)
    rw [hw, hcl, hcost]
    exact this

/-! ## The relation of the driver -/

/-- The x64 package of the shared simulation on the platform `cPlat`, which accepts C calls. -/
noncomputable abbrev cPkg (k c : Nat) (mb : Sel.Flags) (P : Lin.Prog) (A : Asm.Prog Millipede.X64.arch)
    (symTab : String → Option UInt64) (lo N : Nat) : Sel.SimPkg (A := Millipede.X64.arch) Millipede.X64.linux P :=
  Millipede.X64.pkgP Compile.cPlat k c mb P A symTab lo N

section Drive
variable {k c : Nat} {mb : Sel.Flags} {P : Lin.Prog} {A : Asm.Prog Millipede.X64.arch}
  {symTab : String → Option UInt64} {lo N : Nat} {Ctx : Memory → Prop} {Nc : Sel.Cert}

variable (k c mb P A symTab lo N Ctx Nc) in
/-- The driver's relation for a program with C calls under the world oracle `oracle` from the
machine start `m₀`, which is proof-only: the machine's memory is in the context `Ctx`, its stack
is within the bound `Sel.SpBound`, and the machine state is related at potential `q` by the
backend's relation `Sel.Rc` to the Lin state `s` with some clock. The clock is free because a C
call advances Lin's clock by its declared cost. -/
def CRel (oracle : Oracle) (m₀ : MState Regs) (s : Lin.State) (t : MX.State) (q : Int) : Prop :=
  Ctx t.1.mem ∧ Sel.SpBound (Millipede.X64.conv k c mb Compile.cPlat) P lo N t.1 ∧
    ∃ cl : Nat, Sel.Rc (cPkg k c mb P A symTab lo N) Nc oracle m₀ { s with clock := cl } t q

variable (k c mb P A symTab lo N Ctx Nc) in
/-- `CRel` away from the start, which is proof-only: the machine state is related by
`Sel.RcRun`, so it runs the code of `s` or has halted with it. -/
def CRun (oracle : Oracle) (m₀ : MState Regs) (s : Lin.State) (t : MX.State) (q : Int) : Prop :=
  Ctx t.1.mem ∧ Sel.SpBound (Millipede.X64.conv k c mb Compile.cPlat) P lo N t.1 ∧
    ∃ cl : Nat, Sel.RcRun (cPkg k c mb P A symTab lo N) Nc oracle m₀ { s with clock := cl } t q

/-- `CRun` is `CRel` away from the start. -/
theorem CRun.rel {oracle : Oracle} {m₀ : MState Regs} {s : Lin.State} {t : MX.State} {q : Int}
    (h : CRun k c mb P A symTab lo N Ctx Nc oracle m₀ s t q) :
    CRel k c mb P A symTab lo N Ctx Nc oracle m₀ s t q :=
  let ⟨h1, h2, cl, h3⟩ := h; ⟨h1, h2, cl, .inl h3⟩

/-- A machine state related by `CRel` has the Lin state's world. -/
theorem cRel_world {oracle : Oracle} {m₀ : MState Regs} {s : Lin.State} {t : MX.State} {q : Int}
    (h : CRel k c mb P A symTab lo N Ctx Nc oracle m₀ s t q) : t.1.world = s.world := by
  obtain ⟨-, -, cl, hRc⟩ := h
  rcases hRc with (⟨hM, -, -⟩ | ⟨-, hw, -⟩) | ⟨hinit, rfl, hI, -, -⟩
  · exact (Sel.pkg_run _ _ _ _ hM).2
  · exact hw
  · rw [hI.1.world]; exact (congrArg Lin.State.world hinit).symm

/-- The entry sequence from an `Init` state runs to a state related by the package's `Match` to
Lin's start, keeping the stack within `Sel.SpBound`. It runs no counted call, so Lin's start,
which has made no call, sits in the program's machine run. -/
theorem cPkg_entry (hsel : Millipede.X64.select k c P mb Compile.cPlat = .ok A) {m₀ : MState Regs}
    (hI : Millipede.X64.Init k c P A symTab lo N m₀) (oracle : Oracle) :
    let E := (cPkg k c mb P A symTab lo N).counts.entry P
    ∃ m₁, MX.run oracle (m₀, 0) E = some (m₁, E) ∧
      (cPkg k c mb P A symTab lo N).Match oracle m₀
        (P.init ((cPkg k c mb P A symTab lo N).start oracle m₀)) (m₁, E) ∧
      Sel.RunAll (A := Millipede.X64.arch) Millipede.X64.linux oracle
        (Sel.SpBound (Millipede.X64.conv k c mb Compile.cPlat) P lo N) (m₀, 0) E := by
  intro E
  let run := Sel.ownRun Millipede.X64.linux (Millipede.X64.conv k c mb Compile.cPlat) P A symTab oracle m₀
  obtain ⟨m₁, fn, f, a, j, L, hM⟩ := Millipede.X64.sim_entryP (oracle := oracle) (so := run.oracle) hsel
    ⟨hI, trivial, fun _ _ h => h.elim⟩ 0
  have h1 : MX.run oracle (m₀, 0) E = some (m₁, E) := by
    have := L.run; simp only [Nat.zero_add] at this; exact this
  have h0 : run.state 0 = some (m₀, 0) := rfl
  have hst := Sel.machRun_state_add h0 h1
  rw [Nat.zero_add] at hst
  refine ⟨m₁, h1, ⟨hI.distinct, _, RegAlloc.Flex.refl _ _, ⟨hst, rfl, ?_⟩, fn, f, a, j, hM⟩, ?_⟩
  · -- the entry sequence passes no counted entry, so the run's count is Lin's zero calls
    show 0 = run.entryCount E
    have := Sel.entryCount_none run (k := 0) (n := E) fun i hi => by
      obtain ⟨t, ht⟩ := Sel.M_run_mid (by rw [Nat.zero_add]; exact h1) (Nat.le_of_lt hi)
      exact (Sel.machRun_entryAt (Sel.machRun_state_add h0 ht)).trans
        (Sel.quiet_of_noCall L.quiet i hi _ ht)
    rw [Nat.zero_add] at this; rw [this]; rfl
  · exact L.all.mono fun x hx => hx.elim
      (fun h => show (Sel.wa lo N - x.regs.gpr .rsp).toNat ≤ _ by rw [h, hI.sp]; simp)
      (fun h => Sel.spBound_of_match hM (Nat.le_refl _) (Sel.matchAt_room hM).1 (h.trans hM.sp))

/-- A Lin step that is not a call of a C function, from a state related by the package's
`Match`, is matched by the backend's cases on `cPlat`, as the package's laws state for a platform
without C calls. -/
theorem cPkg_step (hk : Millipede.X64.KC k c)
    (hsel : Millipede.X64.select k c P mb Compile.cPlat = .ok A) (hwf : P.Wf)
    (hB : P.stackBytes (Millipede.X64.frameModel.words k c) ≤ 8 * N) {costModel : CostModel}
    {oracle : Oracle} {m₀ : MState Regs} {s s' : Lin.State} {m : MState Regs} {cy : Nat}
    (hM : (cPkg k c mb P A symTab lo N).Match oracle m₀ s (m, cy))
    (hs : Lin.step costModel P oracle s = some s')
    (hnc : ∀ fn, P.funs[s.fn]? = some fn → ∀ sym nr d args n,
      fn.code[s.pc]? ≠ some (.ext sym nr d args (some n))) :
    ∃ n m', MX.run oracle (m, cy) n = some (m', cy + n) ∧
      ((cPkg k c mb P A symTab lo N).Match oracle m₀ s' (m', cy + n) ∨
        (s'.world.halted = true ∧ m'.world = s'.world)) ∧
      (n = 0 → Sel.ticksAt P s' < Sel.ticksAt P s) ∧
      Sel.RunAll (A := Millipede.X64.arch) Millipede.X64.linux oracle
        (cPkg k c mb P A symTab lo N).SpOk (m, cy) n ∧
      ∀ fn ins, P.funs[s.fn]? = some fn → fn.code[s.pc]? = some ins →
        n ≤ (cPkg k c mb P A symTab lo N).counts.ins P s.fn s.pc fn ins := by
  obtain ⟨hd, u, hR, hRA, fn, f, a, j, hMa⟩ := hM
  obtain ⟨n, m', h1, h2, h3, h4, h5⟩ :=
    (Millipede.X64.casesP hk (Millipede.X64.platOk_linuxC true) (.of_select hsel) hwf
      (by first | exact hB | simpa [Millipede.X64.conv, Sel.Conv.need_main] using hB)).step
      Millipede.X64.asmLaws (Millipede.X64.select_okP hsel) hwf oracle costModel s s' m cy trivial u hR
      fn f a j hMa hRA (Sel.ownFill_ok (abi := Millipede.X64.linux) hd (Millipede.X64.select_codeSized hsel))
      hs (fun _ g _ _ _ _ => Millipede.X64.select_code hsel g) (fun _ => hnc)
  refine ⟨n, m', h1, ?_, h3, h4, h5⟩
  rcases h2 with ⟨u', hR', hRA', hM'⟩ | h
  · exact Or.inl ⟨hd, u', hR', hRA', hM'⟩
  · exact Or.inr h

/-- A running state related by `CRel` is matched, after the entry sequence when it is the start,
by a machine state related by the package's `Match` with the state's potential certified, which
with the instructions run is paid by the related potential. -/
theorem cRel_match (hsel : Millipede.X64.select k c P mb Compile.cPlat = .ok A) (hCtx : Stable Ctx)
    {oracle : Oracle} {m₀ : MState Regs} {s : Lin.State} {t : MX.State} {q : Int}
    (hR : CRel k c mb P A symTab lo N Ctx Nc oracle m₀ s t q) (hh : s.world.halted = false) :
    ∃ e m₁ cl, MX.run oracle t e = some (m₁, t.2 + e) ∧
      (cPkg k c mb P A symTab lo N).Match oracle m₀ { s with clock := cl } (m₁, t.2 + e) ∧
      Sel.PotOk P Nc { s with clock := cl } ∧ (e : Int) + Sel.pot P Nc { s with clock := cl } ≤ q ∧
      Sel.RunAll (A := Millipede.X64.arch) Millipede.X64.linux oracle
        (Sel.SpBound (Millipede.X64.conv k c mb Compile.cPlat) P lo N) t e ∧ Ctx m₁.mem := by
  obtain ⟨hc, hsp, cl, hRc⟩ := hR
  obtain ⟨m, cy⟩ := t
  rcases hRc with (⟨hM, hp, rfl⟩ | ⟨hh', -, -⟩) | ⟨hinit, ht, hI, hp, rfl⟩
  · exact ⟨0, m, cl, rfl, hM, hp, by simp, Sel.RunAll.zero hsp, hc⟩
  · exact absurd hh' (by simp [hh])
  · -- the start: the entry sequence
    cases ht
    obtain ⟨m₁, hst, hM₁, hall⟩ := cPkg_entry hsel hI.1 oracle
    rw [← hinit] at hM₁
    exact ⟨_, m₁, cl, by simpa using hst, by simpa using hM₁, hp, Int.le_refl _, hall,
      hCtx _ _ (Millipede.X64.run_frame _ _ _ hst) hc⟩
/-- At a C call the stack of the related activations and the call's declared stack fit in the
program's stack bound. -/
theorem depth_cCall_le {s : Lin.State} {m : MState Regs} {fn : Lin.Fn} {f : Asm.Fn Millipede.X64.arch}
    {a : UInt64} {j : Nat}
    (hM : Sel.MatchAt (Millipede.X64.conv k c mb Compile.cPlat) P A symTab lo N s m fn f a j)
    {sym : String} {nr : Bool} {d : Nat} {args : List Flat.ExtArg} {n : Nat}
    (hi : fn.code[s.pc]? = some (.ext sym nr d args (some n))) :
    s.depth (Millipede.X64.frameModel.words k c) P + cCallStack (some n) ≤
      P.stackBytes (Millipede.X64.frameModel.words k c) := by
  have h1 := Lin.bchain_le (Millipede.X64.frameModel.words k c) P _ s.stack s.fn hM.chain
  have h2 := Lin.needs_get (Millipede.X64.frameModel.words k c) P.funs s.fn fn hM.hfn
  have h3 := Lin.cStack_le_callMax ((Lin.needs (Millipede.X64.frameModel.words k c) P.funs).take s.fn)
    fn.code _ (List.mem_of_getElem? hi)
  have h4 : P.frameBytes (Millipede.X64.frameModel.words k c) s.fn =
      (Millipede.X64.frameModel.words k c).frame fn.frame + 8 * fn.dataW := by
    simp [Lin.Prog.frameBytes, hM.hfn]
  have h5 : (Millipede.X64.conv k c mb Compile.cPlat).root P = P.main := rfl
  have h6 : (Lin.Instr.ext sym nr d args (some n)).cStack = cCallStack (some n) := rfl
  simp only [List.getD_eq_getElem?_getD, h2, Option.getD_some, Lin.fnNeed, h5] at h1
  simp only [Lin.State.depth, h4, Lin.Prog.stackBytes, List.getD_eq_getElem?_getD]
  omega

/-- At a reactor-step boundary the potential of a state related by `CRun` is `0`: a running state
there is at the reactor loop's test `jz 1` with no activation suspended, whose certified potential
the budget check sets to `0`, and a halted state has potential `0`. -/
theorem cRun_boundary {costModel : CostModel}
    (hb : Sel.funsOk ((Millipede.X64.counts k c mb (RegAlloc.Live.of P) Compile.cPlat).ins P)
      (RegAlloc.retLen P) costModel Nc 0 P.funs = true)
    {s : Lin.State} {t : MX.State} {q : Int} {oracle : Oracle} {m₀ : MState Regs}
    (hR : CRun k c mb P A symTab lo N Ctx Nc oracle m₀ s t q)
    (hbd : AtBoundary P s) : q = 0 := by
  obtain ⟨-, -, cl, hRc⟩ := hR
  rcases hRc with ⟨hM, hp, rfl⟩ | ⟨-, -, rfl⟩
  · obtain ⟨hst, fn, l, hf, hi⟩ := hbd (Sel.pkg_run _ _ _ _ hM).1
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hp.1
    have hok := Sel.funsOk_local hb s.fn fn hf s.pc _ hi v hv
    have h1 : ((1 : UInt64) = 0) = False := by decide
    simp only [Sel.instrOk, h1, ite_false, Bool.and_eq_true, decide_eq_true_eq] at hok
    rw [Sel.pot_eq hv]
    show v + Sel.stackPot P Nc s.fn s.stack = 0
    rw [hst, hok.2]; rfl
  · rfl

variable (k c mb P A symTab lo N Ctx Nc) in
/-- The facts about a program with C calls selected on `cPlat` that each step of the driver uses,
which are proof-only evidence. -/
structure CSetup (fns : List CFn) : Prop where
  /-- the register and spill budget of x64 -/
  kc : Millipede.X64.KC k c
  /-- the program is selected on `cPlat` -/
  sel : Millipede.X64.select k c P mb Compile.cPlat = .ok A
  /-- the program is well formed -/
  wf : P.Wf
  /-- the stack region has room for the program's stack bound -/
  bound : P.stackBytes (Millipede.X64.frameModel.words k c) ≤ 8 * N
  /-- the context is kept by stores -/
  ctx : Stable Ctx
  /-- the stack region's top is a multiple of 16 -/
  top : (lo + 8 * N) % 16 = 0
  /-- the certificate `Nc` passes the budget check -/
  budget : Sel.funsOk ((Millipede.X64.counts k c mb (RegAlloc.Live.of P) Compile.cPlat).ins P)
    (RegAlloc.retLen P) Millipede.X64.costModel Nc 0 P.funs = true
  /-- the C functions' code conforms to the C ABI and lies outside the program's code -/
  abi : CAbi symTab Ctx (CodeAt A symTab) fns

/-- The driver's step at a Lin step that is not a call of a C function. From `s` related by `CRel`
to machine state `t` at potential `q`, the machine runs to a state related to the successor, the
instructions plus the new potential are paid by the old potential and the clock's advance, every
state of the run keeps the stack within the bound, and a run of no instruction decreases the ticks
ahead. A running state is matched by `cRel_match` and stepped by the backend's cases
(`cPkg_step`, `Sel.rc_match_of`) at the related state's clock; a halted machine steps in place. -/
theorem cOther_step {fns : List CFn} (H : CSetup k c mb P A symTab lo N Ctx Nc fns)
    {oracle : Oracle} {m₀ : MState Regs} {s s' : Lin.State} {t : MX.State} {q : Int}
    (hR : CRel k c mb P A symTab lo N Ctx Nc oracle m₀ s t q)
    (hnc : s.world.halted = false → ∀ fn, P.funs[s.fn]? = some fn → ∀ sym nr d args n,
      fn.code[s.pc]? ≠ some (.ext sym nr d args (some n)))
    (hs : Lin.step Millipede.X64.costModel P oracle s = some s') :
    ∃ e t' q', MX.run oracle t e = some t' ∧ CRun k c mb P A symTab lo N Ctx Nc oracle m₀ s' t' q' ∧
      (t'.2 : Int) + q' + s.clock ≤ t.2 + q + s'.clock ∧
      Sel.RunAll (A := Millipede.X64.arch) Millipede.X64.linux oracle
        (Sel.SpBound (Millipede.X64.conv k c mb Compile.cPlat) P lo N) t e ∧
      (e = 0 → Sel.ticksAt P s' < Sel.ticksAt P s) := by
  cases hh : s.world.halted
  · -- a running state: the entry sequence if at the start, then the backend's step
    obtain ⟨e, m₁, cl, hrun₀, hM, hp, hacc₀, hall₀, hc₁⟩ := cRel_match H.sel H.ctx hR hh
    have hs₀ := step_clock cl hs
    have hmono := (Lin.step_mono _ _ _ _ _ hs).2
    obtain ⟨n, t', q', hrun, hR', hle, hall, hn0⟩ := Sel.rc_match_of (S := cPkg k c mb P A symTab lo N)
      (fun o m₀ s t h => Sel.pkg_run o m₀ s t h) H.budget hM hp hs₀
      (cPkg_step H.kc H.sel H.wf H.bound hM hs₀ (hnc hh))
    have hrunT : MX.run oracle t (e + n) = some t' := by rw [Sem.run_add_of hrun₀]; exact hrun
    refine ⟨e + n, t', q', hrunT,
      ⟨H.ctx _ _ (Millipede.X64.run_frame _ _ _ hrun) hc₁, hall n (Nat.le_refl _) t' hrun, _, hR'⟩,
      ?_, hall₀.add hrun₀ hall, fun h => hn0 (by omega)⟩
    simp only at hle
    push_cast at hle ⊢
    omega
  · -- a halted state: the machine steps in place
    obtain ⟨hc, hsp, cl, hRc⟩ := hR
    obtain ⟨m, cy⟩ := t
    have hs' : s = s' := by
      rw [Lin.step_halted _ _ _ _ hh] at hs; exact Option.some.inj hs
    subst hs'
    rcases hRc with (⟨hM, -⟩ | ⟨-, hw, rfl⟩) | ⟨hinit, -⟩
    · exact absurd (Sel.pkg_run _ _ _ _ hM).1 (by simp [hh])
    · have hw' : m.world = s.world := hw
      have hm := Sel.M_step_halted (abi := Millipede.X64.linux) (oracle := oracle) (t := (m, cy))
        (by show m.world.halted = true; rw [hw']; exact hh)
      exact ⟨1, (m, cy), 0, Sem.run_one hm, ⟨hc, hsp, cl, .inr ⟨hh, hw, rfl⟩⟩, by simp,
        Sel.RunAll.one hsp hm hsp, fun h => absurd h (by omega)⟩
    · have h2 : s.world.halted = false := congrArg (fun x : Lin.State => x.world.halted) hinit
      simp [hh] at h2

/-- The machine's run along one call of a C function, from a state `u` that the machine matches.
Take a Lin state `u` at a running call of the C function `x ∈ fns`, matched by a machine state in
the program's machine run whose memory is in the context, with `u`'s potential certified, and a Lin
step from `u` under every reply. Then there is a `CStep` successor `u'` of `u` to which the machine
runs in at least one instruction, keeping its memory in the context and its stack within the
bound. Either `u'` is running, its potential is certified, the instructions plus the new potential
are paid by the old potential and the clock's advance, and `u'` with the clock of `u` is related to
the machine's state in the run; or `u'` and the machine have halted with the same world and the
instructions are paid by the potential and the clock's advance. The proof runs the call by
`ccallSim`, whose own-symbol premises come from `CAbi.outside`, turns its target into the
`CStep.cCall` state by `cStep_cAfter`, and pays by `Sel.pot_step` and the declared cost. -/
theorem cCall_step {fns : List CFn} (H : CSetup k c mb P A symTab lo N Ctx Nc fns)
    {oracle : Oracle} {m₀ : MState Regs} {u : Lin.State} {m : MState Regs} {t : Nat} {fn : Lin.Fn}
    {f : Asm.Fn Millipede.X64.arch} {a : UInt64} {j : Nat} {x : CFn} {d : Nat}
    {args : List Flat.ExtArg} (hx : x ∈ fns) (hat : CCallAt P u x d args x.stack)
    (hf : P.funs[u.fn]? = some fn) (hi : fn.code[u.pc]? = some (.ext x.sym x.noreturn d args (some x.stack)))
    (hkind : cSig args = some x.kinds) (hc : Ctx m.mem)
    (hM : Sel.MatchAt (Millipede.X64.conv k c mb Compile.cPlat) P A symTab lo N u m fn f a j)
    (hRA : Sel.RunAt Millipede.X64.linux
      (Sel.ownRun Millipede.X64.linux (Millipede.X64.conv k c mb Compile.cPlat) P A symTab oracle m₀) u (m, t))
    (hp : Sel.PotOk P Nc u)
    (hprog : ∀ r, ∃ u₁, Lin.step Millipede.X64.costModel P (Oracle.const r) u = some u₁) :
    ∃ u' n' m', CStep Millipede.X64.costModel P fns oracle u u' ∧ MX.run oracle (m, t) n' = some (m', t + n') ∧
      0 < n' ∧ Ctx m'.mem ∧
      Sel.RunAll (A := Millipede.X64.arch) Millipede.X64.linux oracle
        (Sel.SpBound (Millipede.X64.conv k c mb Compile.cPlat) P lo N) (m, t) n' ∧
      ((u'.world.halted = false ∧ Sel.PotOk P Nc u' ∧
          (n' : Int) + Sel.pot P Nc u' + u.clock ≤ Sel.pot P Nc u + u'.clock ∧
          ∃ s'', (RegAlloc.Live.flex P).R { u' with clock := u.clock } s'' ∧
            Sel.RunAt Millipede.X64.linux (Sel.ownRun Millipede.X64.linux
              (Millipede.X64.conv k c mb Compile.cPlat) P A symTab oracle m₀) s'' (m', t + n') ∧
            ∃ fn' f' a' j', Sel.MatchAt (Millipede.X64.conv k c mb Compile.cPlat) P A symTab lo N s'' m' fn' f' a' j') ∨
        (u'.world.halted = true ∧ m'.world = u'.world ∧
          (n' : Int) + u.clock ≤ Sel.pot P Nc u + u'.clock)) := by
  have hh := hat.1
  -- the C function's address, outside the program's code
  obtain ⟨ag, hag⟩ := Option.isSome_iff_exists.mp (H.abi.placed x hx)
  have hnot := H.abi.outside x hx ag hag
  -- the call's stack fits the bound, which the stack region holds
  have hdep : u.depth (Millipede.X64.conv k c mb Compile.cPlat).frameModel P + 8 * ((x.stack - 1) / 8 + 1) ≤
      (Millipede.X64.conv k c mb Compile.cPlat).need P + (Millipede.X64.conv k c mb Compile.cPlat).win := by
    have := depth_cCall_le hM hi
    rw [Sel.Conv.need_main rfl P]; exact Nat.le_trans this (Nat.le_add_right _ _)
  have hbN : (Millipede.X64.conv k c mb Compile.cPlat).need P +
      (Millipede.X64.conv k c mb Compile.cPlat).win ≤ 8 * N := by
    rw [Sel.Conv.need_main rfl P]; exact H.bound
  -- the call's buffers lie in live blocks, which Lin's step checks
  obtain ⟨u₀, hu₀⟩ := hprog ⟨0, [], 0⟩
  obtain ⟨ins, hi', hmo, -⟩ := Sel.step_fetch_inv hh hf hu₀
  rw [hi] at hi'; cases hi'
  -- the machine runs the call
  obtain ⟨r, es, n', m', hrun, hpos, hcnt, hres, hall, -⟩ :=
    ccallSim k c mb P A symTab lo N Ctx (CodeAt A symTab) .main .of _ H.kc H.ctx (.of_select H.sel) H.wf hbN
      oracle m₀ u m t fn f a j x d args x.stack ag hc hM hRA
      (Millipede.X64.abi_align_cCall H.top (.of_select H.sel) H.wf hM hi) hi hkind
      (by first | exact hmo | simpa [Lin.Instr.memOk] using hmo) hag
      (H.abi.abi x hx ag hag) (fun _ h => codeAt_of_ownSite h) hnot
      (ownSym_ne (Millipede.X64.select_code H.sel) (Millipede.X64.select_codeSized H.sel) hnot) hdep
  -- the Lin step under the reply, and its potential
  obtain ⟨u₁, hu₁⟩ := hprog r
  obtain ⟨ins, hi', -, hex⟩ := Sel.step_fetch_inv hh hf hu₁
  rw [hi] at hi'; cases hi'
  obtain ⟨hhalt, hrunning⟩ := Sel.pot_step H.budget hh hf hi hp hex
  obtain ⟨e, hw₁⟩ := step_cCall_world hat hu₁
  let cost := x.costAt args u.frame u.mem
  have heq := cStep_cAfter hat hu₁ es cost
  have hstep : CStep Millipede.X64.costModel P fns oracle u
      { u₁ with world := ⟨u.world.events ++ es, x.noreturn⟩, clock := u₁.clock + cost } :=
    .cCall r es hx hat hkind hu₁
  have hctx : Ctx m'.mem := H.ctx _ _ (Millipede.X64.run_frame _ _ _ hrun) hc
  have hn : (n' : Int) ≤ ((Millipede.X64.counts k c mb (RegAlloc.Live.of P) Compile.cPlat).ins P u.fn u.pc fn
      (.ext x.sym x.noreturn d args (some x.stack)) : Int) + cost := by exact_mod_cast hcnt
  refine ⟨_, n', m', hstep, hrun, hpos, hctx, hall, ?_⟩
  rcases hres with ⟨hnr, s'', hR, hRA', hMa⟩ | ⟨hnr, hw⟩
  · -- the call returns: the potential of the state after the call pays
    have hh₁ : u₁.world.halted = false := by rw [hw₁, hnr]
    obtain ⟨hp₁, hle⟩ := hrunning hh₁
    refine .inl ⟨by simp [hnr], hp₁, ?_, s'', ?_, hRA', hMa⟩
    · show (n' : Int) + Sel.pot P Nc u₁ + u.clock ≤ _ + (u₁.clock + cost : Nat)
      push_cast; omega
    · rw [heq]; exact hR
  · -- the call does not return: the halted machine has the successor's world
    have hh₁ : u₁.world.halted = true := by rw [hw₁, hnr]
    have hle := hhalt hh₁
    refine .inr ⟨by simp [hnr], by rw [hw]; rfl, ?_⟩
    show (n' : Int) + u.clock ≤ _ + (u₁.clock + cost : Nat)
    push_cast; omega

/-- The driver's step at a call of a C function. From a running state `s` at a call of a C
function of `fns`, related by `CRel` to machine state `t` at potential `q`, that takes a Lin step
under every oracle, the machine runs at least one instruction to a state related by `CRun` to a
`CStep` successor of `s`, paid by `q` and the clock's advance, keeping the stack within
`Sel.SpBound`. The proof matches `s` after the entry sequence (`cRel_match`), runs the call by
`cCall_step` from the matched state, and carries its `CStep` back to `s` by `cStep_flex` and
`cStep_clock`. -/
theorem cCall_drive {exts : List (String × CExt)} {fns : List CFn}
    (H : CSetup k c mb P A symTab lo N Ctx Nc fns) (hC : CFnsOf exts P fns)
    {oracle : Oracle} {m₀ : MState Regs} {s : Lin.State} {t : MX.State} {q : Int}
    (hprog : ∀ o, ∃ s₁, Lin.step Millipede.X64.costModel P o s = some s₁)
    (hR : CRel k c mb P A symTab lo N Ctx Nc oracle m₀ s t q) (hh : s.world.halted = false)
    {fn : Lin.Fn} (hf : P.funs[s.fn]? = some fn) {sym : String} {nr : Bool} {d : Nat}
    {args : List Flat.ExtArg} {n : Nat} (hi : fn.code[s.pc]? = some (.ext sym nr d args (some n))) :
    ∃ s' e t' q', CStep Millipede.X64.costModel P fns oracle s s' ∧ MX.run oracle t e = some t' ∧
      CRun k c mb P A symTab lo N Ctx Nc oracle m₀ s' t' q' ∧ (t'.2 : Int) + q' + s.clock ≤ t.2 + q + s'.clock ∧
      Sel.RunAll (A := Millipede.X64.arch) Millipede.X64.linux oracle
        (Sel.SpBound (Millipede.X64.conv k c mb Compile.cPlat) P lo N) t e ∧ 0 < e := by
  -- the C function of the call and its kinds
  have hmf := List.mem_of_getElem? hf
  have hmi := List.mem_of_getElem? hi
  obtain ⟨x, hx, hsym, hnr, hsig⟩ := hC.calls fn hmf sym nr d args n hmi
  have hstk := hC.stack fn hmf sym nr d args n hmi x hx hsym
  have hkind : cSig args = some x.kinds := hsig
  subst hsym hnr hstk
  -- the matched state after the entry sequence
  obtain ⟨e₀, m₁, cl, hrun₀, ⟨hd, u, hRu, hRA, fnu, f, a, j, hMu⟩, hp, hacc₀, hall₀, hc₁⟩ :=
    cRel_match H.sel H.ctx hR hh
  obtain ⟨hfnu, hpcu, hwu⟩ := (RegAlloc.Live.flex P).same hRu
  obtain ⟨hclu, hpotu, hpoku, -⟩ :=
    flex_same (N := Nc) (frameModel := Millipede.X64.frameModel.words k c) hRu
  have hfu : P.funs[u.fn]? = some fn := by rw [hfnu]; exact hf
  have hiu : fn.code[u.pc]? = some (.ext x.sym x.noreturn d args (some x.stack)) := by rw [hpcu]; exact hi
  obtain rfl : fnu = fn := by have h := hMu.hfn; rw [hfu] at h; exact (Option.some.inj h).symm
  have hat : CCallAt P u x d args x.stack := ⟨by rw [hwu]; exact hh, fnu, hfu, hiu⟩
  -- Lin steps from the matched state under every oracle
  have hprogu : ∀ o, ∃ u₁, Lin.step Millipede.X64.costModel P o u = some u₁ := fun o => by
    obtain ⟨s₁, h₁⟩ := hprog o
    obtain ⟨u₁, hu₁, -⟩ := (RegAlloc.Live.flex P).step hRu (step_clock cl h₁)
    exact ⟨u₁, hu₁⟩
  -- the call
  obtain ⟨s', n', m', hst, hrun, hpos, hctx', hall, hres⟩ :=
    cCall_step H hx hat hfu hiu hkind hc₁ hMu hRA (hpoku.1 hp) (fun r => hprogu (Oracle.const r))
  -- the step carried back to the run's state
  obtain ⟨a', hstA, hRA'⟩ := cStep_flex hRu (fun o => let ⟨_, h₁⟩ := hprog o; ⟨_, step_clock cl h₁⟩) hst
  have hstS := cStep_clock s.clock hstA
  have hle := hstA.clock_le
  obtain ⟨hcla, hpota, hpoka, -⟩ :=
    flex_same (N := Nc) (frameModel := Millipede.X64.frameModel.words k c) hRA'
  obtain ⟨-, -, hwa⟩ := (RegAlloc.Live.flex P).same hRA'
  obtain ⟨m, τ⟩ := t
  have hrunT : MX.run oracle (m, τ) (e₀ + n') = some (m', τ + e₀ + n') := by
    rw [Sem.run_add_of hrun₀]; exact hrun
  have hallT := hall₀.add hrun₀ hall
  have hsp' := hall n' (Nat.le_refl _) _ hrun
  have hclu' : u.clock = cl := hclu
  have hle' : cl ≤ a'.clock := hle
  have hpotu' : Sel.pot P Nc u = Sel.pot P Nc { s with clock := cl } := hpotu
  have hs : { { s with clock := cl } with clock := s.clock } = s := rfl
  rw [hs] at hstS
  rcases hres with ⟨hnr, hpok', hacc, s'', hRs'', hRA'', fn', f', a'', j', hM'⟩ | ⟨hnr, hw', hacc⟩
  · -- the call returns: the successor is matched up to dead locations
    refine ⟨_, e₀ + n', (m', τ + e₀ + n'), Sel.pot P Nc s', hstS, hrunT,
      ⟨hctx', hsp', cl, .inl ⟨⟨hd, s'', ?_, hRA'', fn', f', a'', j', hM'⟩, ?_, ?_⟩⟩, ?_, hallT, by omega⟩
    · rw [hclu'] at hRs''
      exact (RegAlloc.Live.flex P).trans (flex_clock hRA' cl) hRs''
    · exact hpoka.2 hpok'
    · exact hpota
    · have := hcla; push_cast; omega
  · -- the call does not return: both have halted with the same world
    refine ⟨_, e₀ + n', (m', τ + e₀ + n'), 0, hstS, hrunT,
      ⟨hctx', hsp', cl, .inr ⟨?_, ?_, rfl⟩⟩, ?_, hallT, by omega⟩
    · show a'.world.halted = true; rw [← hwa]; exact hnr
    · show m'.world = a'.world; rw [← hwa]; exact hw'
    · have := hcla; push_cast; omega

variable (k c mb P A symTab lo N Ctx Nc) in
/-- The driver's relation for a program with C calls, which is proof-only: `CRun`, or at the start
`CRel` at a potential of at most `0` with the potential taken as `0`, which the budget check
allows. -/
def CDrv (oracle : Oracle) (m₀ : MState Regs) (s : Lin.State) (t : MX.State) (q : Int) : Prop :=
  CRun k c mb P A symTab lo N Ctx Nc oracle m₀ s t q ∨
    (q = 0 ∧ ∃ q₁ ≤ 0, CRel k c mb P A symTab lo N Ctx Nc oracle m₀ s t q₁)

/-- The successor of a `CStep` from a state with separate blocks that lends none, related by
`CRun`, has separate blocks: a running successor's blocks are nested in the stack region, as the
machine state that matches it shows, and a halted one has its predecessor's blocks. -/
theorem cStep_sep {fns : List CFn} {costModel : CostModel} {oracle : Oracle} {m₀ : MState Regs}
    {s s' : Lin.State} {t' : MX.State} {q' : Int} (hst : CStep costModel P fns oracle s s')
    (hsep : s.blocks.Sep) (hlent : s.blocks.lent = [])
    (hR : CRun k c mb P A symTab lo N Ctx Nc oracle m₀ s' t' q') : s'.blocks.Sep := by
  obtain ⟨-, -, cl, hRc⟩ := hR
  rcases hRc with ⟨⟨-, u, hRu, -, _, _, _, _, hM⟩, -, -⟩ | ⟨hh', -, -⟩
  · have hb : u.blocks = s'.blocks := by have := (RegAlloc.Live.flex P).blocks hRu; exact this
    rw [← hb]
    exact NestedList.sep hM.nested.2 (by have := hM.nested.1; omega) (by rw [hb, hst.lent, hlent])
  · have hh' : s'.world.halted = true := hh'
    cases hh : s.world.halted
    · rw [hst.halt_blocks hh hh']; exact hsep
    · cases hst with
      | lin _ hs =>
        rw [Lin.step_halted _ _ _ _ hh] at hs; cases hs; exact hsep
      | cCall _ _ _ hat _ _ => exact absurd hat.1 (by simp [hh])

end Drive

/-- The selected code of a program with C calls follows a run of `CStep` from an `Init` state, as
`CDrive.Statement` states. The driver's relation is `CDrv` and the invariant `CReach`; a step at a
C call is `cCall_drive` and every other step `cOther_step`, a reached state takes a Lin step by
`cReach_progress`, and `cStep_sep` keeps the blocks apart. `drive` chooses the run, and the
potentials, at most `0` at the start and `0` at each boundary (`cRun_boundary`), turn its
accounting into the bound of the instructions by the clock's advance. -/
theorem cDrive : CDrive.Statement := by
  intro p fp k c P' mb A fns exts hm hl hs hk L hsel hb hC symTab Ctx lo N m₀ hstab hld habi hc
    hI htop oracle
  have hwf : P'.Wf := L.wf (Lin.lower_linearize_wf hl p.mainData)
  let start := (cPkg k c mb P' A symTab lo N).start oracle m₀
  have hroot : start.root.size = p.mainData :=
    (Sel.calleeFn_main_data P').trans (L.mainData.trans (Sel.linearize_mainData fp p.mainData))
  -- the budget's certificate
  rw [budgetAt_eq] at hb
  obtain ⟨⟨v, hv, hev⟩, -⟩ := Sel.budgetOk_spec hb
  have hfuns := hb
  simp only [Sel.budgetOk, Bool.and_eq_true] at hfuns
  replace hfuns := hfuns.2
  generalize (Sel.potential (Millipede.X64.counts k c mb (RegAlloc.Live.of P') Compile.cPlat)
    Millipede.X64.costModel P').get = Nc at hv hfuns
  have H : CSetup k c mb P' A symTab lo N Ctx Nc fns :=
    ⟨hk, hsel, hwf, hI.bound, hstab, htop, hfuns, habi⟩
  have hsp₀ : Sel.SpBound (Millipede.X64.conv k c mb Compile.cPlat) P' lo N m₀ := by
    show (Sel.wa lo N - m₀.regs.gpr .rsp).toNat ≤ _; rw [hI.sp]; simp
  -- the start keeps its blocks apart, as the machine state after the entry sequence shows
  have hI₀ : CReach x64Linux.costModel P' fns start (P'.init start) := by
    refine .init ?_
    obtain ⟨m₁, -, ⟨-, u, hRu, -, _, _, _, _, hM⟩, -⟩ := cPkg_entry hsel hI oracle
    have hb : u.blocks = (P'.init start).blocks := by have := (RegAlloc.Live.flex P').blocks hRu; exact this
    rw [← hb]
    exact NestedList.sep hM.nested.2 (by have := hM.nested.1; omega) (by rw [hb]; rfl)
  -- the driver's laws
  have hlaws : DriveLaws oracle (CStep x64Linux.costModel P' fns oracle)
      (CReach x64Linux.costModel P' fns start) (CDrv k c mb P' A symTab lo N Ctx Nc oracle m₀)
      (fun s => Sel.ticksAt P' s) (Sel.SpBound (Millipede.X64.conv k c mb Compile.cPlat) P' lo N) := by
    refine ⟨fun s t q hR => ?_, fun s t q hinv hR => ?_⟩
    · -- related states have the same events
      rcases hR with h | ⟨-, _, -, h⟩
      · rw [cRel_world h.rel]
      · rw [cRel_world h]
    · -- one step
      obtain ⟨q₁, hq₁, hR₁⟩ : ∃ q₁ ≤ q, CRel k c mb P' A symTab lo N Ctx Nc oracle m₀ s t q₁ := by
        rcases hR with h | ⟨rfl, q₁, h1, h2⟩
        · exact ⟨q, Int.le_refl _, h.rel⟩
        · exact ⟨q₁, h1, h2⟩
      have hprog := fun o => cReach_progress hm hl hs L hroot hinv o
      suffices h : ∃ s' e t' q', CStep x64Linux.costModel P' fns oracle s s' ∧ MX.run oracle t e = some t' ∧
          CRun k c mb P' A symTab lo N Ctx Nc oracle m₀ s' t' q' ∧ (t'.2 : Int) + q' + s.clock ≤ t.2 + q₁ + s'.clock ∧
          Sel.RunAll (A := Millipede.X64.arch) Millipede.X64.linux oracle
            (Sel.SpBound (Millipede.X64.conv k c mb Compile.cPlat) P' lo N) t e ∧
          (e = 0 → Sel.ticksAt P' s' < Sel.ticksAt P' s) by
        obtain ⟨s', e, t', q', hst, hrun, hR', hacc, hall, hμ⟩ := h
        exact ⟨s', e, t', q', hst, .step hinv hst (cStep_sep hst hinv.sep hinv.lent hR'), hrun, .inl hR',
          by omega, hall, hμ⟩
      by_cases hcc : s.world.halted = false ∧ ∃ fn sym nr d args n, P'.funs[s.fn]? = some fn ∧
          fn.code[s.pc]? = some (.ext sym nr d args (some n))
      · obtain ⟨hh, fn, sym, nr, d, args, n, hf, hi⟩ := hcc
        obtain ⟨s', e, t', q', hst', hrun, hR', hacc, hall, hpos⟩ := cCall_drive H hC hprog hR₁ hh hf hi
        exact ⟨s', e, t', q', hst', hrun, hR', hacc, hall, fun h => absurd h (by omega)⟩
      · have hnc : s.world.halted = false → ∀ fn, P'.funs[s.fn]? = some fn → ∀ sym nr d args n,
            fn.code[s.pc]? ≠ some (.ext sym nr d args (some n)) :=
          fun hh fn hf sym nr d args n hi => hcc ⟨hh, fn, sym, nr, d, args, n, hf, hi⟩
        obtain ⟨s', hs'⟩ := hprog oracle
        obtain ⟨e, t', q', hrun, hR', hacc, hall, hμ⟩ := cOther_step H hR₁ hnc hs'
        exact ⟨s', e, t', q', .lin (fun hh fn hf sym nr d args n hi => absurd hi (hnc hh fn hf sym nr d args n)) hs',
          hrun, hR', hacc, hall, hμ⟩
  -- the start, at a potential the budget check bounds by `0`
  have hR₀ : CDrv k c mb P' A symTab lo N Ctx Nc oracle m₀ (P'.init start) (m₀, 0) 0 := by
    refine .inr ⟨rfl, _, ?_, hc, hsp₀, 0, .inr ⟨rfl, rfl, ⟨hI, trivial, fun _ _ h => h.elim⟩,
      ⟨by simp [Lin.Prog.init, hv], trivial⟩, rfl⟩⟩
    have hpot : Sel.pot P' Nc { P'.init start with clock := 0 } = v := by
      simp [Sel.pot, Lin.Prog.init, hv, Sel.stackPot]
    rw [hpot]; exact hev
  obtain ⟨run, τ, Q, h0, hstep, hinvs, hQ0, hns, hsp', hτ0, hτm, hrel, htr, hpre, hacct⟩ :=
    drive hlaws (Sel.M_mono (A := Millipede.X64.arch) Millipede.X64.linux Millipede.X64.laws) hI₀ hR₀ hsp₀
  refine ⟨start, run, τ, hroot, ⟨h0, hstep⟩, fun i => (hinvs i).sep, hns, fun n s hn => ?_, hτ0, hτm,
    htr, hpre, fun i j hij hi hj => ?_⟩
  · -- the stack condition bounds the stack by the program's bound
    have h := hsp' n s hn
    unfold Sel.SpBound at h
    rw [Sel.Conv.need_main rfl P'] at h
    show (m₀.regs.gpr .rsp - s.regs.gpr .rsp).toNat ≤ _
    rw [hI.sp]
    exact h
  · -- the potential is at most `0` at `i` and `0` at `j`
    have hbd : ∀ s t q, CDrv k c mb P' A symTab lo N Ctx Nc oracle m₀ s t q → AtBoundary P' s → q = 0 :=
      fun s t q hR hbd => by
        rcases hR with h | ⟨rfl, -⟩
        · exact cRun_boundary hfuns h hbd
        · rfl
    have hQi : Q i ≤ 0 := by
      rcases hi with rfl | hi
      · rw [hQ0]; exact Int.le_refl _
      · obtain ⟨t, -, ht⟩ := hrel i; exact Int.le_of_eq (hbd _ _ _ ht hi)
    have hQj : Q j = 0 := by obtain ⟨t, -, ht⟩ := hrel j; exact hbd _ _ _ ht hj
    have := hacct i j hij
    omega

/-- The selected code of a program with C calls runs as its source does under some source
environment, as `CRun.Statement` states: the machine follows a run of `CStep` (`cDrive`) and every
such run collapses onto the source run (`cEnv`). -/
theorem cRun : CRun.Statement := cRun_of cDrive cEnv

/-- A program compiled with C calls runs as its source under the C-ABI conformance `CAbi`, as
`CCallSound.Statement` states: the backend's run (`cRun`) and the stack bound of the source give
it through `ccallSound_of`. -/
theorem ccallSound : CCallSound.Statement := ccallSound_of cRun

end Millipede.Comp.X64
