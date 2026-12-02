module

public import Millipede.Link.CReach

@[expose] public section

/-!
# The machine's run along a run of a step relation

The backend's driver relates the machine to Lin's deterministic step. A program with C calls takes
a step that is a relation, `CStep`, because a C call is answered by the C code. This module runs
the machine along such a relation in general. `DriveLaws` says what the backend proves of one step:
from a Lin state and a machine state related at potential `q`, some next Lin state is related to a
later machine state, the instructions run plus the new potential are paid by the old potential and
the advance of the Lin clock, every machine state on the way meets a stack condition, and a step
that runs no instruction decreases a measure.

## Theorem map

- `drive` builds, by choice at each step, a run of the relation and monotone machine times at
  which the machine is related to it. The machine never gets stuck, because the times grow without
  bound (`Drive.tau_unbounded`, from the measure), its traces are the Lin states' events, and the
  instructions between two times are bounded by the clock's advance and the potentials.
- `cDrive_of` derives `CDrive.Statement` from `CDriveLaws.Statement`, the laws for the selected
  code of a program with C calls with the reached states `CReach` as the invariant, which
  `cDriveLaws` proves, and `ccallSound_of_laws` derives
  `CCallSound.Statement` from it through `cRun_of`, `cEnv` and `ccallSound_of`.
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
`Step` from `s₀`, monotone machine times `τ` from `0` and potentials `Q` such that the machine never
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
      run 0 = s₀ ∧ (∀ i, Step (run i) (run (i + 1))) ∧ Q 0 = q₀ ∧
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
    fun i => (seq_next h (m₀, 0) c₀ i).2.1, rfl, hsome, ?_, rfl,
    fun i j hij => tau_mono h (m₀, 0) c₀ hij, fun i => ⟨_, hrun i, (c i).2.2.1⟩, htr, ?_,
    fun i j hij => by rw [hcl i, hcl j]; exact acct h (m₀, 0) c₀ hij⟩
  · intro n s hs
    obtain ⟨i, hi⟩ := tau_unbounded h (m₀, 0) c₀ n
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hs
    exact (c i).2.2.2.2 n hi t ht
  · intro n
    obtain ⟨i, hi⟩ := tau_unbounded h (m₀, 0) c₀ n
    exact ⟨i, by rw [← htr i]; exact Sem.traceAt_mono hmono hi (hsome _)⟩

/-! ## The buffers of a reachable C call -/

/-- The output buffer that an extern call's arguments name lies in the data region when the call's
buffers do. -/
theorem extOutArg_inData {D : UInt64} {M : Nat} {f : Flat.Frame} :
    ∀ {args : List Flat.ExtArg} {a l : Flat.Operand}, Lin.extMemOk D M f args = true →
    Flat.extOutArg args = some (a, l) → Lin.inDataN D M (a.eval f) (l.eval f).toNat = true
  | [], _, _, _, h => by cases h
  | .outMem _ _ :: _, _, _, hm, h => by
    simp only [Flat.extOutArg, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [Lin.extMemOk, Bool.and_eq_true] at hm
    exact hm.1
  | .word _ :: as, _, _, hm, h | .bytes _ :: as, _, _, hm, h | .out _ :: as, _, _, hm, h => by
    simp only [Lin.extMemOk] at hm
    exact extOutArg_inData hm h
  | .mem _ _ :: as, _, _, hm, h | .wordOut _ :: as, _, _, hm, h => by
    simp only [Lin.extMemOk, Bool.and_eq_true] at hm
    exact extOutArg_inData hm.2 h

/-- Every byte of the output buffer of a C call whose buffers lie in the data region lies in the
data region, which is the form `ccallSim` asks for, when the region does not wrap. -/
theorem cOut_inData {D : UInt64} {M : Nat} {f : Flat.Frame} {args : List Flat.ExtArg}
    (hDM : D.toNat + M ≤ 2 ^ 64) (hm : Lin.extMemOk D M f args = true) :
    ∀ r ∈ ((Flat.extOutArg args).map fun p => (p.1.eval f, (p.2.eval f).toNat)).toList, ∀ y,
      Memory.InRange r.1 r.2 y → Lin.inDataN D M y 1 = true := by
  intro r hr y hy
  cases ho : Flat.extOutArg args with
  | none => simp [ho] at hr
  | some p =>
    obtain ⟨a, l⟩ := p
    simp only [ho, Option.map_some, Option.toList_some, List.mem_singleton] at hr
    subst hr
    have hin := extOutArg_inData hm ho
    simp only [Lin.inDataN, decide_eq_true_eq] at hin ⊢
    simp only at hy
    have := toNat_inRange (by omega) hy
    unfold Memory.InRange at hy
    omega

/-- A Lin step from a running state at an extern call checks the call's buffers, so a C call that
Lin can take has its output buffer in the data region, when the region does not wrap. -/
theorem cOut_inData_of_step {costModel : CostModel} {D : UInt64} {P : Lin.Prog} {oracle : Oracle}
    {s s₁ : Lin.State} {fn : Lin.Fn} {sym : String} {nr : Bool} {d : Nat} {args : List Flat.ExtArg}
    {n : Nat} (hDM : D.toNat + P.mem ≤ 2 ^ 64) (hh : s.world.halted = false) (hf : P.funs[s.fn]? = some fn)
    (hi : fn.code[s.pc]? = some (.ext sym nr d args (some n)))
    (hs : Lin.step costModel D P oracle s = some s₁) :
    ∀ r ∈ ((Flat.extOutArg args).map fun p => (p.1.eval s.frame, (p.2.eval s.frame).toNat)).toList, ∀ y,
      Memory.InRange r.1 r.2 y → Lin.inDataN D P.mem y 1 = true := by
  obtain ⟨ins, hi', hm, -⟩ := Sel.step_fetch_inv hh hf hs
  rw [hi] at hi'; cases hi'
  exact cOut_inData hDM hm

/-- The memory check of an extern call puts the 8 bytes of its second-word destination in the
data region. -/
theorem extHiArg_inData {D : UInt64} {M : Nat} {f : Flat.Frame} :
    ∀ {args : List Flat.ExtArg}, Lin.extMemOk D M f args = true →
      ∀ o, Flat.extHiArg args = some o → Lin.inDataN D M (o.eval f) 8 = true
  | [], _, _, h => by simp [Flat.extHiArg] at h
  | .wordOut a :: as, hm, o, h => by
    simp only [Flat.extHiArg, Option.some.injEq] at h
    subst h
    simp only [Lin.extMemOk, Bool.and_eq_true] at hm
    exact hm.1
  | .word _ :: as, hm, o, h | .bytes _ :: as, hm, o, h | .out _ :: as, hm, o, h => by
    simp only [Flat.extHiArg] at h
    exact extHiArg_inData (by simpa [Lin.extMemOk] using hm) o h
  | .mem _ _ :: as, hm, o, h | .outMem _ _ :: as, hm, o, h => by
    simp only [Flat.extHiArg] at h
    simp only [Lin.extMemOk, Bool.and_eq_true] at hm
    exact extHiArg_inData hm.2 o h

/-- A Lin step from a running state at an extern call checks the call's buffers, so a C call that
Lin can take has its second-word destination in the data region. -/
theorem cHi_inData_of_step {costModel : CostModel} {D : UInt64} {P : Lin.Prog} {oracle : Oracle}
    {s s₁ : Lin.State} {fn : Lin.Fn} {sym : String} {nr : Bool} {d : Nat} {args : List Flat.ExtArg}
    {n : Nat} (hh : s.world.halted = false) (hf : P.funs[s.fn]? = some fn)
    (hi : fn.code[s.pc]? = some (.ext sym nr d args (some n)))
    (hs : Lin.step costModel D P oracle s = some s₁) :
    ∀ o, Flat.extHiArg args = some o → Lin.inDataN D P.mem (o.eval s.frame) 8 = true := by
  obtain ⟨ins, hi', hm, -⟩ := Sel.step_fetch_inv hh hf hs
  rw [hi] at hi'; cases hi'
  exact extHiArg_inData hm

/-- The laws of the driver for the selected code of a program with C calls. Under the hypotheses
of `CDrive.Statement`, the data region at `D` lies inside the address space, and there are a
relation with potentials, a measure and a stack condition such that the machine's steps along
`CStep` meet `DriveLaws` with the states that runs of `CStep` reach, `CReach`, as the invariant,
the start is related at a potential of at most `0`, the potential is `0` at every reactor-step
boundary, and the stack condition bounds the stack by the selected program's bound. The selected
program's data region has the source's size, and the stack region's top is a multiple of 16, as
Linux starts `rsp`. `cDriveLaws` (Millipede/Link/CDriveProof.lean) proves it. -/
def CDriveLaws.Statement : Prop :=
  ∀ (p : Program) (fp : Flat.Prog) (k c : Nat) (P' : Lin.Prog) (mb : Sel.Flags)
    (A : Asm.Prog Millipede.X64.arch) (fns : List CFn) (exts : List (String × CExt)),
    Compile.checks p = true → Flat.lower p = .ok fp → p.Safe → Millipede.X64.KC k c →
    RegAlloc.Lock (Lin.linearize fp p.memBytes) P' k c →
    Millipede.X64.select k c P' mb Compile.cPlat = .ok A →
    Millipede.X64.budgetAt (k, c) Millipede.X64.costModel P' mb Compile.cPlat = true →
    CFnsOf exts P' fns →
    ∀ (symTab : String → Option UInt64) (Ctx : Memory → Prop) (D : UInt64) (lo N : Nat)
      (m₀ : MState Regs), (∀ a, symTab Sel.memSym = some a → a = D) → Stable Ctx →
      (∀ m, Ctx m → A.Loaded symTab m ∧ m.WxorX) → CAbi symTab Ctx D p.memBytes fns →
      Ctx m₀.mem → Millipede.X64.Init k c P' A symTab lo N m₀ → (lo + 8 * N) % 16 = 0 →
      ∀ oracle : Oracle,
        ∃ (R : Lin.State → MX.State → Int → Prop)
          (μ : Lin.State → Nat) (SpOk : MState Regs → Prop) (q₀ : Int),
          D.toNat + p.memBytes < UInt64.size ∧
          DriveLaws oracle (CStep x64Linux.costModel D P' fns oracle)
            (CReach x64Linux.costModel D P' fns) R μ SpOk ∧
          R P'.init (m₀, 0) q₀ ∧ q₀ ≤ 0 ∧ SpOk m₀ ∧
          (∀ s t q, R s t q → AtBoundary P' s → q = 0) ∧
          ∀ m, SpOk m → (m₀.regs.gpr .rsp - m.regs.gpr .rsp).toNat ≤
            P'.stackBytes (Millipede.X64.frameModel.words k c)

/-- `CDrive.Statement` follows from the driver's laws for the selected code: `drive` runs the
machine along `CStep`, and the potentials, at most `0` at the start and `0` at each boundary, turn
its accounting into the bound of the instructions by the clock's advance. -/
theorem cDrive_of (hL : CDriveLaws.Statement) : CDrive.Statement := by
  intro p fp k c P' mb A fns exts hm hl hs hk L hsel hb hC symTab Ctx D lo N m₀ hDs hst hld habi hc hI htop oracle
  obtain ⟨R, μ, SpOk, q₀, hD, hlaws, hR, hq₀, hsp, hbd, hstk⟩ :=
    hL p fp k c P' mb A fns exts hm hl hs hk L hsel hb hC symTab Ctx D lo N m₀ hDs hst hld habi hc hI htop oracle
  obtain ⟨run, τ, Q, h0, hstep, hQ0, hns, hsp', hτ0, hτm, hrel, htr, hpre, hacct⟩ :=
    drive hlaws (Sel.M_mono (A := Millipede.X64.arch) Millipede.X64.linux Millipede.X64.laws) .init hR hsp
  refine ⟨run, τ, hD, ⟨h0, hstep⟩, hns, fun n s hn => hstk s (hsp' n s hn), hτ0, hτm, htr,
    hpre, fun i j hij hi hj => ?_⟩
  -- the potential is at most `0` at `i` and `0` at `j`
  have hQi : Q i ≤ 0 := by
    rcases hi with rfl | hi
    · rw [hQ0]; exact hq₀
    · obtain ⟨t, -, ht⟩ := hrel i; exact Int.le_of_eq (hbd _ _ _ ht hi)
  have hQj : Q j = 0 := by obtain ⟨t, -, ht⟩ := hrel j; exact hbd _ _ _ ht hj
  have := hacct i j hij
  omega

/-- A program compiled with C calls runs as its source under `CAbi`, as `CCallSound.Statement`
says, once the driver's laws for its selected code hold: the machine follows a run of `CStep`
(`cDrive_of`), every such run collapses onto the source run (`cEnv`), and the two give the
statement (`cRun_of`, `ccallSound_of`). -/
theorem ccallSound_of_laws (hL : CDriveLaws.Statement) : CCallSound.Statement :=
  ccallSound_of (cRun_of (cDrive_of hL) cEnv)

end Millipede.Comp.X64
