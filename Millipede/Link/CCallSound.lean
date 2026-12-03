module

public import Millipede.Link.CCall
public import Millipede.Link.OpenLin
public import Millipede.Compile.LowerStack

@[expose] public section

/-!
# The soundness of a program with C calls, from the backend's run

A program compiled with C calls on x64 Linux is loaded as one module, whose code calls the C
functions by their symbols. `CRun.Statement` is the backend's run of such a program from an `Init`
state, the state in which the backend's simulation starts: under `CAbi`, for every oracle of the
machine there is a source environment under which the machine never gets stuck, its traces
collapse onto the source's, its stack stays within the selected program's bound and each reactor
step runs within the source's bound with each C call charged its declared cost.

`cRun_of` derives it from two halves. `CStep` is Lin's step with each call of a C function answered
by the C code, which returns some reply and adds the events of its own system calls.
`CDrive.Statement` says that the machine follows a run of `CStep`, and `CEnv.Statement` that every
run of `CStep` collapses onto the source run under an environment chosen along it. `cDrive`
(Millipede/Link/CDriveProof.lean) proves `CDrive`, and `cEnv` (Millipede/Link/CEnv.lean) proves
`CEnv`.

`ccallSound_of` derives `CCallSound.Statement` from it, because the selected program's stack bound
is at most the source's: the register allocator and linearization keep it (`RegAlloc.Lock.stackBytes`,
`Lin.lower_linearize_stackOwn`).
-/

namespace Millipede.Comp.X64

open Millipede.X64 (Regs)

/-- The run of the selected code of a program with C calls on x64 Linux, from an `Init` state,
under the C-ABI conformance `CAbi` of its C functions. For every oracle of the machine there is a
source environment `oracle'` such that the machine never gets stuck, its traces collapse onto the
source's traces under `oracle'`, it keeps its stack within the selected program's bound, and at
the end of each reactor step its trace collapses onto the source's trace exactly, with the
instructions of the step at most the step's static cost plus the declared cost, under
`SysCost.withC exts`, of the events the step adds. The hypotheses are those of `CCallSound.Statement`. `cRun_of` derives it
from `CDrive.Statement` and `CEnv.Statement`. -/
def CRun.Statement : Prop :=
  ∀ (p : Program) (fp : Flat.Prog) (k c : Nat) (P' : Lin.Prog) (mb : Sel.Flags)
    (A : Asm.Prog Millipede.X64.arch) (fns : List CFn) (exts : List (String × CExt)),
    Compile.checks p = true → Flat.lower p = .ok fp → p.Safe → Millipede.X64.KC k c →
    RegAlloc.Lock (Lin.linearize fp p.mainData) P' k c →
    Millipede.X64.select k c P' mb Compile.cPlat = .ok A →
    Millipede.X64.budgetAt (k, c) Millipede.X64.costModel P' mb Compile.cPlat = true →
    CFnsOf exts P' fns →
    ∀ (symTab : String → Option UInt64) (Ctx : Memory → Prop) (lo N : Nat)
      (m₀ : MState Regs), Stable Ctx →
      (∀ m, Ctx m → A.Loaded symTab m ∧ m.WxorX) → CAbi symTab Ctx (CodeAt A symTab) fns →
      Ctx m₀.mem → Millipede.X64.Init k c P' A symTab lo N m₀ → (lo + 8 * N) % 16 = 0 →
      ∀ oracle : Oracle,
        let m := Machine.run x64Linux m₀ oracle
        let cSyms := fns.map CFn.sym
        let costModel := { x64Linux.costModel with sys := x64Linux.costModel.sys.withC exts }
        ∃ oracle' : Oracle,
          m.NeverStuck ∧ CTraceEq cSyms m.trace (p.events oracle') ∧
          m.StackWithin (P'.stackBytes (Millipede.X64.frameModel.words k c)) ∧
          ∃ marks : Nat → Nat, marks 0 = 0 ∧ ∀ k, marks k ≤ marks (k + 1) ∧
            CCollapse cSyms (m.trace (marks (k + 1))) (p.events oracle' k) ∧
            m.instrs (marks (k + 1)) - m.instrs (marks k) ≤ p.stepCost k oracle' x64Linux.costModel +
              (costModel.sys.trace (p.events oracle' k) -
                costModel.sys.trace (eventsBefore p oracle' k))

/-! ## The run in two halves -/

/-- Lin state `s` of program `P` is about to call the C function `x` from a running world, with
the result going to `d`. -/
def CCallAt (P : Lin.Prog) (s : Lin.State) (x : CFn) (d : Nat) (args : List Flat.ExtArg) (n : Nat) :
    Prop :=
  s.world.halted = false ∧ ∃ fn, P.funs[s.fn]? = some fn ∧
    fn.code[s.pc]? = some (.ext x.sym x.noreturn d args (some n))

/-- One step of program `P` in which each call of a C function of `fns` is answered by the C code.
A step that is not a running call of a C symbol is Lin's step under the machine's oracle. A call of
a C function is Lin's `ext` step answered by some reply `r`, which gives the result word and the
bytes of the first output buffer, after which the world holds the entry events followed by the
events `es` of the C code's own system calls and has halted exactly when the function does not
return, and the clock is advanced by the function's declared cost. These are the outcomes that
`CAbi` allows the C code, so the step is a relation, not a function. -/
inductive CStep (costModel : CostModel) (P : Lin.Prog) (fns : List CFn) (oracle : Oracle) :
    Lin.State → Lin.State → Prop where
  | lin {s s' : Lin.State} :
      (s.world.halted = false → ∀ fn, P.funs[s.fn]? = some fn → ∀ sym nr d args n,
        fn.code[s.pc]? = some (.ext sym nr d args (some n)) → sym ∉ fns.map CFn.sym) →
      Lin.step costModel P oracle s = some s' → CStep costModel P fns oracle s s'
  | cCall {s s₁ : Lin.State} {x : CFn} {d : Nat} {args : List Flat.ExtArg} {n : Nat} (r : Reply)
      (es : List Event) : x ∈ fns → CCallAt P s x d args n → cSig args = some x.kinds →
      Lin.step costModel P (Oracle.const r) s = some s₁ →
      CStep costModel P fns oracle s
        { s₁ with world := ⟨s.world.events ++ es, x.noreturn⟩,
                  clock := s₁.clock + x.costAt args s.frame s.mem }

/-- The Lin state after a C call at `s` with destination `d` and outcome `o`: the result word in
location `d`, the memory and the world of the outcome, at the next position. -/
def cAfter (s : Lin.State) (d : Nat) (o : Outcome) : Lin.State :=
  { s with pc := s.pc + 1, frame := s.frame.set d (o.rets.headD 0), mem := o.bytes, world := o.world }

/-- The state that a call of a C function reaches in `CStep`, under the reply `r` and the C code's
events `es`, is `cAfter` of the call's outcome `cOutcome`, with the clock advanced by the declared
cost: `ccallSim` relates the machine to that state. -/
theorem cStep_cAfter {costModel : CostModel} {P : Lin.Prog} {s s₁ : Lin.State} {x : CFn}
    {d : Nat} {args : List Flat.ExtArg} {n : Nat} {r : Reply} (hat : CCallAt P s x d args n)
    (h : Lin.step costModel P (Oracle.const r) s = some s₁) (es : List Event) (cost : Nat) :
    { s₁ with world := ⟨s.world.events ++ es, x.noreturn⟩, clock := s₁.clock + cost } =
      { cAfter s d (cOutcome x s args r es) with clock := s.clock + cost } := by
  obtain ⟨hw, fn, hfn, hi⟩ := hat
  simp only [Lin.step, hw, hfn, hi, Bool.false_eq_true, ite_false] at h
  split at h
  · simp only [Lin.exec, Option.some.injEq] at h
    subst h
    rfl
  · cases h

/-- `run` is a run of `CStep` from the start `start` of `P`. -/
def CRunOf (costModel : CostModel) (P : Lin.Prog) (fns : List CFn) (oracle : Oracle) (start : Start)
    (run : Nat → Lin.State) : Prop :=
  run 0 = P.init start ∧ ∀ i, CStep costModel P fns oracle (run i) (run (i + 1))

/-- The machine half of `CRun.Statement`: the selected code of a program with C calls, from an
`Init` state and under `CAbi`, follows a run of `CStep` from a start whose root block has the size of
`main`'s data, along which the live blocks stay apart. The machine never gets stuck and keeps its stack within the
selected program's bound. There are monotone machine times `τ i`, with `τ 0 = 0`, at which the
machine's trace is the events of Lin state `i`; every machine trace is a prefix of the events of
some Lin state; and from the start or a Lin state at a reactor-step boundary to a later state at a
boundary the machine runs at most the
instructions by which the Lin clock advances. `cDrive` in Millipede/Link/CDriveProof.lean proves
it. -/
def CDrive.Statement : Prop :=
  ∀ (p : Program) (fp : Flat.Prog) (k c : Nat) (P' : Lin.Prog) (mb : Sel.Flags)
    (A : Asm.Prog Millipede.X64.arch) (fns : List CFn) (exts : List (String × CExt)),
    Compile.checks p = true → Flat.lower p = .ok fp → p.Safe → Millipede.X64.KC k c →
    RegAlloc.Lock (Lin.linearize fp p.mainData) P' k c →
    Millipede.X64.select k c P' mb Compile.cPlat = .ok A →
    Millipede.X64.budgetAt (k, c) Millipede.X64.costModel P' mb Compile.cPlat = true →
    CFnsOf exts P' fns →
    ∀ (symTab : String → Option UInt64) (Ctx : Memory → Prop) (lo N : Nat)
      (m₀ : MState Regs), Stable Ctx →
      (∀ m, Ctx m → A.Loaded symTab m ∧ m.WxorX) → CAbi symTab Ctx (CodeAt A symTab) fns →
      Ctx m₀.mem → Millipede.X64.Init k c P' A symTab lo N m₀ → (lo + 8 * N) % 16 = 0 →
      ∀ oracle : Oracle,
        let m := Machine.run x64Linux m₀ oracle
        ∃ (start : Start) (run : Nat → Lin.State) (τ : Nat → Nat),
          start.root.size = p.mainData ∧ CRunOf x64Linux.costModel P' fns oracle start run ∧
          (∀ i, (run i).blocks.Sep) ∧
          m.NeverStuck ∧ m.StackWithin (P'.stackBytes (Millipede.X64.frameModel.words k c)) ∧
          τ 0 = 0 ∧ (∀ i j, i ≤ j → τ i ≤ τ j) ∧ (∀ i, m.trace (τ i) = (run i).world.events) ∧
          (∀ n, ∃ i, m.trace n <+: (run i).world.events) ∧
          ∀ i j, i ≤ j → (i = 0 ∨ AtBoundary P' (run i)) → AtBoundary P' (run j) →
            m.instrs (τ j) - m.instrs (τ i) ≤ (run j).clock - (run i).clock

/-- The Lin half of `CRun.Statement`: every run of `CStep` of a compiled program with C calls, from
a start whose root block has the size of `main`'s data and along which the live blocks stay apart,
collapses onto the source run under an environment `oracle'` chosen along it, which answers each
C call with the reply the run used and each system call with the reply the run recorded. Each
state's events collapse onto a prefix of a source trace and each source trace is a prefix of what
a state's events collapse onto. There are monotone Lin positions `β k` at reactor-step boundaries,
with `β 0 = 0`, at which the events collapse onto the source trace after reactor step `k`, and the
clock advances between them by at most the step's static cost plus the declared cost, under
`SysCost.withC exts`, of the events the step adds. -/
def CEnv.Statement : Prop :=
  ∀ (p : Program) (fp : Flat.Prog) (k c : Nat) (P' : Lin.Prog) (fns : List CFn)
    (exts : List (String × CExt)),
    Compile.checks p = true → Flat.lower p = .ok fp → p.Safe →
    RegAlloc.Lock (Lin.linearize fp p.mainData) P' k c → CFnsOf exts P' fns →
    ∀ (costModel : CostModel) (oracle : Oracle) (start : Start) (run : Nat → Lin.State),
      start.root.size = p.mainData → CRunOf costModel P' fns oracle start run →
      (∀ i, (run i).blocks.Sep) →
      let cSyms := fns.map CFn.sym
      let costModel' := { costModel with sys := costModel.sys.withC exts }
      ∃ oracle' : Oracle,
        (∀ i, ∃ k ss, CCollapse cSyms (run i).world.events ss ∧ ss <+: p.events oracle' k) ∧
        (∀ k, ∃ i ss, p.events oracle' k <+: ss ∧ CCollapse cSyms (run i).world.events ss) ∧
        ∃ β : Nat → Nat, β 0 = 0 ∧ ∀ k, β k ≤ β (k + 1) ∧ AtBoundary P' (run (β (k + 1))) ∧
          CCollapse cSyms (run (β (k + 1))).world.events (p.events oracle' k) ∧
          (run (β (k + 1))).clock - (run (β k)).clock ≤ p.stepCost k oracle' costModel +
            (costModel'.sys.trace (p.events oracle' k) - costModel'.sys.trace (eventsBefore p oracle' k))

/-- The backend's run of a program with C calls follows from its two halves: the machine follows a
run of `CStep` (`CDrive.Statement`), and that run collapses onto the source run
(`CEnv.Statement`). The marks of a reactor step are the machine times of the Lin positions at its
boundaries. -/
theorem cRun_of (hD : CDrive.Statement) (hE : CEnv.Statement) : CRun.Statement := by
  intro p fp k c P' mb A fns exts hm hl hs hk L hA hb hC symTab Ctx lo N m₀ hst hld habi hc hI htop oracle
  obtain ⟨start, run, τ, hroot, hrun, hsep, h1, h2, h0, hmono, htr, hpre, hins⟩ :=
    hD p fp k c P' mb A fns exts hm hl hs hk L hA hb hC symTab Ctx lo N m₀ hst hld habi hc hI htop oracle
  obtain ⟨oracle', e1, e2, β, hβ0, hβ⟩ := hE p fp k c P' fns exts hm hl hs L hC _ oracle start run hroot hrun hsep
  refine ⟨oracle', h1, ⟨fun n => ?_, fun j => ?_⟩, h2, fun j => τ (β j), by simp [hβ0, h0], fun j => ?_⟩
  · obtain ⟨i, hi⟩ := hpre n
    obtain ⟨j, ss, hc, hp⟩ := e1 i
    exact ⟨j, _, ss, hi, hc, hp⟩
  · obtain ⟨i, ss, hp, hc⟩ := e2 j
    exact ⟨τ i, ss, hp, by rw [htr]; exact hc⟩
  · obtain ⟨hle, hb1, hcol, hclk⟩ := hβ j
    have hb0 : β j = 0 ∨ AtBoundary P' (run (β j)) := by
      cases j with
      | zero => exact .inl hβ0
      | succ j => exact .inr (hβ j).2.1
    refine ⟨hmono _ _ hle, by rw [htr]; exact hcol, ?_⟩
    exact Nat.le_trans (hins _ _ hle hb0 hb1) hclk

/-- The soundness of a program compiled with C calls follows from the backend's run of it, because
the stack bound of the selected program is at most the source's: the register allocator and
linearization keep it. -/
theorem ccallSound_of (h : CRun.Statement) : CCallSound.Statement := by
  intro p fp k c P' mb A fns exts hm hl hs hk L hA hb hC symTab Ctx lo N hCtx hld habi s₀ hc hI htop oracle
  have hst := Lin.lower_linearize_stackOwn x64Linux.frameModel hl
  obtain ⟨oracle', h1, h2, h3, h4⟩ :=
    h p fp k c P' mb A fns exts hm hl hs hk L hA hb hC symTab Ctx lo N s₀ hCtx hld habi hc hI htop oracle
  exact ⟨oracle', h1, h2, fun n s hn => Nat.le_trans (h3 n s hn) (Nat.le_trans (L.stackBytes _) hst), h4⟩

end Millipede.Comp.X64
