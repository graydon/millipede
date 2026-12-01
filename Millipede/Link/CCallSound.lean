module

public import Millipede.Link.CCallSim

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
run of `CStep` collapses onto the source run under an environment chosen along it. `cDrive_of`
and `cDriveLaws` prove `CDrive`, and `cEnv` (Millipede/Link/CEnv.lean) proves `CEnv`.

`ccallSound_of` derives `CCallSound.Statement` from it. The loader's start is an `Init` state
(`init_of_start`), and the selected program's stack bound is at most the source's, because the
register allocator and linearization keep it (`RegAlloc.Lock.stackBytes`,
`Lin.lower_linearize_stackBytes_le`).
-/

namespace Millipede.Comp.X64

open Millipede.X64 (Regs)

/-- The run of the selected code of a program with C calls on x64 Linux, from an `Init` state,
under the C-ABI conformance `CAbi` of its C functions. For every oracle of the machine there is a
source environment `oracle'` such that the machine never gets stuck, its traces collapse onto the
source's traces under `oracle'`, it keeps its stack within the selected program's bound, and at
the end of each reactor step its trace collapses onto the source's trace exactly, with the
instructions of the step at most the step's static cost plus the declared cost, under
`SysCost.withC exts`, of the events the step adds. The hypotheses are those of `CCallSound.Statement`, with
the loader's start replaced by an `Init` state in a memory of the context. `cRun_of` derives it
from `CDrive.Statement` and `CEnv.Statement`. -/
def CRun.Statement : Prop :=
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

/-- Lin state `s` of program `P` is at a reactor-step boundary: it has halted, or no activation is
suspended and it is at the reactor loop's test `jz 1`. -/
def AtBoundary (P : Lin.Prog) (s : Lin.State) : Prop :=
  s.world.halted = false → s.stack = [] ∧
    ∃ fn l, P.funs[s.fn]? = some fn ∧ fn.code[s.pc]? = some (.jz (.imm 1) l)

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
inductive CStep (costModel : CostModel) (D : UInt64) (P : Lin.Prog) (fns : List CFn) (oracle : Oracle) :
    Lin.State → Lin.State → Prop where
  | lin {s s' : Lin.State} :
      (s.world.halted = false → ∀ fn, P.funs[s.fn]? = some fn → ∀ sym nr d args n,
        fn.code[s.pc]? = some (.ext sym nr d args (some n)) → sym ∉ fns.map CFn.sym) →
      Lin.step costModel D P oracle s = some s' → CStep costModel D P fns oracle s s'
  | cCall {s s₁ : Lin.State} {x : CFn} {d : Nat} {args : List Flat.ExtArg} {n : Nat} (r : Reply)
      (es : List Event) : x ∈ fns → CCallAt P s x d args n → cKinds args = some x.kinds →
      Lin.step costModel D P (Oracle.const r) s = some s₁ →
      CStep costModel D P fns oracle s
        { s₁ with world := ⟨s.world.events ++ es, x.noreturn⟩,
                  clock := s₁.clock + x.costOf ((cOps args).map (Flat.Operand.eval s.frame)) s.mem }

/-- The state that a call of a C function reaches in `CStep`, under the reply `r` and the C code's
events `es`, is `cAfter` of the call's outcome `cOutcome`, with the clock advanced by the declared
cost: `ccallSim` relates the machine to that state. -/
theorem cStep_cAfter {costModel : CostModel} {D : UInt64} {P : Lin.Prog} {s s₁ : Lin.State} {x : CFn}
    {d : Nat} {args : List Flat.ExtArg} {n : Nat} {r : Reply} (hat : CCallAt P s x d args n)
    (h : Lin.step costModel D P (Oracle.const r) s = some s₁) (es : List Event) (cost : Nat) :
    { s₁ with world := ⟨s.world.events ++ es, x.noreturn⟩, clock := s₁.clock + cost } =
      { cAfter s d (cOutcome x s args r es) with clock := s.clock + cost } := by
  obtain ⟨hw, fn, hfn, hi⟩ := hat
  simp only [Lin.step, hw, hfn, hi, Bool.false_eq_true, ite_false] at h
  split at h
  · simp only [Lin.exec, Option.some.injEq] at h
    subst h
    rfl
  · cases h

/-- `run` is a run of `CStep` from the start of `P`. -/
def CRunOf (costModel : CostModel) (D : UInt64) (P : Lin.Prog) (fns : List CFn) (oracle : Oracle)
    (run : Nat → Lin.State) : Prop :=
  run 0 = P.init ∧ ∀ i, CStep costModel D P fns oracle (run i) (run (i + 1))

/-- The machine half of `CRun.Statement`: the selected code of a program with C calls, from an
`Init` state and under `CAbi`, follows a run of `CStep` with its data region at a base `D` that
leaves it inside the address space. The machine never gets stuck and keeps its stack within the
selected program's bound. There are monotone machine times `τ i`, with `τ 0 = 0`, at which the
machine's trace is the events of Lin state `i`; every machine trace is a prefix of the events of
some Lin state; and from the start or a Lin state at a reactor-step boundary to a later state at a
boundary the machine runs at most the
instructions by which the Lin clock advances. `cDrive_of` in Millipede/Link/CDrive.lean derives it
from the driver's laws for the selected code, `CDriveLaws.Statement`. -/
def CDrive.Statement : Prop :=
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
        let m := Machine.run x64Linux m₀ oracle
        ∃ (run : Nat → Lin.State) (τ : Nat → Nat),
          D.toNat + p.memBytes < UInt64.size ∧ CRunOf x64Linux.costModel D P' fns oracle run ∧
          m.NeverStuck ∧ m.StackWithin (P'.stackBytes (Millipede.X64.frameModel.words k c)) ∧
          τ 0 = 0 ∧ (∀ i j, i ≤ j → τ i ≤ τ j) ∧ (∀ i, m.trace (τ i) = (run i).world.events) ∧
          (∀ n, ∃ i, m.trace n <+: (run i).world.events) ∧
          ∀ i j, i ≤ j → (i = 0 ∨ AtBoundary P' (run i)) → AtBoundary P' (run j) →
            m.instrs (τ j) - m.instrs (τ i) ≤ (run j).clock - (run i).clock

/-- The Lin half of `CRun.Statement`: every run of `CStep` of a compiled program with C calls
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
    RegAlloc.Lock (Lin.linearize fp p.memBytes) P' k c → CFnsOf exts P' fns →
    ∀ (costModel : CostModel) (D : UInt64) (oracle : Oracle) (run : Nat → Lin.State),
      D.toNat + p.memBytes < UInt64.size → CRunOf costModel D P' fns oracle run →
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
  intro p fp k c P' mb A fns exts hm hl hs hk L hA hb hC symTab Ctx D lo N m₀ hDs hst hld habi hc hI htop oracle
  obtain ⟨run, τ, hDm, hrun, h1, h2, h0, hmono, htr, hpre, hins⟩ :=
    hD p fp k c P' mb A fns exts hm hl hs hk L hA hb hC symTab Ctx D lo N m₀ hDs hst hld habi hc hI htop oracle
  obtain ⟨oracle', e1, e2, β, hβ0, hβ⟩ := hE p fp k c P' fns exts hm hl hs L hC _ D oracle run hDm hrun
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

/-- The soundness of a program compiled with C calls follows from the backend's run of it: the
loader's start is an `Init` state, and the stack bound of the selected program is at most the
source's. -/
theorem ccallSound_of (h : CRun.Statement) : CCallSound.Statement := by
  intro p fp k c P' mb A entry sz fns exts D hm hl hs hk L hA hb hen hsz hC symTab Ctx hDs hCtx hld habi
    s₀ hc hS oracle
  obtain ⟨lo, N, hI⟩ := init_of_start (k := k) (c := c) (hld _ hc) hen hsz hS
  -- Linux starts `rsp` at its stack top, a multiple of 16
  have htop : (lo + 8 * N) % 16 = 0 := by
    obtain ⟨a, -, hr⟩ := hS.regs
    have h1 : (Sel.wa lo N).toNat = lo + 8 * N := by
      have := hI.region.top; simp only [Sel.wa, UInt64.toNat_ofNat']; omega
    have h2 : Sel.wa lo N = Millipede.X64.linux.stackTop := by rw [← hI.sp, hr]; rfl
    rw [← h1, h2]; rfl
  have hst := Lin.lower_linearize_stackBytes_le x64Linux.frameModel hl p.memBytes
  obtain ⟨oracle', h1, h2, h3, h4⟩ :=
    h p fp k c P' mb A fns exts hm hl hs hk L hA hb hC symTab Ctx D lo N s₀ hDs hCtx hld habi hc hI htop oracle
  exact ⟨oracle', h1, h2, h3.mono (Nat.le_trans (L.stackBytes _) hst), h4⟩

end Millipede.Comp.X64
