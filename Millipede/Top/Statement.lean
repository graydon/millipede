module

public import Millipede.Core.Program
public import Millipede.Target.Target
public import Millipede.Opt.Pass

@[expose] public section

/-!
# The top-level statement

`CompileSound.Statement compile t` is the statement of `compile_sound`, parameterised by the
compiler so that it is stated independently of any one compiler. `Millipede.compile_sound` in
`Top/Sound.lean` proves it for `compile` and `x64Linux` without hypotheses.

For a program `p` that compiled to the bytes `b` and is `Safe`, there is a machine state `s₀` that
the format's loader model produces from `b`, and for every oracle `oracle` the machine run `m` from
`s₀` has four properties:

1. It never gets stuck, so there is no fault, no undecodable instruction and no unsupported system
   call.
2. It has the same event trace as the source, `TraceEq m.trace (p.events oracle)`, which means the same
   extern calls in the same order with the same data, whether the trace is finite or infinite.
3. It keeps its stack within `p.stackOwn t.frameModel` bytes.
4. Its work in reactor step `k`, which is the instructions it executes plus the kernel's
   declared cost `t.costModel.sys` of the system calls it makes, is at most `p.stepCost k oracle t.costModel` plus the
   declared cost of the extern calls that reactor step makes, with the step boundaries tied to
   the trace.

The bytes are a `ByteArray`, and the loader model reads `b.data.toList`. Traces are compared as
limits of growing prefixes, because a reactor runs forever. `Machine.Exec.StepsWithin` makes the
instructions per reactor step precise. It requires increasing machine times at which the machine's
trace is exactly the source trace after that many reactor steps, with the instruction count of each
segment bounded, so a compiler cannot move events or work between reactor steps beyond what the
bounds allow. `p.stepCost k oracle costModel` is Core's static bound for one step, evaluated at the
target's cost model, and the kernel's declared cost is a trusted function of each call's event.

The proof works with `Program.sem p oracle costModel`, the source semantics at the level of reactor
steps, as a `Sem` whose state `k` is the number of reactor steps done, with `init` as step 0. Its
trace is `p.events oracle (k-1)` and its clock is the sum of the steps that the source semantics
takes in the reactor steps done, which each stay within the static step bound. The passes'
simulations compose with `FwdSim.comp`, and `Top/Sound.lean` assembles them.

`SoundFor t p bs` is the conclusion of the statement for one program and one list of bytes, with
no compiler in it, so a corollary stated over it applies to the bytes of any compile, whole
program or module by module. `SoundFor.of_sim` carries it from an optimised program to the program
it optimises.
-/

namespace Millipede

/-! ## The statement -/

/-- The statement of `compile_sound` for a compiler `compile` and a target `t`. -/
def CompileSound.Statement (compile : Program → Target → Except String ByteArray)
    (t : Target) : Prop :=
  ∀ (p : Program) (b : ByteArray), compile p t = .ok b → p.Safe →
    ∃ s₀, t.fmt.load b.data.toList = some s₀ ∧
      ∀ oracle : Oracle,
        let m := Machine.run t s₀ oracle
        m.NeverStuck ∧
        TraceEq m.trace (p.events oracle) ∧
        m.StackWithin (p.stackOwn t.frameModel) ∧
        m.StepsWithin (p.events oracle) (fun k => p.stepCost k oracle t.costModel)

/-! ## The conclusion for one program and its bytes -/

/-- A stack bound holds for every larger bound. -/
theorem Machine.Exec.StackWithin.mono {t : Target} {m : Machine.Exec t} {a b : Nat} (h : m.StackWithin a)
    (hab : a ≤ b) : m.StackWithin b := fun n s hs => Nat.le_trans (h n s hs) hab

/-- A step bound holds for every larger bound. -/
theorem Machine.Exec.StepsWithin.mono {t : Target} {m : Machine.Exec t} {ev : Nat → List Event}
    {a b : Nat → Nat} (h : m.StepsWithin ev a) (hab : ∀ k, a k ≤ b k) : m.StepsWithin ev b := by
  obtain ⟨marks, h0, h⟩ := h
  exact ⟨marks, h0, fun k => ⟨(h k).1, (h k).2.1, Nat.le_trans (h k).2.2 (Nat.add_le_add_right (hab k) _)⟩⟩

/-- The conclusion of `compile_sound` for program `p`, target `t` and bytes `bs`. -/
def SoundFor (t : Target) (p : Program) (bs : List UInt8) : Prop :=
  ∃ s₀, t.fmt.load bs = some s₀ ∧ ∀ oracle : Oracle,
    let m := Machine.run t s₀ oracle
    m.NeverStuck ∧ TraceEq m.trace (p.events oracle) ∧ m.StackWithin (p.stackOwn t.frameModel) ∧
      m.StepsWithin (p.events oracle) (fun k => p.stepCost k oracle t.costModel)

/-- The conclusion of `compile_sound` for a program carries over to every program of which it is
an optimisation. -/
theorem SoundFor.of_sim {t : Target} {p q : Program} {bs : List UInt8} (hq : q.Sim t.costModel t.frameModel p)
    (h : SoundFor t q bs) : SoundFor t p bs := by
  obtain ⟨s₀, hl, h⟩ := h
  refine ⟨s₀, hl, fun oracle => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := h oracle
  refine ⟨h1, Opt.Sim.events hq oracle ▸ h2, h3.mono (Opt.Sim.stackOwn_le _ _ _ _ hq), ?_⟩
  rw [← Opt.Sim.events hq oracle]
  exact h4.mono fun k => Opt.Sim.stepCost_le hq k oracle

/-! ## The reactor-level source semantics and the reduction to a simulation -/

namespace Program

/-- The source trace after `k` reactor steps, where 0 means that nothing has run yet. -/
def traceAfter (p : Program) (oracle : Oracle) : Nat → List Event
  | 0 => []
  | k + 1 => p.events oracle k

/-- The sum of the steps that the source semantics takes in reactor steps `0..k-1`. -/
def costPrefix (p : Program) (oracle : Oracle) (costModel : CostModel) : Nat → Nat
  | 0 => 0
  | k + 1 => costPrefix p oracle costModel k + p.stepSteps oracle costModel k

/-- The reactor as a `Sem`, for a fixed oracle `oracle` and cost model `costModel`. Its state `k` is
the number of reactor steps done, and one step runs the next reactor step. It never gets stuck, and
after `exit` the trace no longer changes, which is the stuttering of a halted program. -/
abbrev sem (p : Program) (oracle : Oracle) (costModel : CostModel) : Sem where
  State := Nat
  step _ k := some (k + 1)
  events k := p.traceAfter oracle k
  clock k := p.costPrefix oracle costModel k

theorem sem_run (p : Program) (oracle : Oracle) (costModel : CostModel) (oracle' : Oracle) :
    ∀ (n k : Nat), (p.sem oracle costModel).run oracle' k n = some (k + n)
  | 0, k => rfl
  | n + 1, k => by
    rw [Sem.run_succ]
    show (p.sem oracle costModel).run oracle' (k + 1) n = some (k + (n + 1))
    rw [sem_run p oracle costModel oracle' n (k + 1)]; congr 1; omega

theorem sem_neverStuck (p : Program) (oracle : Oracle) (costModel : CostModel) (oracle' : Oracle) (k : Nat) :
    (p.sem oracle costModel).NeverStuck oracle' k := by
  intro n; rw [sem_run]; rfl

theorem sem_clockAt (p : Program) (oracle : Oracle) (costModel : CostModel) (oracle' : Oracle) (k : Nat) :
    (p.sem oracle costModel).clockAt oracle' (0 : Nat) k = p.costPrefix oracle costModel k := by
  unfold Sem.clockAt; rw [sem_run, Nat.zero_add]

theorem sem_traceAt (p : Program) (oracle : Oracle) (costModel : CostModel) (oracle' : Oracle) :
    (p.sem oracle costModel).traceAt oracle' (0 : Nat) = p.traceAfter oracle := by
  funext k
  unfold Sem.traceAt; rw [sem_run, Nat.zero_add]

theorem traceEq_traceAfter (p : Program) (oracle : Oracle) :
    TraceEq (p.traceAfter oracle) (p.events oracle) := by
  constructor
  · intro n
    cases n with
    | zero => exact ⟨0, List.nil_prefix⟩
    | succ n => exact ⟨n, List.prefix_refl _⟩
  · intro m; exact ⟨m + 1, List.prefix_refl _⟩

end Program

end Millipede
