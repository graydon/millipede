module

public import Millipede.Core.Stack
public import Millipede.Compile.Sem
public import Millipede.Object.Format

@[expose] public section

/-!
# Targets and machine runs

A `Target` bundles an ISA model, an ABI on it, an executable format, and the two resource hooks
every backend supplies. The cost model `costModel` gives instructions per source construct, and the
compiler checks that its code takes at most that many, so that each reactor step runs at most
`p.stepCost k oracle t.costModel` instructions. Its field `costModel.sys` declares the kernel's work
for each system call, which the machine's work counts on top of the instructions. The frame model
`frameModel` gives the bytes of stack that an activation with `w` word slots occupies, return
address and alignment included, so that the stack depth is at most `p.stackBytes t.frameModel`.

`Target.sem` is the machine as a `Sem`, whose state is the machine state together with the
number of instructions executed. A step fetches, decodes and executes one instruction, with
system calls answered by the oracle through `Abi.trap`. After `exit` the machine stutters,
stepping to itself and executing nothing more.

`Machine.run t s₀ oracle` is the execution from `s₀`. It never gets stuck when there is never a
fault, an undecodable instruction or an unsupported system call. Its observations are the events
after `n` steps, the instructions executed in the first `n` steps, the work, which adds the
kernel's declared cost of the system calls made, the stack bound `StackWithin` and the bound on
the work of each reactor step `StepsWithin`. `Target.Laws t` collects the proof obligations
of a target, the laws of its ISA and of its format.
-/

namespace Millipede

/-- A compilation target. -/
structure Target where
  name : String
  isa : Isa
  abi : Abi isa
  fmt : Format isa abi
  /-- The instructions per source construct. -/
  costModel : CostModel
  /-- The frame sizes. -/
  frameModel : FrameModel
  /-- The width of a size in bits, so the target's largest size `Word.max` is `2^wordBits - 1`. -/
  wordBits : Nat := 64

/-- The proof obligations of a target. -/
structure Target.Laws (t : Target) : Prop where
  isa : t.isa.Laws
  fmt : t.fmt.Laws

namespace Target

variable (t : Target)

/-- The machine as a semantics, whose state is the machine state and the instruction count. A
halted machine stutters. -/
def sem : Sem where
  State := MState t.isa.Regs × Nat
  step oracle s :=
    if s.1.world.halted then some s
    else (t.isa.step (t.abi.trap oracle) s.1).map (fun s' => (s', s.2 + 1))
  events s := s.1.world.events
  clock s := s.2

variable {t}

/-- With the ISA laws, the machine only extends the trace and counts up. -/
theorem sem_mono (hl : t.isa.Laws) : t.sem.Mono where
  events oracle s s' h := by
    simp only [sem] at h ⊢
    split at h
    · cases h; exact List.prefix_refl _
    · cases hs : t.isa.step (t.abi.trap oracle) s.1 with
      | none => rw [hs] at h; cases h
      | some s₁ =>
        rw [hs] at h; cases h
        exact (t.abi.step_respects hl oracle hs).2
  clock oracle s s' h := by
    simp only [sem] at h ⊢
    split at h
    · cases h; exact Nat.le_refl _
    · cases hs : t.isa.step (t.abi.trap oracle) s.1 with
      | none => rw [hs] at h; cases h
      | some s₁ => rw [hs] at h; cases h; exact Nat.le_succ _

end Target

/-- An execution of target `t` from machine state `s₀` under oracle `oracle`. -/
structure Machine.Exec (t : Target) where
  s₀ : MState t.isa.Regs
  oracle : Oracle

/-- The execution of `t` from `s₀` under `oracle`, finite or infinite. -/
def Machine.run (t : Target) (s₀ : MState t.isa.Regs) (oracle : Oracle) : Machine.Exec t :=
  ⟨s₀, oracle⟩

namespace Machine.Exec

variable {t : Target} (m : Machine.Exec t)

/-- The `Sem` state at time `0`. -/
def start : t.sem.State := (m.s₀, 0)

/-- The machine state after `n` steps, or `none` if it is stuck by then. -/
def state (n : Nat) : Option (MState t.isa.Regs) :=
  (t.sem.run m.oracle m.start n).map Prod.fst

/-- No fault, no undecodable instruction, no unsupported system call, ever. -/
def NeverStuck : Prop := t.sem.NeverStuck m.oracle m.start

/-- The events observed after `n` steps. -/
def trace (n : Nat) : List Event := t.sem.traceAt m.oracle m.start n

/-- The instructions executed during the first `n` steps, where steps after `exit` execute
nothing. -/
def instrs (n : Nat) : Nat := t.sem.clockAt m.oracle m.start n

/-- At every time the stack pointer lies within `b` bytes below its initial value, as
`(sp₀ - sp) mod 2⁶⁴ ≤ b`. So it is never above `sp₀` either, short of wrapping past the whole
address space. -/
def StackWithin (b : Nat) : Prop :=
  ∀ n s, m.state n = some s → (t.isa.sp m.s₀.regs - t.isa.sp s.regs).toNat ≤ b

/-- The work done in the first `n` steps, which is the instructions executed plus the kernel's
declared cost `t.costModel.sys` of the system calls made. -/
def work (n : Nat) : Nat := m.instrs n + t.costModel.sys.trace (m.trace n)

/-- Work bounds for each reactor step. There are monotone machine times `marks k` with
`marks 0 = 0` such that by time `marks (k+1)` the machine has produced exactly the trace `ev k`,
the source trace after reactor steps `0..k`. The work between `marks k` and `marks (k+1)` is at
most `bound k` plus the kernel's declared cost of the events added in that interval, which are the
events of `ev k` beyond the trace at `marks k`. So the work of reactor step `k` is at most
`bound k` plus the kernel's declared cost of the system calls that the step makes. -/
def StepsWithin (ev : Nat → List Event) (bound : Nat → Nat) : Prop :=
  ∃ marks : Nat → Nat, marks 0 = 0 ∧ ∀ k, marks k ≤ marks (k + 1) ∧
    m.trace (marks (k + 1)) = ev k ∧
    m.work (marks (k + 1)) - m.work (marks k) ≤
      bound k + (t.costModel.sys.trace (ev k) - t.costModel.sys.trace (m.trace (marks k)))

/-- A bound on the instructions between marks is a bound on the work, since the kernel's cost of
the trace at the later mark is that of `ev k`. -/
theorem StepsWithin.of_instrs {ev : Nat → List Event} {bound : Nat → Nat}
    (h : ∃ marks : Nat → Nat, marks 0 = 0 ∧ ∀ k, marks k ≤ marks (k + 1) ∧
      m.trace (marks (k + 1)) = ev k ∧ m.instrs (marks (k + 1)) - m.instrs (marks k) ≤ bound k) :
    m.StepsWithin ev bound := by
  obtain ⟨marks, h0, h⟩ := h
  refine ⟨marks, h0, fun k => ⟨(h k).1, (h k).2.1, ?_⟩⟩
  have := (h k).2.2
  simp only [work, (h k).2.1]
  omega

end Machine.Exec

end Millipede
