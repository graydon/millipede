module

public import Millipede.Core.Program

@[expose] public section

/-!
# Amplification

A program amplifies its input when a peer can make it do much more work than the peer pays for in
bytes sent and received. The bound on each reactor step does not rule this out, because a step that
reads one byte may still examine every byte of a buffer, so a peer that sends one byte per `read`
buys a whole buffer's work per byte.

The bytes an extern call moves, `Event.moved`, are the count the call returns, capped at the bytes
that its event records in its buffers. The cap needs an oracle that delivers as many bytes as the
count it returns, which `Oracle.Honest` states, because otherwise a `read` could report bytes it
never delivered.

`Program.Amplification p costModel A C` says that for every honest oracle, after `n` reactor steps,
every extern called so far has a declared kernel cost in `costModel.sys`, and the work done is at
most `A` times the bytes moved plus `C` times the extern calls made. The work is the steps that the
source semantics took in the reactor steps begun before `exit`, plus the kernel's declared cost of
every call made, so a program cannot amplify through a system call whose kernel work grows faster
than the bytes it moves. The steps after `exit` are not counted, since the image stops there, and
`init`'s own steps are bounded by its static cost alone.

`amplification_of_potential` proves the property from a bound on each reactor step's own steps
and a bound on the kernel's cost of each call. A potential on the root holds the steps paid for in
advance, such as a charge for each buffered byte not yet examined, and each step may take what its
bytes and calls pay plus what the potential drops. The kernel's cost adds its own constants per
call and per byte.
-/

namespace Millipede

/-- The bytes moved by a trace of extern calls. -/
def bytesMoved (es : List Event) : Nat := (es.map Event.moved).sum

/-- An oracle is honest when every reply whose result word fits in the call's output buffers
delivers at least that many bytes into them. -/
def Oracle.Honest (oracle : Oracle) : Prop :=
  ∀ (h : List Event) (c : Call), (oracle.answer h c).result.toNat ≤ c.outCaps.sum →
    (oracle.answer h c).result.toNat ≤
      ((fitOut c.outCaps (oracle.answer h c).bytesOut).map List.length).sum

namespace Program

/-- The steps of the reactor steps from 1 to `n` that begin before `exit`. -/
def liveSteps (p : Program) (oracle : Oracle) (costModel : CostModel) : Nat → Nat
  | 0 => 0
  | n + 1 => p.liveSteps oracle costModel n + if p.halted oracle n then 0 else p.stepSteps oracle costModel (n + 1)

/-- For every honest oracle and every `n`, every extern called by reactor step `n` has a declared
kernel cost, and the reactor steps up to `n` together with the kernel's declared cost of their
calls take at most `A` steps per byte moved and `C` steps per extern call. -/
def Amplification (p : Program) (costModel : CostModel) (A C : Nat) : Prop :=
  ∀ oracle : Oracle, oracle.Honest → ∀ n,
    (∀ e ∈ p.events oracle n, costModel.sys.Bounded e.sym = true) ∧
    p.liveSteps oracle costModel n + costModel.sys.trace (p.events oracle n) ≤
      A * bytesMoved (p.events oracle n) + C * (p.events oracle n).length

/-- Once the program has exited, later reactor steps add no steps. -/
theorem liveSteps_halted (p : Program) (oracle : Oracle) (costModel : CostModel) (n : Nat)
    (h : p.halted oracle n = true) : ∀ k, p.liveSteps oracle costModel (n + k) = p.liveSteps oracle costModel n := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk : p.halted oracle (n + k) = true := by
      have := p.events_halted oracle n h k
      simp only [halted] at h ⊢
      rw [this]; exact h
    rw [← Nat.add_assoc, liveSteps, ite_eq_left hk, Nat.add_zero, ih]

/-- A potential argument proves `Amplification`. `potential` assigns each root a number of steps
paid for in advance. When `init` leaves at most what its moves and calls pay for, and each reactor
step begun before `exit` takes at most its moves and calls plus the drop in `potential`, the
program's own steps up to every `n` are within `A` per byte moved and `C` per call. When moreover
every extern called has a declared kernel cost of at most `Ck` plus `Ak` per byte moved, the work up
to every `n` is within `A + Ak` per byte moved and `C + Ck` per call. -/
theorem amplification_of_potential (p : Program) (costModel : CostModel) (A C Ak Ck : Nat)
    (potential : p.State.carrier → Nat)
    (hb : ∀ oracle : Oracle, oracle.Honest → ∀ n, ∀ e ∈ p.events oracle n, costModel.sys.Bounded e.sym = true)
    (hk : ∀ e, costModel.sys.event e ≤ Ck + Ak * e.moved)
    (h0 : ∀ oracle : Oracle, oracle.Honest →
      potential (p.run oracle 0).root ≤ A * bytesMoved (p.events oracle 0) + C * (p.events oracle 0).length)
    (hs : ∀ oracle : Oracle, oracle.Honest → ∀ k, p.halted oracle k = false →
      p.stepSteps oracle costModel (k + 1) + potential (p.run oracle (k + 1)).root +
          (A * bytesMoved (p.events oracle k) + C * (p.events oracle k).length) ≤
        potential (p.run oracle k).root + (A * bytesMoved (p.events oracle (k + 1)) + C * (p.events oracle (k + 1)).length)) :
    p.Amplification costModel (A + Ak) (C + Ck) := by
  intro oracle horacle n
  refine ⟨hb oracle horacle n, ?_⟩
  have hK := costModel.sys.trace_le hk (p.events oracle n)
  have hP : p.liveSteps oracle costModel n ≤ A * bytesMoved (p.events oracle n) + C * (p.events oracle n).length := by
    clear hK
    suffices h : p.liveSteps oracle costModel n ≤ A * bytesMoved (p.events oracle n) + C * (p.events oracle n).length ∧
        (p.halted oracle n = false → p.liveSteps oracle costModel n + potential (p.run oracle n).root ≤
          A * bytesMoved (p.events oracle n) + C * (p.events oracle n).length) from h.1
    induction n with
    | zero => exact ⟨by simp [liveSteps], fun _ => by simpa [liveSteps] using h0 oracle horacle⟩
    | succ n ih =>
      cases hh : p.halted oracle n with
      | true =>
        have he : p.events oracle (n + 1) = p.events oracle n := by
          simp only [events]; rw [p.run_halted oracle n hh]
        have hh' : p.halted oracle (n + 1) = true := by
          simp only [halted] at hh ⊢; rw [p.run_halted oracle n hh]; exact hh
        simp only [liveSteps, hh, ite_true, Nat.add_zero, he, hh']
        exact ⟨ih.1, fun h => absurd h (by simp)⟩
      | false =>
        have := hs oracle horacle n hh
        have := ih.2 hh
        simp only [liveSteps, hh, Bool.false_eq_true, ite_false]
        constructor
        · omega
        · intro _; omega
  simp only [bytesMoved, Nat.add_mul] at hK hP ⊢
  omega

end Program

end Millipede
