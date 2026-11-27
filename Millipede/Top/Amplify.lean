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
that its event records in its buffers. For `read` this is the number of bytes read and for
`write` the number written, and a call without buffers, such as `exit`, moves none. The cap needs
an oracle that delivers as many bytes as the count it returns, which `Oracle.Honest` states,
because otherwise a `read` could report bytes it never delivered.

`Program.Amplification p κ A C` says that for every honest oracle, after `n` reactor steps, the
steps that the source semantics took in the reactor steps begun before `exit` are at most `A`
times the bytes moved plus `C` times the extern calls made. The steps after `exit` are not
counted, since the image stops there, and `init` is bounded by its static cost alone.
-/

namespace Millipede

/-- The bytes an extern call moved: its result word, capped at the bytes in its buffers. -/
def Event.moved (e : Event) : Nat :=
  min e.result.toNat ((e.bytesIn.map List.length).sum + (e.bytesOut.map List.length).sum)

/-- The bytes moved by a trace of extern calls. -/
def bytesMoved (es : List Event) : Nat := (es.map Event.moved).sum

/-- An oracle is honest when every reply whose result word fits in the call's output buffers
delivers at least that many bytes into them. -/
def Oracle.Honest (ω : Oracle) : Prop :=
  ∀ (h : List Event) (c : Call), (ω.answer h c).result.toNat ≤ c.outCaps.sum →
    (ω.answer h c).result.toNat ≤
      ((fitOut c.outCaps (ω.answer h c).bytesOut).map List.length).sum

namespace Program

/-- The steps of the reactor steps from 1 to `n` that begin before `exit`. -/
def liveSteps (p : Program) (ω : Oracle) (κ : CostModel) : Nat → Nat
  | 0 => 0
  | n + 1 => p.liveSteps ω κ n + if p.halted ω n then 0 else p.stepSteps ω κ (n + 1)

/-- For every honest oracle and every `n`, the reactor steps up to `n` take at most `A` steps per
byte moved and `C` steps per extern call. -/
def Amplification (p : Program) (κ : CostModel) (A C : Nat) : Prop :=
  ∀ ω : Oracle, ω.Honest → ∀ n,
    p.liveSteps ω κ n ≤ A * bytesMoved (p.events ω n) + C * (p.events ω n).length

/-- Once the program has exited, later reactor steps add no steps. -/
theorem liveSteps_halted (p : Program) (ω : Oracle) (κ : CostModel) (n : Nat)
    (h : p.halted ω n = true) : ∀ k, p.liveSteps ω κ (n + k) = p.liveSteps ω κ n := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk : p.halted ω (n + k) = true := by
      have := p.events_halted ω n h k
      simp only [halted] at h ⊢
      rw [this]; exact h
    rw [← Nat.add_assoc, liveSteps, ite_eq_left hk, Nat.add_zero, ih]

end Program

end Millipede
