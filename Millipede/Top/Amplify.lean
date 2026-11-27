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

`amplification_of_potential` proves the property from a bound on each reactor step. A potential
on the root holds the steps paid for in advance, such as a charge for each buffered byte not yet
examined, and each step may take what its bytes and calls pay plus what the potential drops.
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

/-- A potential argument proves `Amplification`. `Φ` assigns each root a number of steps paid for
in advance. When `init` leaves at most what its moves and calls pay for, and each reactor step
begun before `exit` takes at most its moves and calls plus the drop in `Φ`, the steps up to every
`n` are within `A` per byte moved and `C` per call. -/
theorem amplification_of_potential (p : Program) (κ : CostModel) (A C : Nat)
    (Φ : p.State.carrier → Nat)
    (h0 : ∀ ω : Oracle, ω.Honest →
      Φ (p.run ω 0).1 ≤ A * bytesMoved (p.events ω 0) + C * (p.events ω 0).length)
    (hs : ∀ ω : Oracle, ω.Honest → ∀ k, p.halted ω k = false →
      p.stepSteps ω κ (k + 1) + Φ (p.run ω (k + 1)).1 +
          (A * bytesMoved (p.events ω k) + C * (p.events ω k).length) ≤
        Φ (p.run ω k).1 + (A * bytesMoved (p.events ω (k + 1)) + C * (p.events ω (k + 1)).length)) :
    p.Amplification κ A C := by
  intro ω hω n
  suffices h : p.liveSteps ω κ n ≤ A * bytesMoved (p.events ω n) + C * (p.events ω n).length ∧
      (p.halted ω n = false → p.liveSteps ω κ n + Φ (p.run ω n).1 ≤
        A * bytesMoved (p.events ω n) + C * (p.events ω n).length) from h.1
  induction n with
  | zero => exact ⟨by simp [liveSteps], fun _ => by simpa [liveSteps] using h0 ω hω⟩
  | succ n ih =>
    cases hh : p.halted ω n with
    | true =>
      have he : p.events ω (n + 1) = p.events ω n := by
        simp only [events]; rw [p.run_halted ω n hh]
      have hh' : p.halted ω (n + 1) = true := by
        simp only [halted] at hh ⊢; rw [p.run_halted ω n hh]; exact hh
      simp only [liveSteps, hh, ite_true, Nat.add_zero, he, hh']
      exact ⟨ih.1, fun h => absurd h (by simp)⟩
    | false =>
      have := hs ω hω n hh
      have := ih.2 hh
      simp only [liveSteps, hh, Bool.false_eq_true, ite_false]
      constructor
      · omega
      · intro _; omega

end Program

end Millipede
