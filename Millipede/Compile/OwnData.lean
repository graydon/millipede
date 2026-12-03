module

public import Millipede.Compile.Lower

@[expose] public section

/-!
# Reference-call parameters against their charge

A reference callee keeps one word in its block for each parameter it receives in a frame slot,
and two for a reference it receives as a pair of addresses, so `RArgs.frame` is the bytes its
parameters take. Core's stack measure charges the callee's block `RArgs.ptrBytes` for them, 8 for
an owned parameter and 16 for a reference, which bounds `RArgs.frame` when every owned parameter
kept by value is at most a word.

## Theorem map

`RArgs.frame_le_ptrBytes` is that bound, by induction over the arguments.
-/

namespace Millipede

open Flat

/-- The parameters of a reference call take at most the callee-block bytes that Core charges for
them, when every parameter that `wq` keeps by value is at most a word, because an owned parameter
then takes at most 8 bytes and a reference 8 or 16. -/
theorem RArgs.frame_le_ptrBytes {varTypes : List Ty} (wq : Nat → Bool) :
    ∀ {ps os : List Ty} (args : RArgs varTypes ps os) (cs : List Bool) (j : Nat),
      (∀ i, wq (j + i) = true → (ps.getD i .unit).size ≤ 8) →
      args.frame wq cs j ≤ args.ptrBytes
  | _, _, .nil, _, _, _ => by simp [RArgs.frame, RArgs.ptrBytes]
  | _, _, .own _ as, cs, j, hw => by
    have := as.frame_le_ptrBytes wq cs.tail (j + 1) (fun i h => by
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using hw (i + 1) (by simpa [Nat.add_assoc, Nat.add_comm 1 i] using h))
    have h0 := hw 0
    simp only [RArgs.frame, RArgs.ptrBytes, Nat.add_zero, List.getD_cons_zero] at h0 ⊢
    split <;> simp_all <;> omega
  | _, _, .shr _ as, cs, j, hw => by
    have := as.frame_le_ptrBytes wq cs.tail (j + 1) (fun i h => by
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using hw (i + 1) (by simpa [Nat.add_assoc, Nat.add_comm 1 i] using h))
    simp only [RArgs.frame, RArgs.ptrBytes, refW]; split <;> omega
  | _, _, .mut _ as, cs, j, hw => by
    have := as.frame_le_ptrBytes wq cs.tail (j + 1) (fun i h => by
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using hw (i + 1) (by simpa [Nat.add_assoc, Nat.add_comm 1 i] using h))
    simp only [RArgs.frame, RArgs.ptrBytes, refW]; split <;> omega

end Millipede
