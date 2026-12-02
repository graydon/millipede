module

public import Millipede.Compile.Lower

@[expose] public section

/-!
# Reference-call parameters against their footprint

A reference call copies its arguments into the callee's block in a layout fixed by the callee's
calling convention, and `RArgs.frame` is the bytes that layout takes. Core's stack measure with
own data charges the block `RArgs.bytes` instead, which is a bound in every convention.

## Theorem map

`RArgs.frame_le_bytes` says that the parameters of a reference call take at most their footprint,
because a reference parameter takes 8 or 16 bytes and an owned one its size.
-/

namespace Millipede

open Flat

/-- The parameters of a reference call take at most their footprint in the callee's block, in
every convention, because a reference parameter takes 8 or 16 bytes. -/
theorem RArgs.frame_le_bytes {varTypes : List Ty} :
    ∀ {ps os : List Ty} (args : RArgs varTypes ps os) (cs : List Bool), args.frame cs ≤ args.bytes
  | _, _, .nil, _ => by simp [RArgs.frame, RArgs.bytes]
  | _, _, .own _ as, cs => by
    have := as.frame_le_bytes cs.tail; simp only [RArgs.frame, RArgs.bytes]; omega
  | _, _, .shr _ as, cs => by
    have := as.frame_le_bytes cs.tail
    simp only [RArgs.frame, RArgs.bytes, Mode.bytes, refW]; split <;> omega
  | _, _, .mut _ as, cs => by
    have := as.frame_le_bytes cs.tail
    simp only [RArgs.frame, RArgs.bytes, Mode.bytes, refW]; split <;> omega

end Millipede
