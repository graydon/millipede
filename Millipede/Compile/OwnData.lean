module

public import Millipede.Compile.Lower

@[expose] public section

/-!
# Own data against the lowering's region need

The lowering places a callee's data above its caller's in one data region, and `Exp.memNeed`
counts the bytes a term needs there, callees included. When each activation's stack block holds its
own data instead, the same bytes are split into the own data of the activation, `Exp.ownData`, and
the callees' frames and own data on the stack, `Exp.ownStackBytes`.

## Theorem map

`Exp.memNeed_le_ownData` says that the region need of a term is at most its own data plus the
callees' stack with own data, for every frame model. It rests on `tempBytes_add_ptrFrame` (a
plain call's temporaries and its callee's parameter block take at most the parameters' bytes and a
word each), `RArgs.frame_le_bytes` (a reference parameter takes at most 16 bytes) and
`Place.slotW_le`.
-/

namespace Millipede

open Flat


/-- The parameters of a reference call take at most their footprint in the callee's region, in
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

/-- A borrow's slot takes at most 16 bytes. -/
theorem Place.slotW_le {varTypes : List Ty} {t : Ty} (p : Place varTypes t) : p.slotW ≤ 16 := by
  unfold Place.slotW; split <;> omega

/-- A plain call's temporaries in its caller and its callee's parameter block together take at
most the parameters' bytes and one word for each parameter. -/
theorem tempBytes_add_ptrFrame (wp : Nat → Bool) :
    ∀ (ps : List Ty) (j : Nat), tempBytes wp ps j + ptrFrame wp ps j ≤ ctxBytes ps + 8 * ps.length
  | [], _ => Nat.le_refl _
  | t :: ts, j => by
    have := tempBytes_add_ptrFrame wp ts (j + 1)
    simp only [tempBytes, ptrFrame, ctxBytes, List.length_cons]; split <;> omega

/-- The lowering's region need of a term is at most the term's own data plus the stack its callees
take with their frames and own data, for every frame model. Each case of `Exp.memNeed` matches the
same case of `Exp.ownData`, except that a call's callee need moves to `Exp.ownStackBytes`. -/
theorem Exp.memNeed_le_ownData (frameModel : FrameModel) :
    ∀ {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t),
      e.memNeed ≤ e.ownData + e.ownStackBytes frameModel := by
  intro varTypes t e
  induction e with
  | call m _ => nomatch m
  | callRef m _ _ _ => nomatch m
  | @callB _ ps _ _ body _ =>
    have := tempBytes_add_ptrFrame body.wordParam ps 0
    simp only [Exp.memNeed, Exp.ownData, Exp.ownStackBytes]; split <;> omega
  | callRefB _ _ body args k _ ihk =>
    have := args.frame_le_bytes (callConv body args)
    simp only [Exp.memNeed, Exp.ownData, Exp.ownStackBytes]; omega
  | borrowShr p _ _ _ _ =>
    have := p.slotW_le; simp only [Exp.memNeed, Exp.ownData, Exp.ownStackBytes]; omega
  | borrowMut p _ _ _ _ =>
    have := p.slotW_le; simp only [Exp.memNeed, Exp.ownData, Exp.ownStackBytes]; omega
  | _ => simp only [Exp.memNeed, Exp.ownData, Exp.ownStackBytes] at * <;> omega

end Millipede
