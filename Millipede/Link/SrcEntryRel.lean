module

public import Millipede.Link.SrcEntryShape

@[expose] public section

/-!
# The frame and memory of an export at its entry

The lowered body of an export reads its parameters from the entry frame and from memory. A
parameter that the word-parameter predicate marks is in a frame slot, which holds a word
parameter's word or a reference's or slice's address. Every other parameter has storage in the
callee's region, where the entry stub has copied it: a word parameter's value bytes, or a
reference's or slice's address in its eight-byte pointer slot. A referent itself is read where its
caller lent it.

Theorem map:
- `slotsIn_kind`: the marked parameters take one frame slot each.
- `entryFrame_slot`: the entry frame holds the slot words from slot `FR` on, last first.
- `fenvRel_kind`: the entry frame represents every environment the argument words denote, from
  `ParamDenotes.slotRel` for a word and the address for a reference or slice.
- `menvRel_kind`: memory represents every such environment, from `refDenotes_iff_varRel` and
  `sliceDenotes_iff_varRel` at the referents and from `StubPlaced` in the callee's region.
-/

namespace Millipede.Comp.X64

open Millipede.Flat

/-- The entry stub has placed a parameter of kind `k` and type `t`, whose argument words start
with `ws`, at offset `o` of the callee's region at `bp` in memory `h`. A word parameter's storage
holds the bytes of every value its word represents, and a reference's or slice's pointer slot holds
its address. This is proof-only evidence. -/
def ParamKind.Placed (h : Heap) (bp : Nat) (t : Ty) : ParamKind → List UInt64 → Nat → Prop
  | .word, ws, o => ∀ v : t.carrier, WordRel t v (ws.headD 0) → RefDenotes h t (bp + o) v
  | _, ws, o => decodeLE (rd h (bp + o) 8) = ws.headD 0

/-- The entry stub has placed, in memory `h` at the callee's region `bp`, every parameter of `ps`
with kinds `ks`, numbered from `j` at offsets from `o`, that `wp` does not keep in a frame slot.
This is proof-only evidence; the stub's code establishes it. -/
def StubPlaced (h : Heap) (bp : Nat) (wp : Nat → Bool) :
    List Ty → List ParamKind → List UInt64 → Nat → Nat → Prop
  | t :: ts, k :: ks, ws, o, j =>
      (wp j = false → k.Placed h bp t ws o) ∧
        StubPlaced h bp wp ts ks (ws.drop k.words) (o + k.bytes t) (j + 1)
  | _, _, _, _, _ => True

variable {D : UInt64} {M : Nat} {h : Heap}

/-- The parameters that `wp` marks take one frame slot each, as many as their slot words. -/
theorem slotsIn_kind (wp : Nat → Bool) :
    ∀ {ps : List Ty} (env : Env ps) (ks : List ParamKind) (ws : List UInt64) (o j : Nat),
      ArgsDenote D M h env ks ws →
      slotsIn (slotW wp (kindLocs ps ks o) j) = (slotWords wp ks ws j).length
  | _, .nil, [], _, _, _, _ => rfl
  | _, .nil, _ :: _, _, _, _, hd => by simp [ArgsDenote] at hd
  | _, .cons _ _, [], _, _, _, hd => by simp [ArgsDenote] at hd
  | _, .cons (t := t) _ env, k :: ks, ws, o, j, hd => by
    have ih := slotsIn_kind wp env ks (ws.drop k.words) (o + k.bytes t) (j + 1) hd.2
    simp only [kindLocs, slotW, slotsIn_cons, slotWords, List.length_append, ih]
    cases k <;> cases wp j <;> simp [ParamKind.loc, Loc.toW, Loc.nw] <;> omega

/-- The entry frame holds the slot words `sw` from slot `FR` on, last word first, and zeros after them. -/
theorem entryFrame_slot (base : UInt64) (sw : List UInt64) (i : Nat) :
    Frame.ofList (base :: (List.replicate (FR - 1) 0 ++ sw.reverse)) (FR + i) = sw.reverse.getD i 0 := by
  simp only [Frame.ofList, List.getD_eq_getElem?_getD]
  rw [show FR + i = (FR - 1 + i) + 1 by simp [FR]; omega, List.getElem?_cons_succ,
    List.getElem?_append_right (by simp [FR]), List.length_replicate, Nat.add_sub_cancel_left]

/-- A frame that holds the slot words from slot `FR` on, last first, represents every environment
that the argument words denote: a word parameter in its slot as `SlotRel` reads it, and a
reference or slice in a slot by its address. -/
theorem fenvRel_kind (wp : Nat → Bool) (G : Frame) (bp : Nat) :
    ∀ {ps : List Ty} (env : Env ps) (ks : List ParamKind) (ws : List UInt64) (o j : Nat),
      ArgsDenote D M h env ks ws →
      (∀ i, i < (slotWords wp ks ws j).length → G (FR + i) = (slotWords wp ks ws j).reverse.getD i 0) →
      FEnvRel G env (slotW wp (kindLocs ps ks o) j) (kindSI bp ps ks ws o)
  | _, .nil, [], _, _, _, _, _ => rfl
  | _, .nil, _ :: _, _, _, _, hd, _ => by simp [ArgsDenote] at hd
  | _, .cons _ _, [], _, _, _, hd, _ => by simp [ArgsDenote] at hd
  | _, .cons (t := t) (varTypes := ts) v env, k :: ks, ws, o, j, hd, hG => by
    have hl := slotsIn_kind wp env ks (ws.drop k.words) (o + k.bytes t) (j + 1) hd.2
    have hsw : slotWords wp (k :: ks) ws j =
        (if wp j then [ws.headD 0] else []) ++ slotWords wp ks (ws.drop k.words) (j + 1) := rfl
    simp only [kindLocs, slotW, kindSI, FEnvRel, List.headD_cons, List.tail_cons]
    refine ⟨?_, fenvRel_kind wp G bp env ks _ _ _ hd.2 fun i hi => ?_⟩
    · -- a marked parameter's slot is the one after the later parameters' slots
      cases hj : wp j
      · cases k <;> simp [ParamKind.loc, SlotRel]
      · have hK : G (FR + slotsIn (slotW wp (kindLocs ts ks (o + k.bytes t)) (j + 1))) = ws.headD 0 := by
          rw [hl, hG _ (by simp [hsw, hj])]
          simp [hsw, hj]
        simp only [ite_true]
        cases k with
        | word =>
          rcases ws with _ | ⟨w, ws⟩
          · simp [ArgsDenote, ParamDenotes, ParamKind.words] at hd
          · exact (show ParamDenotes D M h t .word [w] v from hd.1).slotRel _ (Nat.le_add_right _ _) hK
        | ref m => exact ⟨Nat.le_add_right _ _, by simp [ParamKind.si, hK]⟩
        | slice m => exact ⟨Nat.le_add_right _ _, by simp [ParamKind.si, hK]⟩
    · have hi' : i < (slotWords wp (k :: ks) ws j).length := by simp [hsw]; omega
      rw [hG i hi', hsw, List.reverse_append, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by simpa using hi)]

/-- Memory represents every environment that the argument words denote, once the stub has placed
the parameters that are not in frame slots: a referent at its lent address, a word parameter in
the callee's region, and a reference's or slice's address in its pointer slot. -/
theorem menvRel_kind (wp : Nat → Bool) (bp : Nat) :
    ∀ {ps : List Ty} (env : Env ps) (ks : List ParamKind) (ws : List UInt64) (o j : Nat),
      ArgsDenote D M h env ks ws → StubPlaced h bp wp ps ks ws o j →
      MEnvRel h bp env (slotW wp (kindLocs ps ks o) j) (kindSI bp ps ks ws o)
  | _, .nil, _, _, _, _, _, _ => trivial
  | _, .cons _ _, [], _, _, _, hd, _ => by simp [ArgsDenote] at hd
  | _, .cons (t := t) v env, k :: ks, ws, o, j, hd, hs => by
    simp only [kindLocs, slotW, kindSI, MEnvRel]
    refine ⟨?_, ?_, menvRel_kind wp bp env ks _ _ _ hd.2 hs.2⟩
    all_goals
      cases k with
      | word =>
        rcases ws with _ | ⟨w, ws⟩
        · simp [ArgsDenote, ParamDenotes, ParamKind.words] at hd
        · have h1 : ParamDenotes D M h t .word [w] v := hd.1
          cases hj : wp j
          · first
            | exact fun _ => refDenotes_iff_varRel.1 (hs.1 hj v (by simpa using h1.2))
            | simp [ParamKind.loc, PtrOk]
          · first
            | exact fun hc => by
                simp [ParamKind.loc, Loc.toW, Loc.isSlot, Ty.wordTy_slotTy h1.1] at hc
            | simp [ParamKind.loc, Loc.toW, PtrOk]
      | ref m =>
        rcases ws with _ | ⟨a, ws⟩
        · simp [ArgsDenote, ParamDenotes, ParamKind.words] at hd
        · have h1 : ParamDenotes D M h t (.ref m) [a] v := hd.1
          cases hj : wp j
          · first
            | exact fun _ => (h1.ref_varRel (bp := bp) (o := o) (by simpa [ParamKind.Placed] using hs.1 hj)).1
            | exact (h1.ref_varRel (bp := bp) (o := o) (by simpa [ParamKind.Placed] using hs.1 hj)).2
          · first
            | exact fun _ => refDenotes_iff_varRel.1 h1.2.2
            | simp [ParamKind.loc, Loc.toW, PtrOk]
      | slice m =>
        rcases ws with _ | ⟨a, _ | ⟨n, ws⟩⟩
        · simp [ArgsDenote, ParamDenotes, ParamKind.words] at hd
        · simp [ArgsDenote, ParamDenotes, ParamKind.words] at hd
        · have h1 : ParamDenotes D M h t (.slice m) [a, n] v := hd.1
          cases hj : wp j
          · first
            | exact fun _ => (h1.slice_varRel (bp := bp) (o := o) (by simpa [ParamKind.Placed] using hs.1 hj)).1
            | exact (h1.slice_varRel (bp := bp) (o := o) (by simpa [ParamKind.Placed] using hs.1 hj)).2
          · first
            | exact fun _ => sliceDenotes_iff_varRel.1 h1.2.2
            | simp [ParamKind.loc, Loc.toW, PtrOk]

end Millipede.Comp.X64
