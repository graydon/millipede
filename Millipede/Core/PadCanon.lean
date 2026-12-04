module

public import Millipede.Core.Data

@[expose] public section

/-!
# Canonical padding

A value's padding bytes are the bytes of its shape that no scalar of the value occupies. The
representation relation `Data.repr` leaves them free, so two runs that store the same value may
leave different padding bytes, and a function that writes a padded struct into memory its caller
lends has no single outcome. Compiled code therefore stores zero into each byte that
`Shape.padBits` flags as padding, at offsets that the shape fixes.

`PadCanon.zero` says that zeroing those bytes of any representation of a value of a built type
whose padding lies at fixed offsets gives the value's encoding, so a function that ends with these
stores leaves the encoding of its Core result in lent memory. `Fields.zeroFields_eq` walks a
struct's fields for it, and `PadCanon.zero_of_canonical` covers a type without padding.
-/

namespace Millipede

/-- Fields laid out from `off` whose types zero to their encoding: zeroing the bytes of a
representation from `off` to the end of the last field by the fields' padding flags gives the
fields' encoding from `off`. Each field's leading padding is all flags, and its own bytes zero to
its encoding. -/
theorem Fields.zeroFields_eq {S : Type} (fs : List (Field S)) (s : S) (bs : List UInt8)
    (ih : ∀ f ∈ fs, f.shape.padStatic = true → ∀ (x : f.T) (cs : List UInt8), Data.reprBytes x cs →
      zeroFlagged (Shape.padBits f.shape) cs = Data.encodeBytes x) :
    ∀ off, Shape.padStaticL (Fields.shapes fs) = true → Fields.reprAt off fs s bs →
      Shape.prodEnd off (Fields.shapes fs) ≤ bs.length →
      zeroFlagged (Shape.padBitsFields off (Fields.shapes fs))
          ((bs.drop off).take (Shape.prodEnd off (Fields.shapes fs) - off)) =
        Fields.encodeFrom off fs s := by
  induction fs with
  | nil => intro off _ _ _; simp [Shape.padBitsFields, Fields.encodeFrom, Shape.prodEnd]
  | cons f fs ihf =>
    intro off hst h hl
    simp only [Fields.shapes_cons, Shape.padStaticL, Bool.and_eq_true] at hst
    -- the field starts at `a`, ends at `e`, and the fields after it end at `E`
    have ha := le_alignUp off f.shape.align f.shape.align_pos
    have hn := Shape.padBits_length f.shape
    have hE := Shape.padBitsFields_length (alignUp off f.shape.align + f.shape.size) (Fields.shapes fs)
    simp only [Fields.shapes_cons, Shape.padBitsFields, Shape.prodEnd, Fields.encodeFrom,
      List.append_assoc] at hl ⊢
    generalize hEq : Shape.prodEnd (alignUp off f.shape.align + f.shape.size) (Fields.shapes fs) = E at hl hE
    rw [zeroFlagged_append, zeroFlagged_append, List.length_replicate, hn,
      zeroFlagged_true _ _ (fun b hb => (List.eq_of_mem_replicate hb)) (by simp; omega),
      ← ih f List.mem_cons_self hst.1 _ _ h.1,
      ← hEq, ← ihf (fun g hg => ih g (List.mem_cons_of_mem _ hg)) _ hst.2 h.2 (by omega), hEq]
    simp only [List.length_take, List.length_drop, slice, List.take_take, List.drop_take,
      List.drop_drop]
    have e1 : min (min (alignUp off f.shape.align - off) (E - off)) (bs.length - off) =
        alignUp off f.shape.align - off := by omega
    have e2 : min f.shape.size (E - off - (alignUp off f.shape.align - off)) = f.shape.size := by omega
    have e3 : off + (alignUp off f.shape.align - off) = alignUp off f.shape.align := by omega
    have e4 : E - off - (alignUp off f.shape.align - off) - f.shape.size =
        E - (alignUp off f.shape.align + f.shape.size) := by omega
    rw [e1, e2, e3, e4]

/-- A canonical type whose shape flags no byte zeroes its one representation to itself, its
encoding. -/
theorem PadCanon.zero_of_canonical {t : Ty} (hc : Data.Canonical t.carrier)
    (nopad : ∀ b ∈ Shape.padBits t.data.shape, b = false) (x : t.carrier) (bs : List UInt8)
    (h : Data.reprBytes x bs) : zeroFlagged (Shape.padBits t.data.shape) bs = Data.encodeBytes x := by
  rw [zeroFlagged_false _ _ nopad, Data.reprBytes_canon h]

/-- Zeroing the bytes that `Shape.padBits` flags in any representation of a value of a built type
whose padding lies at fixed offsets gives the value's encoding, so stores of zero at those offsets
leave the encoding whatever the padding held. The proof is by induction on how the type is built:
a canonical leaf flags no byte and has one representation, a struct's fields are taken one by one
with its padding flagged, a sum or array at fixed offsets has no padding and so is canonical, and
slots never have their padding at fixed offsets. -/
theorem PadCanon.zero {t : Ty} (hb : t.Built) : t.data.shape.padStatic = true →
    ∀ (x : t.carrier) (bs : List UInt8), Data.reprBytes x bs →
      zeroFlagged (Shape.padBits t.data.shape) bs = Data.encodeBytes x := by
  induction hb with
  | canonical t hc nopad =>
    intro _; exact PadCanon.zero_of_canonical hc nopad
  | struct fs hf ih =>
    -- the fields zero to their encoding, and the tail padding is all flags
    intro hst x bs ⟨hlen, hr⟩
    have hl := Shape.padBitsFields_length 0 (Fields.shapes fs)
    have hel := Fields.encodeFrom_length 0 fs x
    have hsz : Shape.prodEnd 0 (Fields.shapes fs) ≤ (Shape.prod (Fields.shapes fs)).size :=
      le_alignUp (Shape.prodEnd 0 (Fields.shapes fs)) _ (Shape.alignMax_pos (Fields.shapes fs))
    have hlen' : bs.length = (Shape.prod (Fields.shapes fs)).size := hlen
    have hf' := Fields.zeroFields_eq fs x bs (fun f hf hs => ih f hf hs) 0 hst hr (by omega)
    show zeroFlagged (Shape.padBits (.prod (Fields.shapes fs))) bs = Fields.encodeFrom 0 fs x ++ _
    simp only [Shape.padBits]
    rw [zeroFlagged_append, zeroFlagged_true _ _ (fun b hb => List.eq_of_mem_replicate hb) (by simp; omega)]
    simp only [List.drop_zero, Nat.add_zero, Nat.sub_zero] at hf' hl
    rw [hl, hf', List.length_drop, hlen']
  | sum vs cover few hv _ =>
    -- a sum at fixed offsets has no padding, so it is canonical and flags no byte
    intro hst
    exact PadCanon.zero_of_canonical (Ty.Built.canonical_of_padFree (Ty.Built.sum vs cover few hv) hst)
      fun b hb => List.eq_of_mem_replicate (by simpa [Shape.padBits] using hb)
  | arr t n ht _ =>
    intro hst
    exact PadCanon.zero_of_canonical (Ty.Built.canonical_of_padFree (Ty.Built.arr t n ht) hst)
      fun b hb => List.eq_of_mem_replicate (by simpa [Shape.padBits] using hb)
  | slots _ _ _ _ => intro hst; exact absurd hst Bool.false_ne_true
  | same d d' _ hs hr he ih =>
    intro hst x bs h
    show zeroFlagged (Shape.padBits d.shape) bs = @Data.encodeBytes _ d x
    rw [hs, he]; exact ih (by simpa [hs] using hst) x bs ((hr x bs).1 h)

end Millipede
