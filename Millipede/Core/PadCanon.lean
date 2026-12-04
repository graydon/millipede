module

public import Millipede.Core.Data

@[expose] public section

/-!
# Canonical padding

A value's padding bytes are the bytes of its shape that no scalar of the value occupies. The
representation relation `Data.repr` leaves them free, so two runs that store the same value may
leave different padding bytes, and a function that writes a padded struct into memory its caller
lends has no single outcome. `Shape.canonBytes` sets every padding byte to zero and keeps every
other byte.

`PadCanon.canon` says that the canonical bytes of any representation of a value of a built type
are the value's encoding, and `PadCanon.repr` that they still represent the value. A function that
ends by zeroing the padding of each value it leaves in lent memory therefore leaves the encoding of
its Core result there, which the Core result fixes.

Theorem map: `Fields.canonFields_eq` walks a struct's fields, `Variants.encodeAt_of_reprAt` finds
the variant that both the representation and the encoding select, and `Shape.canonVariant_eq`
reads that variant's payload; `PadCanon.canon` combines them by induction on `Ty.Built`, and
`PadCanon.repr` follows from it. `PadCanon.zero`, which `Fields.zeroFields_eq` feeds, says the same of
zeroing the bytes that `Shape.padBits` flags, which is what compiled code does.
-/

namespace Millipede

/-- `canonVariant i` takes the canonical bytes of the payload of variant `i`. -/
theorem Shape.canonVariant_eq : ∀ (i : Nat) (vs : List Shape) (bs : List UInt8) (h : i < vs.length),
    Shape.canonVariant i vs bs = Shape.canonBytes vs[i] (bs.take vs[i].size)
  | _, [], _, h => absurd h (by simp)
  | 0, s :: _, bs, _ => by simp [Shape.canonVariant]
  | i + 1, _ :: ss, bs, h => by
    simp only [Shape.canonVariant, List.getElem_cons_succ]
    exact Shape.canonVariant_eq i ss bs (by simpa using h)

/-- When each field type's canonical bytes of a representation are its encoding, the canonical
bytes of the fields of a struct value laid out from `off` are their encoding from `off`. -/
theorem Fields.canonFields_eq {S : Type} (fs : List (Field S)) (s : S) (bs : List UInt8)
    (ih : ∀ f ∈ fs, ∀ (x : f.T) (cs : List UInt8), Data.reprBytes x cs →
      Shape.canonBytes f.shape cs = Data.encodeBytes x) :
    ∀ off, Fields.reprAt off fs s bs →
      Shape.canonFields off (Fields.shapes fs) bs = Fields.encodeFrom off fs s := by
  induction fs with
  | nil => intro off _; simp [Shape.canonFields, Fields.encodeFrom]
  | cons f fs ihf =>
    intro off h
    simp only [Fields.shapes_cons, Shape.canonFields, Fields.encodeFrom]
    rw [ih f (List.mem_cons_self ..) _ _ h.1,
      ihf (fun g hg => ih g (List.mem_cons_of_mem _ hg)) _ h.2]

/-- The variant that a representation of a sum value selects is the one its encoding selects:
some variant `k` matches, the bytes hold tag `i + k` and that variant's payload, and the encoding
is the sum's bytes for that tag and the payload's encoding. -/
theorem Variants.encodeAt_of_reprAt {S : Type} (sh : List Shape) (i : Nat) (vs : List (Variant S))
    (s : S) (bs : List UInt8) (h : Variants.reprAt sh i vs s bs) :
    ∃ k, ∃ hk : k < vs.length, ∃ p, (vs[k]).proj s = some p ∧
      sumRepr sh (i + k) (vs[k]).shape.size (Data.reprBytes p) bs ∧
      Variants.encodeAt sh i vs s = sumBytes sh (i + k) (Data.encodeBytes p) := by
  induction vs generalizing i with
  | nil => cases h
  | cons v vs ih =>
    simp only [Variants.reprAt] at h
    split at h
    · next p hp => exact ⟨0, by simp, p, hp, by simpa using h, by simp [Variants.encodeAt, hp]⟩
    · next hp =>
      obtain ⟨k, hk, p, hpk, hr, he⟩ := ih _ h
      refine ⟨k + 1, by simp; omega, p, hpk, ?_, ?_⟩
      · rw [show i + (k + 1) = i + 1 + k by omega]; exact hr
      · simp only [Variants.encodeAt, hp]; rw [he, show i + (k + 1) = i + 1 + k by omega]

/-- The canonical bytes of every representation of a value of a built type are the value's
encoding, so zeroing the padding of the bytes that represent a value gives the same bytes whatever
the padding held. The proof is by induction on how the type is built: a canonical type's only
representation is its encoding, which the canonical bytes keep; a struct's fields and an array's
elements are taken one by one; and a sum's tag bytes name the variant whose payload follows. -/
theorem PadCanon.canon {t : Ty} (hb : t.Built) : ∀ (x : t.carrier) (bs : List UInt8),
    Data.reprBytes x bs → Shape.canonBytes t.data.shape bs = Data.encodeBytes x := by
  induction hb with
  | canonical t hc fix _ => intro x bs h; haveI := hc; rw [Data.reprBytes_canon h]; exact fix x
  | struct fs _ ih =>
    -- the fields' canonical bytes are their encoding, and the tail padding is zero on both sides
    intro x bs ⟨_, hr⟩
    have hf := Fields.canonFields_eq fs x bs (fun f hf => ih f hf) 0 hr
    have hl := Fields.encodeFrom_length 0 fs x
    show Shape.canonBytes (.prod (Fields.shapes fs)) bs = Fields.encodeFrom 0 fs x ++ _
    simp only [Shape.canonBytes, hf]
    congr 2; omega
  | sum vs cover few _ ih =>
    -- the tag bytes are the selected variant's index, whose payload is canonical by induction
    intro x bs ⟨_, hr⟩
    obtain ⟨k, hk, p, _, ⟨htag, hpay⟩, he⟩ := Variants.encodeAt_of_reprAt _ 0 vs x bs hr
    simp only [Nat.zero_add] at htag he
    show Shape.canonBytes (.sum (Variants.shapes vs)) bs = Variants.encodeAt _ 0 vs x
    have hkt : natOfBytes (slice bs 0 (Shape.tagBytes (Variants.shapes vs))) = k := by
      rw [htag, natOfBytes_natBytes]
      apply Nat.mod_eq_of_lt
      have := tagWidth_fits vs.length k hk few
      simp only [Width.bits] at this
      simp only [Shape.tagBytes, Variants.length_shapes]
      rw [show (256 : Nat) = 2 ^ 8 by rfl, ← Nat.pow_mul]; exact this
    have hpk : Shape.canonVariant k (Variants.shapes vs) (bs.drop (Shape.payloadOffset (Variants.shapes vs))) =
        Data.encodeBytes p := by
      rw [Shape.canonVariant_eq k _ _ (by simpa using hk)]
      simp only [Variants.shapes, List.getElem_map]
      exact ih _ (List.getElem_mem hk) p _ hpay
    simp only [Shape.canonBytes, hkt, hpk, he, sumBytes]; rw [htag]
  | arr t n _ ih =>
    -- each element's canonical bytes are its encoding
    intro x bs ⟨_, hr⟩
    show (List.range n).flatMap (fun i => Shape.canonBytes t.data.shape
      (slice bs (i * t.data.shape.size) t.data.shape.size)) = x.toList.flatMap Data.encodeBytes
    simp only [List.flatMap_def]
    congr 1
    apply List.ext_getElem (by simp)
    intro i h1 _
    simp only [List.getElem_map, List.getElem_range, Vector.getElem_toList]
    exact ih _ _ (hr i (by simpa using h1))

/-- The canonical bytes of a representation of a value of a built type still represent the value,
so stores of zero into padding keep the memory relation of the lowering. It follows from
`PadCanon.canon`, because the encoding represents the value. -/
theorem PadCanon.repr {t : Ty} (hb : t.Built) (x : t.carrier) (bs : List UInt8)
    (h : Data.reprBytes x bs) : Data.reprBytes x (Shape.canonBytes t.data.shape bs) := by
  rw [PadCanon.canon hb x bs h]; exact Data.reprBytes_encode x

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
with its padding flagged, and a sum or array at fixed offsets has no padding and so is canonical. -/
theorem PadCanon.zero {t : Ty} (hb : t.Built) : t.data.shape.padStatic = true →
    ∀ (x : t.carrier) (bs : List UInt8), Data.reprBytes x bs →
      zeroFlagged (Shape.padBits t.data.shape) bs = Data.encodeBytes x := by
  induction hb with
  | canonical t hc _ nopad =>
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

end Millipede
