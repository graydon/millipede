module

public import Millipede.Compile.LowerSimBytes

/-!
# Paths into cells in the simulation of lower

A Core path names a part of a cell's value, and `selAddr` finds where that part's bytes lie
inside the cell's bytes. `Ty.encodeIn_sel` says that the two agree: when a value of a type has
bytes and `selAddr` accepts a list of field and element numbers, the value has a part at that
list, the part has the type `selAddr` gives, and the part's bytes are the window of the value's
bytes at the offset `selAddr` gives. `InBytes` is that relation between a part's bytes and the
whole's, and `InBytes.read` reads a part's bytes from memory that holds the whole.

`Inv.pathValue` puts these together for a path whose home `homeIn` finds: the Core state has a
value at the path, of the home's type, whose bytes memory holds at the home's address, which ends
below `2 ^ bits`.
-/

@[expose] public section

namespace Millipede.Lower.Sim

open Millipede.Core

/-! ## Windows of bytes -/

/-- The bytes `part` lie in the bytes `whole` from `offset`. -/
def InBytes (whole part : List UInt8) (offset : Nat) : Prop :=
  offset + part.length ≤ whole.length ∧ Layout.window whole offset part.length = part

/-- A list lies in itself at offset 0. -/
theorem InBytes.refl (bytes : List UInt8) : InBytes bytes bytes 0 :=
  ⟨by simp, by simp [Layout.window]⟩

/-- A list that the bytes from an offset start with lies there. -/
theorem InBytes.of_drop {whole part rest : List UInt8} {offset : Nat}
    (le : offset ≤ whole.length) (h : whole.drop offset = part ++ rest) :
    InBytes whole part offset := by
  have len := congrArg List.length h
  simp only [List.length_drop, List.length_append] at len
  exact ⟨by omega, by simp [Layout.window, h]⟩

/-- The bytes from where a part lies start with the part. -/
theorem InBytes.drop {whole part : List UInt8} {offset : Nat} (h : InBytes whole part offset) :
    whole.drop offset = part ++ whole.drop (offset + part.length) := by
  have take := h.2
  simp only [Layout.window] at take
  calc whole.drop offset
      = (whole.drop offset).take part.length ++ (whole.drop offset).drop part.length :=
        (List.take_append_drop _ _).symm
    _ = part ++ whole.drop (offset + part.length) := by rw [take, List.drop_drop]

/-- A part of a part lies in the whole at the sum of the offsets. -/
theorem InBytes.trans {whole mid part : List UInt8} {o₁ o₂ : Nat} (outer : InBytes whole mid o₁)
    (inner : InBytes mid part o₂) : InBytes whole part (o₁ + o₂) := by
  refine ⟨by have := outer.1; have := inner.1; omega, ?_⟩
  have split := outer.drop
  have inner' := inner.drop
  simp only [Layout.window]
  rw [← List.drop_drop, split, List.drop_append_of_le_length (by have := inner.1; omega), inner', List.append_assoc,
    List.take_left' rfl]

/-- Memory that holds the whole holds each part at its offset. -/
theorem InBytes.read {mem : Memory} {addr : Nat} {whole part : List UInt8} {offset : Nat}
    (h : InBytes whole part offset) (holds : mem.readBytes addr whole.length = whole) :
    mem.readBytes (addr + offset) part.length = part := by
  have split : whole.length = offset + (part.length + (whole.length - offset - part.length)) := by
    have := h.1; omega
  rw [split, readBytes_add, readBytes_add] at holds
  have len := readBytes_length mem addr offset
  have len' := readBytes_length mem (addr + offset) part.length
  have := h.2
  simp only [Layout.window] at this
  rw [← holds, List.drop_left' len, List.take_left' len'] at this
  exact this

/-! ## Parts of values -/

/-- The element `i` of an array value with bytes lies in its bytes at `i` times the element's
size, with the element's own bytes. -/
theorem elem_in {width : Width} {homeOf : Path → Option PathHome} {elem : Ty} :
    (elems : List Val) → (chunks : List (List UInt8)) →
    elems.mapM (Ty.encodeIn width homeOf elem) = some chunks →
    ∀ i, i < elems.length → ∃ e bytes, elems[i]? = some e ∧
      Ty.encodeIn width homeOf elem e = some bytes ∧
      InBytes chunks.flatten bytes (i * elem.size width)
  | [], _, _, i, lt => absurd lt (Nat.not_lt_zero i)
  | e :: es, chunks, h, i, lt => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨chunk, he, rest, hrest, rfl⟩ := h
    have clen := Ty.encodeIn_length width homeOf elem e chunk he
    cases i with
    | zero => exact ⟨e, chunk, rfl, he, InBytes.of_drop (rest := rest.flatten) (by simp) (by simp)⟩
    | succ i =>
      obtain ⟨e', bytes, get, enc, inner⟩ := elem_in es rest hrest i (by simpa using lt)
      refine ⟨e', bytes, by simpa using get, enc, ?_⟩
      have := (InBytes.of_drop (whole := chunk ++ rest.flatten) (offset := chunk.length)
        (rest := []) (by simp) (by simp)).trans inner
      simpa [clen, Nat.succ_mul, Nat.add_comm] using this

/-- Field `k` of a structure's fields with bytes from `offset` lies in those bytes at its field
offset less `offset`, with the field's own bytes. -/
theorem field_in {width : Width} {homeOf : Path → Option PathHome} :
    (fields : TyList) → ∀ (vs : List Val) (offset : Nat) (bytes : List UInt8) (k : Nat)
      (fty : Ty) (off : Nat),
    TyList.encodeFieldsIn width homeOf fields vs offset = some bytes → fields.get? k = some fty →
    (Layout.fieldOffsets (fields.shapes width) offset)[k]? = some off →
    offset ≤ off ∧ ∃ e here, vs[k]? = some e ∧ Ty.encodeIn width homeOf fty e = some here ∧
      InBytes bytes here (off - offset)
  | .nil, _, _, _, _, _, _, _, hget, _ => by simp [TyList.get?] at hget
  | .cons t ts, [], _, _, _, _, _, h, _, _ => by simp [TyList.encodeFieldsIn] at h
  | .cons t ts, v :: rest, offset, bytes, k, fty, off, h, hget, hoff => by
    simp only [TyList.encodeFieldsIn] at h
    split at h
    · next here later hhere hlater =>
      simp only [Option.some.injEq] at h
      subst h
      have hstart := Layout.roundUp_ge offset (t.align width) (Ty.align_pos width t)
      have hlen := Ty.encodeIn_length width homeOf t v here hhere
      cases k with
      | zero =>
        simp only [TyList.get?, Option.some.injEq] at hget
        subst hget
        simp only [TyList.shapes, Layout.fieldOffsets, List.getElem?_cons_zero,
          Option.some.injEq] at hoff
        subst hoff
        refine ⟨hstart, v, here, rfl, hhere, InBytes.of_drop (rest := later) (by simp) ?_⟩
        rw [List.append_assoc, List.drop_left' (by simp)]
      | succ k =>
        simp only [TyList.get?] at hget
        simp only [TyList.shapes, Layout.fieldOffsets, List.getElem?_cons_succ] at hoff
        obtain ⟨le, e, inner, get, enc, within⟩ :=
          field_in ts rest _ later k fty off hlater hget hoff
        simp only [Ty.size, Ty.align] at *
        refine ⟨by omega, e, inner, by simpa using get, enc, ?_⟩
        have outer : InBytes (Layout.zeros (Layout.roundUp offset (t.shape width).align - offset) ++
            here ++ later) later
            (Layout.roundUp offset (t.shape width).align - offset + (t.shape width).size) :=
          InBytes.of_drop (rest := []) (by simp [hlen]) (by
            rw [List.drop_left' (by simp [hlen])]; simp)
        have := outer.trans within
        rwa [show Layout.roundUp offset (t.shape width).align - offset + (t.shape width).size +
          (off - (Layout.roundUp offset (t.shape width).align + (t.shape width).size)) =
          off - offset by omega] at this
    · simp at h

/-- A value of a type with bytes has a part at every list of field and element numbers that
`selAddr` accepts: the part has the type `selAddr` gives, and its bytes lie in the value's bytes
at the offset of the address `selAddr` gives from the value's address. The proof follows the list,
one field or element at a time, with `field_in` and `elem_in`. -/
theorem Ty.encodeIn_sel {width : Width} {homeOf : Path → Option PathHome} :
    (sel : List Nat) → ∀ (ty : Ty) (v : Val) (bytes : List UInt8) (addr : Nat) (found : Nat × Ty),
    Ty.encodeIn width homeOf ty v = some bytes → selAddr width ty addr sel = some found →
    addr ≤ found.1 ∧ ∃ part partBytes, v.get sel = some part ∧
      Ty.encodeIn width homeOf found.2 part = some partBytes ∧
      InBytes bytes partBytes (found.1 - addr)
  | [], ty, v, bytes, addr, found, enc, h => by
    simp only [selAddr, Option.some.injEq] at h
    subst h
    exact ⟨Nat.le_refl _, v, bytes, rfl, enc, by simpa using InBytes.refl bytes⟩
  | k :: rest, ty, v, bytes, addr, found, enc, h => by
    cases ty with
    | struct fields name =>
      simp only [selAddr] at h
      split at h
      · next fty off hget hoff =>
        cases v with
        | agg elems =>
          simp only [Ty.encodeIn, Option.map_eq_some_iff] at enc
          obtain ⟨inner, hinner, rfl⟩ := enc
          obtain ⟨-, e, here, get, ehere, within⟩ :=
            field_in fields elems 0 inner k fty off hinner hget hoff
          obtain ⟨le, part, partBytes, pget, penc, pin⟩ :=
            Ty.encodeIn_sel rest fty e here (addr + off) found ehere h
          refine ⟨by omega, part, partBytes, ?_, penc, ?_⟩
          · simp only [Val.get, get]; exact pget
          · have whole : InBytes (inner ++ Layout.zeros
                ((Layout.structShape (fields.shapes width)).size - inner.length)) inner 0 :=
              InBytes.of_drop (rest := Layout.zeros
                ((Layout.structShape (fields.shapes width)).size - inner.length)) (by simp)
                (by simp)
            have := (whole.trans within).trans pin
            rwa [show 0 + (off - 0) + (found.1 - (addr + off)) = found.1 - addr by omega] at this
        | _ => simp [Ty.encodeIn] at enc
      · simp at h
    | arr elem len =>
      simp only [selAddr] at h
      split at h
      · next lt =>
        cases v with
        | agg elems =>
          simp only [Ty.encodeIn] at enc
          split at enc
          · next same =>
            simp only [Option.map_eq_some_iff] at enc
            obtain ⟨chunks, hchunks, rfl⟩ := enc
            obtain ⟨e, here, get, ehere, within⟩ := elem_in elems chunks hchunks k (by omega)
            obtain ⟨le, part, partBytes, pget, penc, pin⟩ :=
              Ty.encodeIn_sel rest elem e here (addr + k * elem.size width) found ehere h
            refine ⟨by omega, part, partBytes, ?_, penc, ?_⟩
            · simp only [Val.get, get]; exact pget
            · have := within.trans pin
              rwa [show k * elem.size width + (found.1 - (addr + k * elem.size width)) =
                found.1 - addr by omega] at this
          · simp at enc
        | _ => simp [Ty.encodeIn] at enc
      · simp at h
    | _ => simp [selAddr] at h

/-! ## Paths in a state -/

/-- The cell at a level of the store is the cell at the matching index, innermost first. -/
theorem cellAt_index {cells : List Cell} {level : Nat} {cell : Cell}
    (h : cellAt cells level = some cell) :
    level < cells.length ∧ cells[cells.length - 1 - level]? = some cell := by
  unfold cellAt at h
  split at h
  · exact ⟨by assumption, h⟩
  · simp at h

/-- The value of the cell at a level of a state is the value at the matching index. -/
theorem State.cellAt_index {st : Core.State} {level : Nat} (lt : level < st.cells.length) :
    st.cellAt level = st.cells[st.cells.length - 1 - level]? := by
  simp [State.cellAt, lt]

/-- A path whose home `homeIn` finds has a value in a state that `Inv` relates, of the home's
type, whose bytes memory holds at the home's address, and the home's bytes end below
`2 ^ bits`. The value is the part of the root cell's value at the path's selectors, which
`Ty.encodeIn_sel` finds in the cell's bytes. -/
theorem Inv.pathValue {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {st : Core.State} {fst : Flat.State width.bits} (inv : Inv run scope alloc st fst)
    {path : Path} {home : PathHome} (h : homeIn run scope path = some home) :
    home.addr + home.ty.size width ≤ 2 ^ width.bits ∧ ∃ v, st.get path = some v ∧
      Holds width (homeIn run scope) fst ⟨home.ty, .mem home.addr, home.writable⟩ v := by
  unfold homeIn pathHome at h
  split at h
  · next ty addr writable hcell =>
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨found, hsel, rfl⟩ := h
    obtain ⟨lt, hidx⟩ := cellAt_index hcell
    have len := inv.cells.1
    obtain ⟨v₀, hv₀⟩ : ∃ v₀, st.cells[st.cells.length - 1 - path.root]? = some v₀ :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have holds := inv.cells.2 _ _ _ (by rw [len]; exact hidx) hv₀
    simp only [Holds] at holds
    obtain ⟨bytes, enc, read⟩ := holds
    obtain ⟨le, part, partBytes, get, penc, within⟩ :=
      Ty.encodeIn_sel path.sel ty v₀ bytes addr found enc hsel
    have span := (inv.spans _ (List.mem_of_getElem? hidx) ⟨addr, ty.size width, writable⟩
      (by simp [Cell.span])).1
    have blen := Ty.encodeIn_length width _ ty v₀ bytes enc
    have plen := Ty.encodeIn_length width _ found.2 part partBytes penc
    refine ⟨show found.1 + found.2.size width ≤ _ by have := within.1; simp only at span; omega,
      part, ?_, partBytes, penc, ?_⟩
    · simp only [State.get, State.cellAt_index (show path.root < st.cells.length by omega), hv₀,
        get]
    · have := within.read read
      rwa [show addr + (found.1 - addr) = found.1 by omega] at this
  · simp at h

end Millipede.Lower.Sim
