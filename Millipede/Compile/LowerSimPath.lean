module

import Millipede.Compile.LowerSimBytes
public import Millipede.Compile.LowerSimLayout

/-!
# Paths into cells in the simulation of lower

A Core path names a part of a cell's value, and `selAddr` finds where that part's bytes lie
inside the cell's bytes: a field or an element is a run of the value's bytes at the part's
offset, and replacing the part replaces just those bytes, along a whole path by
`Ty.encodeIn_set`.
`Inv.pathValue` puts this together for a path whose home `homeIn` finds: the Core state has a
value at the path, of the home's type, whose bytes memory holds at the home's address, which ends
below `2 ^ bits`.
-/

namespace Millipede.Lower.Sim

open Millipede.Core

/-- A value part together with its encoded bytes and surrounding prefix and suffix bytes. This is
data. -/
public structure ByteSlice where
  /-- the selected sub-value -/
  part : Val
  /-- the encoded bytes of the selected sub-value -/
  partBytes : List UInt8
  /-- the encoded bytes preceding the part -/
  pre : List UInt8
  /-- the encoded bytes following the part -/
  post : List UInt8

/-- Proof that `slice` locates element `slice.part` at index `idx` inside `chunks.flatten` and
supports in-place replacement. This is proof-only evidence. -/
private structure ChunkSplit (f : Val → Option (List UInt8)) (size : Nat) (xs : List Val)
    (chunks : List (List UInt8)) (idx : Nat) (slice : ByteSlice) : Prop where
  /-- `slice.part` is element `idx` of `xs` -/
  elemAt : xs[idx]? = some slice.part
  /-- `f` encodes `slice.part` to `slice.partBytes` -/
  enc : f slice.part = some slice.partBytes
  /-- `chunks.flatten` splits into `pre ++ partBytes ++ post` -/
  flatEq : chunks.flatten = slice.pre ++ slice.partBytes ++ slice.post
  /-- `pre` holds `idx` chunks of length `size` -/
  preLen : slice.pre.length = idx * size
  /-- replacing element `idx` replaces only `slice.partBytes` -/
  replace :
    ∀ x' chunk',
      f x' = some chunk' →
        ((xs.set idx x').mapM f).map List.flatten = some (slice.pre ++ chunk' ++ slice.post)

/-- Element `i`'s chunk follows `i` chunks, and replacing the element replaces just its chunk. -/
private theorem mapM_flatten_at {f : Val → Option (List UInt8)} {size : Nat}
    (each : ∀ x chunk, f x = some chunk → chunk.length = size) :
    ∀ (xs : List Val) (chunks : List (List UInt8)),
      xs.mapM f = some chunks →
        ∀ i, i < xs.length → ∃ slice : ByteSlice, ChunkSplit f size xs chunks i slice
  | [], _, _, _, lt => by simp at lt
  | y :: ys, chunks, h, i, lt => by
    rw [List.mapM_cons] at h
    obtain ⟨c, hc, hMapTail⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨rest, hrest, hEq⟩ := Option.bind_eq_some_iff.1 hMapTail
    cases hEq
    rcases i with _ | i
    · exact
        ⟨⟨y, c, [], rest.flatten⟩,
          ⟨rfl, hc, by simp, by simp, fun x' chunk' h' => by simp [List.mapM_cons, hrest, h']⟩⟩
    obtain ⟨slice, hSlice⟩ := mapM_flatten_at each ys rest hrest i (Nat.lt_of_succ_lt_succ lt)
    refine
      ⟨⟨slice.part, slice.partBytes, c ++ slice.pre, slice.post⟩,
        ⟨hSlice.elemAt, hSlice.enc, by simp [hSlice.flatEq], by
          simp [hSlice.preLen, each y c hc, Nat.succ_mul, Nat.add_comm], fun x' chunk' h' => ?_⟩⟩
    obtain ⟨chunks', h'', flat⟩ := Option.map_eq_some_iff.1 (hSlice.replace x' chunk' h')
    simp [List.set_cons_succ, List.mapM_cons, hc, h'', ← flat]

section

variable {width : Width} {homeOf : Path → Option PathHome}

/-- Proof that `slice` locates field `k` of `fields` inside `bytes` starting at `offset` and
supports in-place replacement. This is proof-only evidence. -/
private structure FieldSlice (width : Width) (homeOf : Path → Option PathHome) (fields : TyList)
    (vs : List Val) (offset : Nat) (bytes : List UInt8) (k : Nat) (fty : Ty) (off : Nat)
    (slice : ByteSlice) : Prop where
  /-- `slice.part` is the `k`-th field value -/
  elemAt : vs[k]? = some slice.part
  /-- `slice.partBytes` encodes `slice.part` at `fty` -/
  enc : Ty.encodeIn width homeOf fty slice.part = some slice.partBytes
  /-- `bytes` splits into `pre ++ partBytes ++ post` -/
  bytesEq : bytes = slice.pre ++ slice.partBytes ++ slice.post
  /-- `slice.pre` ends at offset `off` -/
  offEq : offset + slice.pre.length = off
  /-- replacing field `k` replaces only `slice.partBytes` -/
  replace :
    ∀ e' eb',
      Ty.encodeIn width homeOf fty e' = some eb' →
        TyList.encodeFieldsIn width homeOf fields (vs.set k e') offset =
          some (slice.pre ++ eb' ++ slice.post)

/-- A field of fields laid out from `offset` lies at its offset, and replacing it replaces it. -/
private theorem encodeFieldsIn_at :
    ∀ (fields : TyList) (vs : List Val) (offset : Nat) (bytes : List UInt8),
      TyList.encodeFieldsIn width homeOf fields vs offset = some bytes →
        ∀ k fty off,
          fields.get? k = some fty →
            (Layout.fieldOffsets (fields.shapes width) offset)[k]? = some off →
            ∃ slice : ByteSlice, FieldSlice width homeOf fields vs offset bytes k fty off slice
  | .nil, _, _, _, _, k, _, _, hk, _ => by simp [TyList.get?] at hk
  | .cons t ts, [], _, _, h, _, _, _, _, _ => by simp [TyList.encodeFieldsIn] at h
  | .cons t ts, v :: rest, offset, bytes, h, k, fty, off, hk, hoff => by
    simp only [TyList.encodeFieldsIn] at h
    split at h <;> cases h
    next here later hhere
      hlater =>
      have hstart := Layout.roundUp_ge offset (t.align width) (Ty.align_pos width t)
      simp only [TyList.shapes, Layout.fieldOffsets] at hoff
      rcases k with _ | k
      · cases hk
        obtain rfl : Layout.roundUp offset (t.align width) = off := by simpa using hoff
        refine
          ⟨⟨v, here, Layout.zeros (Layout.roundUp offset (t.align width) - offset), later⟩,
            ⟨rfl, hhere, by simp, ?_, fun _ _ h' => by simp [TyList.encodeFieldsIn, h', hlater]⟩⟩
        simp
        omega
      · obtain ⟨slice, hSlice⟩ :=
          encodeFieldsIn_at ts rest _ later hlater k fty off hk (by simpa using hoff)
        have hPreLen := hSlice.offEq
        refine
          ⟨⟨slice.part, slice.partBytes,
              Layout.zeros (Layout.roundUp offset (t.align width) - offset) ++ here ++ slice.pre,
              slice.post⟩,
            ⟨by simpa using hSlice.elemAt, hSlice.enc, by simp [hSlice.bytesEq], ?_,
              fun e' eb' h' => by simp [TyList.encodeFieldsIn, hhere, hSlice.replace e' eb' h']⟩⟩
        simp [Ty.encodeIn_length width homeOf t v here hhere]
        omega

/-- Proof that `slice` locates the part of `v` selected by `sel` inside `bytes` at `addr` and
supports in-place replacement. This is proof-only evidence. -/
public structure PathSlice (width : Width) (homeOf : Path → Option PathHome) (sel : List Nat)
    (ty : Ty) (v : Val) (bytes : List UInt8) (addr : Nat) (found : Nat × Ty) (slice : ByteSlice) :
    Prop where
  /-- `v.get sel` returns `slice.part` -/
  getEq : v.get sel = some slice.part
  /-- `slice.partBytes` encodes `slice.part` at `found.2` -/
  enc : Ty.encodeIn width homeOf found.2 slice.part = some slice.partBytes
  /-- `bytes` splits into `pre ++ partBytes ++ post` -/
  bytesEq : bytes = slice.pre ++ slice.partBytes ++ slice.post
  /-- `slice.pre` ends at `found.1` -/
  addrEq : addr + slice.pre.length = found.1
  /-- replacing the part at `sel` replaces only `slice.partBytes` -/
  replace :
    ∀ v' bytes',
      Ty.encodeIn width homeOf found.2 v' = some bytes' →
        ∃ new,
          v.set sel v' = some new ∧
            Ty.encodeIn width homeOf ty new = some (slice.pre ++ bytes' ++ slice.post)

/-- Composes a one-step `Val.set` with a deeper `Val.set` on the selected child value. -/
private theorem val_set_cons {v elem elem' v' new : Val} {k : Nat} {rest : List Nat}
    (hGet : v.get [k] = some elem) (hInner : elem.set rest v' = some elem')
    (hOuter : v.set [k] elem' = some new) : v.set (k :: rest) v' = some new := by
  cases v with
  | agg elems =>
    simp only [Val.get, Val.set] at hGet hOuter ⊢
    cases hk : elems[k]? with
    | none => simp [hk] at hGet
    | some e =>
      simp only [hk] at hGet hOuter ⊢
      cases hGet
      simp only [hInner]
      exact hOuter
  | _ => simp [Val.get] at hGet

/-- The part of a value that `partAt` selects, a field or an element, forms a one-step `PathSlice`
starting at `addr`. -/
private theorem encodeIn_part {ty fty : Ty} {v : Val} {bytes : List UInt8} {addr k off : Nat}
    (enc : Ty.encodeIn width homeOf ty v = some bytes) (h : partAt width ty k = some (off, fty)) :
    ∃ slice : ByteSlice, PathSlice width homeOf [k] ty v bytes addr (addr + off, fty) slice := by
  cases ty <;> simp only [partAt, reduceCtorEq] at h <;> cases v <;>
    simp only [Ty.encodeIn, reduceCtorEq, Option.map_eq_some_iff] at enc
  · rename_i elem len elems
    split at h <;> cases h
    split at enc <;> try cases enc
    next lt same =>
      obtain ⟨chunks, hchunks, rfl⟩ := Option.map_eq_some_iff.1 enc
      obtain ⟨slice, hSlice⟩ :=
        mapM_flatten_at (Ty.encodeIn_length width homeOf fty) elems chunks hchunks k (by omega)
      refine
        ⟨slice,
          ⟨by simp [Val.get, hSlice.elemAt], hSlice.enc, hSlice.flatEq, by simp [hSlice.preLen],
            fun v' bytes' h' =>
            ⟨.agg (elems.set k v'), by simp [Val.set, hSlice.elemAt], by
              simpa [Ty.encodeIn, same] using hSlice.replace v' bytes' h'⟩⟩⟩
  · rename_i fields _ elems
    split at h <;> cases h
    rename_i hoff hk
    obtain ⟨inner, hinner, rfl⟩ := enc
    obtain ⟨slice, hSlice⟩ := encodeFieldsIn_at fields elems 0 inner hinner k fty off hk hoff
    refine
      ⟨⟨slice.part, slice.partBytes, slice.pre,
          slice.post ++
            Layout.zeros ((Layout.structShape (fields.shapes width)).size - inner.length)⟩,
        ⟨by simp [Val.get, hSlice.elemAt], hSlice.enc, by simp [hSlice.bytesEq], by
          dsimp only
          have := hSlice.offEq
          omega, fun v' bytes' h' => ⟨.agg (elems.set k v'), by simp [Val.set, hSlice.elemAt], ?_⟩⟩⟩
    simp [Ty.encodeIn, hSlice.replace v' bytes' h', hSlice.bytesEq,
      Ty.encodeIn_length width homeOf fty _ _ h',
      Ty.encodeIn_length width homeOf fty _ _ hSlice.enc]

/-- A value's part at a path `selAddr` accepts lies at its address, and is replaced in place. -/
public theorem Ty.encodeIn_set :
    (sel : List Nat) →
      ∀ (ty : Ty) (v : Val) (bytes : List UInt8) (addr : Nat) (found : Nat × Ty),
        Ty.encodeIn width homeOf ty v = some bytes →
          selAddr width ty addr sel = some found →
          ∃ slice : ByteSlice, PathSlice width homeOf sel ty v bytes addr found slice
  | [], ty, v, bytes, addr, found, enc, h => by
    cases h
    exact
      ⟨⟨v, bytes, [], []⟩,
        ⟨rfl, enc, by simp, rfl, fun v' bytes' h' => ⟨v', rfl, by simpa using h'⟩⟩⟩
  | k :: rest, ty, v, bytes, addr, found, enc, h => by
    -- the first number picks a field or an element, at an offset, from which `rest` goes on
    rw [selAddr_cons] at h
    obtain ⟨part, hp, hrest⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨outer, hOuter⟩ := encodeIn_part (addr := addr) enc (off := part.1) (fty := part.2) hp
    obtain ⟨inner, hInner⟩ :=
      Ty.encodeIn_set rest part.2 outer.part outer.partBytes (addr + part.1) found hOuter.enc hrest
    have hPreLen := hOuter.addrEq
    have hAddr := hInner.addrEq
    refine
      ⟨⟨inner.part, inner.partBytes, outer.pre ++ inner.pre, inner.post ++ outer.post⟩,
        ⟨by
          rw [show k :: rest = [k] ++ rest from rfl, Val.get_append, hOuter.getEq]
          exact hInner.getEq, hInner.enc, by simp [hOuter.bytesEq, hInner.bytesEq], ?_,
          fun v' bytes' h' => ?_⟩⟩
    · simp only [List.length_append]
      omega
    · obtain ⟨elem', hSetInner, hEncInner⟩ := hInner.replace v' bytes' h'
      obtain ⟨new, hSetOuter, hEncOuter⟩ := hOuter.replace elem' _ hEncInner
      exact ⟨new, val_set_cons hOuter.getEq hSetInner hSetOuter, by simpa using hEncOuter⟩

end

/-- Memory that holds a run of bytes holds each part of it at the part's offset. -/
public theorem readBytes_part {mem : Memory} {addr : Nat} {pre part post : List UInt8}
    (h : mem.readBytes addr (pre ++ part ++ post).length = pre ++ part ++ post) :
    mem.readBytes (addr + pre.length) part.length = part := by
  simp only [List.length_append, readBytes_add] at h
  exact
    (List.append_inj (List.append_inj h (by simp [readBytes_length])).1
        (by simp [readBytes_length])).2

/-! ## Paths in a state -/

/-- The cell at a level of the store is the cell at the matching index, innermost first. -/
public theorem cellAt_index {cells : List Cell} {level : Nat} {cell : Cell}
    (h : cellAt cells level = some cell) :
    level < cells.length ∧ cells[cells.length - 1 - level]? = some cell := by
  unfold cellAt at h
  split at h
  · exact ⟨‹_›, h⟩
  · cases h

/-- The value of the cell at a level of a state is the value at the matching index. -/
public theorem State.cellAt_index {st : State} {level : Nat} (lt : level < st.cells.length) :
    st.cellAt level = st.cells[st.cells.length - 1 - level]? := by simp [State.cellAt, lt]

/-- A path whose home `homeIn` finds starts in a cell in memory, from which `selAddr` finds the
home. -/
public theorem homeIn_cell {width : Width} {run : Run width} {scope : Scope} {path : Path}
    {home : PathHome} (h : homeIn run scope path = some home) :
    ∃ ty₀ base,
      cellAt (cellsOf run scope) path.root = some ⟨ty₀, .mem base, home.writable⟩ ∧
        selAddr width ty₀ base path.sel = some (home.addr, home.ty) := by
  unfold homeIn pathHome at h
  split at h
  · obtain ⟨_, hsel, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨_, _, ‹_›, hsel⟩
  · simp at h

/-- A path whose home `homeIn` finds has a value in a state that `Inv` relates, of the home's
type, whose bytes memory holds at the home's address, and the home's bytes end below
`2 ^ bits`. The value is the part of the root cell's value at the path's selectors, which
`Ty.encodeIn_set` finds in the cell's bytes. -/
-- readability-allow: binders (public LowerSimPath API called by LowerSimStore, LowerCtAtoms, LowerCtExpr, LowerSimAssign, LowerSimCallArgs, and LowerSimMatch)
public theorem Inv.pathValue {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {st : State} {fst : Flat.State width.bits} (inv : Inv run scope alloc st fst) {path : Path}
    {home : PathHome} (h : homeIn run scope path = some home) :
    home.addr + home.ty.size width ≤ 2 ^ width.bits ∧
      ∃ v,
        st.get path = some v ∧
          Holds width (homeIn run scope) fst ⟨home.ty, .mem home.addr, home.writable⟩ v := by
  obtain ⟨ty, base, hPair⟩ := homeIn_cell h
  have hcell := hPair.1
  have hsel := hPair.2
  obtain ⟨lt, hidx⟩ := cellAt_index hcell
  have len := inv.cells.1
  obtain ⟨v₀, hv₀⟩ : ∃ v₀, st.cells[st.cells.length - 1 - path.root]? = some v₀ :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨bytes, enc, read⟩ :=
    inv.cells.2 _ _ _
      (by
        rw [len]
        exact hidx)
      hv₀
  obtain ⟨slice, hSlice⟩ := Ty.encodeIn_set path.sel ty v₀ bytes base (home.addr, home.ty) enc hsel
  have span :=
    (inv.spans _ (List.mem_of_getElem? hidx) ⟨base, ty.size width, home.writable⟩
        (by simp [Cell.span])).1
  have hWithin := selAddr_within width path.sel ty base home.addr home.ty hsel
  have hAddr : base + slice.pre.length = home.addr := hSlice.addrEq
  refine
    ⟨by
      simp only at span
      omega, slice.part, ?_, slice.partBytes, hSlice.enc, ?_⟩
  · simp only [State.get, State.cellAt_index (show path.root < st.cells.length by omega), hv₀,
      hSlice.getEq]
  · rw [← hAddr]
    rw [hSlice.bytesEq] at read
    exact readBytes_part read

end Millipede.Lower.Sim
