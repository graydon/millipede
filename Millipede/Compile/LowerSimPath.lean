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

/-- The chunk and surrounding prefix and suffix of one element inside a flattened list. This is
data. -/
private structure ChunkWindow where
  /-- the bytes of the selected element -/
  chunk : List UInt8
  /-- the flattened bytes before the element -/
  pre : List UInt8
  /-- the flattened bytes after the element -/
  post : List UInt8

/-- Proof that `win` locates element `x` at index `idx` inside `chunks.flatten` and supports
in-place replacement. This is proof-only evidence. -/
private structure ChunkSplit {α : Type} (f : α → Option (List UInt8)) (size : Nat) (xs : List α)
    (chunks : List (List UInt8)) (idx : Nat) (elem : α) (win : ChunkWindow) : Prop where
  /-- `f` encodes `elem` to `win.chunk` -/
  enc : f elem = some win.chunk
  /-- `chunks.flatten` splits into `pre ++ chunk ++ post` -/
  flatEq : chunks.flatten = win.pre ++ win.chunk ++ win.post
  /-- `pre` holds `idx` chunks of length `size` -/
  preLen : win.pre.length = idx * size
  /-- replacing `elem` at `idx` replaces only `win.chunk` -/
  replace :
    ∀ x' chunk',
      f x' = some chunk' →
        ((xs.set idx x').mapM f).map List.flatten = some (win.pre ++ chunk' ++ win.post)

/-- Element `i`'s chunk follows `i` chunks, and replacing the element replaces just its chunk. -/
private theorem mapM_flatten_at {α : Type} {f : α → Option (List UInt8)} {size : Nat}
    (each : ∀ x chunk, f x = some chunk → chunk.length = size) :
    ∀ (xs : List α) (chunks : List (List UInt8)),
      xs.mapM f = some chunks →
        ∀ i x, xs[i]? = some x → ∃ win : ChunkWindow, ChunkSplit f size xs chunks i x win
  | [], _, _, i, x, hx => by simp at hx
  | y :: ys, chunks, h, i, x, hx => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨c, hc, hRest⟩ := h
    obtain ⟨rest, hrest, hEq⟩ := hRest
    subst hEq
    rcases i with _ | i
    · cases hx
      exact
        ⟨⟨c, [], rest.flatten⟩,
          ⟨hc, by simp, by simp, fun x' chunk' h' => by simp [List.mapM_cons, hrest, h']⟩⟩
    obtain ⟨win, hWin⟩ := mapM_flatten_at each ys rest hrest i x (by simpa using hx)
    refine
      ⟨⟨win.chunk, c ++ win.pre, win.post⟩,
        ⟨hWin.enc, by simp [hWin.flatEq], by
          simp [hWin.preLen, each y c hc, Nat.succ_mul, Nat.add_comm], fun x' chunk' h' => ?_⟩⟩
    obtain ⟨chunks', h'', flat⟩ := Option.map_eq_some_iff.1 (hWin.replace x' chunk' h')
    simp [List.set_cons_succ, List.mapM_cons, hc, h'', ← flat]

section

variable {width : Width} {homeOf : Path → Option PathHome}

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

/-- Proof that `slice` locates one field or array element selected by `partAt` inside an
aggregate value `v` and supports in-place replacement. This is proof-only evidence. -/
private structure PartSlice (width : Width) (homeOf : Path → Option PathHome) (ty fty : Ty)
    (v : Val) (bytes : List UInt8) (k off : Nat) (elems : List Val) (slice : ByteSlice) : Prop where
  /-- `v` is an aggregate with elements `elems` -/
  aggEq : v = .agg elems
  /-- `slice.part` is element `k` of `elems` -/
  elemAt : elems[k]? = some slice.part
  /-- `slice.partBytes` encodes `slice.part` at `fty` -/
  enc : Ty.encodeIn width homeOf fty slice.part = some slice.partBytes
  /-- `bytes` splits into `pre ++ partBytes ++ post` -/
  bytesEq : bytes = slice.pre ++ slice.partBytes ++ slice.post
  /-- `slice.pre` has length `off` -/
  offEq : slice.pre.length = off
  /-- replacing element `k` replaces only `slice.partBytes` -/
  replace :
    ∀ e' eb',
      Ty.encodeIn width homeOf fty e' = some eb' →
        Ty.encodeIn width homeOf ty (.agg (elems.set k e')) = some (slice.pre ++ eb' ++ slice.post)

/-- The part of a value that `partAt` selects, a field or an element, lies at its offset in the
value's bytes, and replacing it replaces just its bytes. -/
private theorem encodeIn_part {ty fty : Ty} {v : Val} {bytes : List UInt8} {k off : Nat}
    (enc : Ty.encodeIn width homeOf ty v = some bytes) (h : partAt width ty k = some (off, fty)) :
    ∃ elems slice, PartSlice width homeOf ty fty v bytes k off elems slice := by
  cases ty <;> simp only [partAt, reduceCtorEq] at h <;> cases v <;>
    simp only [Ty.encodeIn, reduceCtorEq, Option.map_eq_some_iff] at enc
  · -- an element lies at its index times its size
    rename_i elem len elems
    split at h <;> cases h
    split at enc <;> try cases enc
    next lt same =>
      obtain ⟨chunks, hchunks, rfl⟩ := Option.map_eq_some_iff.1 enc
      have he := List.getElem?_eq_getElem (l := elems) (i := k) (by omega)
      obtain ⟨win, hWin⟩ :=
        mapM_flatten_at (Ty.encodeIn_length width homeOf fty) elems chunks hchunks k _ he
      exact
        ⟨elems, ⟨elems[k], win.chunk, win.pre, win.post⟩,
          ⟨rfl, he, hWin.enc, hWin.flatEq, hWin.preLen, fun e' eb' h' => by
            simpa [Ty.encodeIn, same] using hWin.replace e' eb' h'⟩⟩
  · -- a field lies at its offset
    rename_i fields _ elems
    split at h <;> cases h
    rename_i hoff hk
    obtain ⟨inner, hinner, rfl⟩ := enc
    obtain ⟨slice, hSlice⟩ := encodeFieldsIn_at fields elems 0 inner hinner k fty off hk hoff
    refine
      ⟨elems,
        ⟨slice.part, slice.partBytes, slice.pre,
          slice.post ++
            Layout.zeros ((Layout.structShape (fields.shapes width)).size - inner.length)⟩,
        ⟨rfl, hSlice.elemAt, hSlice.enc, by simp [hSlice.bytesEq], by simpa using hSlice.offEq,
          fun e' eb' h' => ?_⟩⟩
    simp [Ty.encodeIn, hSlice.replace e' eb' h', hSlice.bytesEq,
      Ty.encodeIn_length width homeOf fty _ _ h',
      Ty.encodeIn_length width homeOf fty _ _ hSlice.enc]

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
    obtain ⟨elems, outer, hOuter⟩ := encodeIn_part enc (off := part.1) (fty := part.2) hp
    obtain ⟨inner, hInner⟩ :=
      Ty.encodeIn_set rest part.2 outer.part outer.partBytes (addr + part.1) found hOuter.enc hrest
    have hPreLen := hOuter.offEq
    have hAddr := hInner.addrEq
    refine
      ⟨⟨inner.part, inner.partBytes, outer.pre ++ inner.pre, inner.post ++ outer.post⟩,
        ⟨by simp [hOuter.aggEq, Val.get, hOuter.elemAt, hInner.getEq], hInner.enc, by
          simp [hOuter.bytesEq, hInner.bytesEq], ?_, fun v' bytes' h' => ?_⟩⟩
    · simp [← hAddr, hPreLen]
      omega
    · obtain ⟨new, nset, nenc⟩ := hInner.replace v' bytes' h'
      exact
        ⟨.agg (elems.set k new), by simp [hOuter.aggEq, Val.set, hOuter.elemAt, nset], by
          simpa using hOuter.replace new _ nenc⟩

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
-- readability-allow: binders (public LowerSimPath API called by LowerCtAtoms, LowerCtExpr, LowerSimAssign, LowerSimCallArgs, and LowerSimMatch)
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
