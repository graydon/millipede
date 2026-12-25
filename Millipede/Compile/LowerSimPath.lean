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

/-- Element `i`'s chunk follows `i` chunks, and replacing the element replaces just its chunk. -/
private theorem mapM_flatten_at {α : Type} {f : α → Option (List UInt8)} {size : Nat}
    (each : ∀ x chunk, f x = some chunk → chunk.length = size) :
    ∀ (xs : List α) (chunks : List (List UInt8)),
      xs.mapM f = some chunks →
        ∀ i x,
          xs[i]? = some x →
            ∃ chunk pre post,
              f x = some chunk ∧
                chunks.flatten = pre ++ chunk ++ post ∧
                pre.length = i * size ∧
                ∀ x' chunk',
                  f x' = some chunk' →
                    ((xs.set i x').mapM f).map List.flatten = some (pre ++ chunk' ++ post)
  | [], _, _, i, x, hx => by simp at hx
  | y :: ys, chunks, h, i, x, hx => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨c, hc, rest, hrest, rfl⟩ := h
    rcases i with _ | i
    · cases hx
      exact
        ⟨c, [], rest.flatten, hc, by simp, by simp, fun x' chunk' h' => by
          simp [List.mapM_cons, hrest, h']⟩
    obtain ⟨chunk, pre, post, hx', split, len, replace⟩ :=
      mapM_flatten_at each ys rest hrest i x (by simpa using hx)
    refine
      ⟨chunk, c ++ pre, post, hx', by simp [split], by
        simp [len, each y c hc, Nat.succ_mul, Nat.add_comm], fun x' chunk' h' => ?_⟩
    obtain ⟨chunks', h'', flat⟩ := Option.map_eq_some_iff.1 (replace x' chunk' h')
    simp [List.set_cons_succ, List.mapM_cons, hc, h'', ← flat]

section

variable {width : Width} {homeOf : Path → Option PathHome}

/-- A field of fields laid out from `offset` lies at its offset, and replacing it replaces it. -/
private theorem encodeFieldsIn_at :
    ∀ (fields : TyList) (vs : List Val) (offset : Nat) (bytes : List UInt8),
      TyList.encodeFieldsIn width homeOf fields vs offset = some bytes →
        ∀ k fty off,
          fields.get? k = some fty →
            (Layout.fieldOffsets (fields.shapes width) offset)[k]? = some off →
            ∃ e eb pre post,
              vs[k]? = some e ∧
                Ty.encodeIn width homeOf fty e = some eb ∧
                bytes = pre ++ eb ++ post ∧
                offset + pre.length = off ∧
                ∀ e' eb',
                  Ty.encodeIn width homeOf fty e' = some eb' →
                    TyList.encodeFieldsIn width homeOf fields (vs.set k e') offset =
                      some (pre ++ eb' ++ post)
  | .nil, _, _, _, _, k, _, _, hk, _ => by simp [TyList.get?] at hk
  | .cons t ts, [], _, _, h, _, _, _, _, _ => by simp [TyList.encodeFieldsIn] at h
  | .cons t ts, v :: rest, offset, bytes, h, k, fty, off, hk, hoff => by
    simp only [TyList.encodeFieldsIn] at h; split at h <;> cases h
    next here later hhere
      hlater =>
      have hstart := Layout.roundUp_ge offset (t.align width) (Ty.align_pos width t)
      simp only [TyList.shapes, Layout.fieldOffsets] at hoff
      rcases k with _ | k
      · cases hk; obtain rfl : Layout.roundUp offset (t.align width) = off := by simpa using hoff
        exact
          ⟨v, here, Layout.zeros (Layout.roundUp offset (t.align width) - offset), later, rfl,
            hhere, by simp, by
            simp; omega, fun _ _ h' => by simp [TyList.encodeFieldsIn, h', hlater]⟩
      · obtain ⟨e, eb, pre, post, he, heb, split, plen, replace⟩ :=
          encodeFieldsIn_at ts rest _ later hlater k fty off hk (by simpa using hoff)
        exact
          ⟨e, eb, Layout.zeros (Layout.roundUp offset (t.align width) - offset) ++ here ++ pre,
            post, by simpa using he, heb, by simp [split], by
            simp [Ty.encodeIn_length width homeOf t v here hhere]; omega, fun e' eb' h' => by
            simp [TyList.encodeFieldsIn, hhere, replace e' eb' h']⟩

/-- The part of a value that `partAt` selects, a field or an element, lies at its offset in the
value's bytes, and replacing it replaces just its bytes. -/
private theorem encodeIn_part {ty : Ty} {v : Val} {bytes : List UInt8} {k off : Nat} {fty : Ty}
    (enc : Ty.encodeIn width homeOf ty v = some bytes) (h : partAt width ty k = some (off, fty)) :
    ∃ elems e eb pre post,
      v = .agg elems ∧
        elems[k]? = some e ∧
        Ty.encodeIn width homeOf fty e = some eb ∧
        bytes = pre ++ eb ++ post ∧
        pre.length = off ∧
        ∀ e' eb',
          Ty.encodeIn width homeOf fty e' = some eb' →
            Ty.encodeIn width homeOf ty (.agg (elems.set k e')) = some (pre ++ eb' ++ post) := by
  cases ty <;> simp only [partAt, reduceCtorEq] at h <;> cases v <;>
    simp only [Ty.encodeIn, reduceCtorEq, Option.map_eq_some_iff] at enc
  · -- an element lies at its index times its size
    rename_i elem len elems
    split at h <;> cases h
    split at enc <;> try cases enc
    next lt same =>
      obtain ⟨chunks, hchunks, rfl⟩ := Option.map_eq_some_iff.1 enc
      have he := List.getElem?_eq_getElem (l := elems) (i := k) (by omega)
      obtain ⟨chunk, pre, post, hx, split, plen, replace⟩ :=
        mapM_flatten_at (Ty.encodeIn_length width homeOf fty) elems chunks hchunks k _ he
      exact
        ⟨_, _, chunk, pre, post, rfl, he, hx, split, plen, fun e' eb' h' => by
          simpa [Ty.encodeIn, same] using replace e' eb' h'⟩
  · -- a field lies at its offset
    rename_i fields _ _
    split at h <;> cases h
    rename_i hoff hk
    obtain ⟨inner, hinner, rfl⟩ := enc
    obtain ⟨e, eb, pre, post, he, heb, split, plen, replace⟩ :=
      encodeFieldsIn_at fields _ 0 inner hinner k fty off hk hoff
    refine
      ⟨_, e, eb, pre,
        post ++ Layout.zeros ((Layout.structShape (fields.shapes width)).size - inner.length), rfl,
        he, heb, by simp [split], by simpa using plen, fun e' eb' h' => ?_⟩
    simp [Ty.encodeIn, replace e' eb' h', split, Ty.encodeIn_length width homeOf fty _ _ h',
      Ty.encodeIn_length width homeOf fty _ _ heb]

/-- A value's part at a path `selAddr` accepts lies at its address, and is replaced in place. -/
public theorem Ty.encodeIn_set :
    (sel : List Nat) →
      ∀ (ty : Ty) (v : Val) (bytes : List UInt8) (addr : Nat) (found : Nat × Ty),
        Ty.encodeIn width homeOf ty v = some bytes →
          selAddr width ty addr sel = some found →
          ∃ part partBytes pre post,
            v.get sel = some part ∧
              Ty.encodeIn width homeOf found.2 part = some partBytes ∧
              bytes = pre ++ partBytes ++ post ∧
              addr + pre.length = found.1 ∧
              ∀ v' bytes',
                Ty.encodeIn width homeOf found.2 v' = some bytes' →
                  ∃ new,
                    v.set sel v' = some new ∧
                      Ty.encodeIn width homeOf ty new = some (pre ++ bytes' ++ post)
  | [], ty, v, bytes, addr, found, enc, h => by
    cases h
    exact
      ⟨v, bytes, [], [], rfl, enc, by simp, rfl, fun v' bytes' h' => ⟨v', rfl, by simpa using h'⟩⟩
  | k :: rest, ty, v, bytes, addr, found, enc, h => by
    -- the first number picks a field or an element, at an offset, from which `rest` goes on
    rw [selAddr_cons] at h
    obtain ⟨⟨off, fty⟩, hp, hrest⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨elems, e, eb, pre, post, rfl, he, heb, split, plen, replace⟩ := encodeIn_part enc hp
    obtain ⟨part, pb, pre', post', pget, penc, psplit, paddr, preplace⟩ :=
      Ty.encodeIn_set rest fty e eb (addr + off) found heb hrest
    refine
      ⟨part, pb, pre ++ pre', post' ++ post, by simp [Val.get, he, pget], penc, by
        simp [split, psplit], by
        simp [← paddr, plen]; omega, fun v' bytes' h' => ?_⟩
    obtain ⟨new, nset, nenc⟩ := preplace v' bytes' h'
    exact ⟨.agg (elems.set k new), by simp [Val.set, he, nset], by simpa using replace new _ nenc⟩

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
  unfold cellAt at h; split at h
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
  unfold homeIn pathHome at h; split at h
  · obtain ⟨_, hsel, rfl⟩ := Option.map_eq_some_iff.1 h; exact ⟨_, _, ‹_›, hsel⟩
  · simp at h

/-- A path whose home `homeIn` finds has a value in a state that `Inv` relates, of the home's
type, whose bytes memory holds at the home's address, and the home's bytes end below
`2 ^ bits`. The value is the part of the root cell's value at the path's selectors, which
`Ty.encodeIn_set` finds in the cell's bytes. -/
public theorem Inv.pathValue {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc} {st : State}
    {fst : Flat.State width.bits} (inv : Inv run scope alloc st fst) {path : Path} {home : PathHome}
    (h : homeIn run scope path = some home) :
    home.addr + home.ty.size width ≤ 2 ^ width.bits ∧
      ∃ v,
        st.get path = some v ∧
          Holds width (homeIn run scope) fst ⟨home.ty, .mem home.addr, home.writable⟩ v := by
  obtain ⟨ty, addr, hcell, hsel⟩ := homeIn_cell h
  obtain ⟨lt, hidx⟩ := cellAt_index hcell
  have len := inv.cells.1
  obtain ⟨v₀, hv₀⟩ : ∃ v₀, st.cells[st.cells.length - 1 - path.root]? = some v₀ :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨bytes, enc, read⟩ :=
    inv.cells.2 _ _ _
      (by
        rw [len]; exact hidx)
      hv₀
  obtain ⟨part, partBytes, pre, post, get, penc, split, paddr, -⟩ :=
    Ty.encodeIn_set path.sel ty v₀ bytes addr _ enc hsel
  have span :=
    (inv.spans _ (List.mem_of_getElem? hidx) ⟨addr, ty.size width, home.writable⟩
        (by simp [Cell.span])).1
  have := selAddr_within width _ _ _ _ _ hsel
  refine
    ⟨by
      simp only at span; omega, part, ?_, partBytes, penc, ?_⟩
  · simp only [State.get, State.cellAt_index (show path.root < st.cells.length by omega), hv₀, get]
  · simp only at paddr; exact paddr ▸ readBytes_part (split ▸ read)

end Millipede.Lower.Sim
