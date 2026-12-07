module

public import Millipede.Compile.LowerSimBytes
public import Millipede.Compile.LowerSimLayout

/-!
# The bytes of a part of a value

A field or an element of a value is a run of the value's bytes at the part's offset, and
replacing the part replaces just those bytes, along a whole path by `Ty.encodeIn_set`.
-/

@[expose] public section

namespace Millipede.Lower.Sim

open Millipede.Core

/-- Element `i`'s chunk follows `i` chunks, and replacing the element replaces just its chunk. -/
theorem mapM_flatten_at {α : Type} {f : α → Option (List UInt8)} {size : Nat}
    (each : ∀ x chunk, f x = some chunk → chunk.length = size) :
    ∀ (xs : List α) (chunks : List (List UInt8)), xs.mapM f = some chunks →
      ∀ i x, xs[i]? = some x → ∃ chunk pre post, f x = some chunk ∧
        chunks.flatten = pre ++ chunk ++ post ∧ pre.length = i * size ∧
        ∀ x' chunk', f x' = some chunk' →
          ((xs.set i x').mapM f).map List.flatten = some (pre ++ chunk' ++ post)
  | [], _, _, i, x, hx => by simp at hx
  | y :: ys, chunks, h, i, x, hx => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨c, hc, rest, hrest, rfl⟩ := h
    cases i with
    | zero =>
      cases hx
      exact ⟨c, [], rest.flatten, hc, by simp, by simp, fun x' chunk' h' => by
        simp [List.mapM_cons, hrest, h']⟩
    | succ i =>
      obtain ⟨chunk, pre, post, hx', split, len, replace⟩ :=
        mapM_flatten_at each ys rest hrest i x (by simpa using hx)
      refine ⟨chunk, c ++ pre, post, hx', by simp [split], by
        simp [len, each y c hc, Nat.succ_mul, Nat.add_comm], fun x' chunk' h' => ?_⟩
      obtain ⟨chunks', h'', flat⟩ := Option.map_eq_some_iff.1 (replace x' chunk' h')
      simp [List.set_cons_succ, List.mapM_cons, hc, h'', ← flat]

section

variable {width : Width} {homeOf : Path → Option PathHome}

/-- A field of fields laid out from `offset` lies at its offset, and replacing it replaces it. -/
theorem encodeFieldsIn_at :
    ∀ (fields : TyList) (vs : List Val) (offset : Nat) (bytes : List UInt8),
      TyList.encodeFieldsIn width homeOf fields vs offset = some bytes →
      ∀ k fty off, fields.get? k = some fty →
        (Layout.fieldOffsets (fields.shapes width) offset)[k]? = some off →
        ∃ e eb pre post, vs[k]? = some e ∧ Ty.encodeIn width homeOf fty e = some eb ∧
          bytes = pre ++ eb ++ post ∧ offset + pre.length = off ∧
          ∀ e' eb', Ty.encodeIn width homeOf fty e' = some eb' →
            TyList.encodeFieldsIn width homeOf fields (vs.set k e') offset =
              some (pre ++ eb' ++ post)
  | .nil, _, _, _, _, k, _, _, hk, _ => by simp [TyList.get?] at hk
  | .cons t ts, [], _, _, h, _, _, _, _, _ => by simp [TyList.encodeFieldsIn] at h
  | .cons t ts, v :: rest, offset, bytes, h, k, fty, off, hk, hoff => by
    simp only [TyList.encodeFieldsIn] at h
    split at h
    · next here later hhere hlater =>
      cases h
      have hstart := Layout.roundUp_ge offset (t.align width) (Ty.align_pos width t)
      have hlen := Ty.encodeIn_length width homeOf t v here hhere
      simp only [TyList.shapes, Layout.fieldOffsets] at hoff
      cases k with
      | zero =>
        cases hk
        obtain rfl : Layout.roundUp offset (t.align width) = off := by simpa using hoff
        exact ⟨v, here, Layout.zeros (Layout.roundUp offset (t.align width) - offset), later, rfl,
          hhere, by simp, by simp; omega,
          fun e' eb' h' => by simp [TyList.encodeFieldsIn, h', hlater]⟩
      | succ k =>
        obtain ⟨e, eb, pre, post, he, heb, split, plen, replace⟩ :=
          encodeFieldsIn_at ts rest _ later hlater k fty off hk (by simpa using hoff)
        exact ⟨e, eb, Layout.zeros (Layout.roundUp offset (t.align width) - offset) ++ here ++ pre,
          post, by simpa using he, heb, by simp [split], by simp [hlen]; omega,
          fun e' eb' h' => by simp [TyList.encodeFieldsIn, hhere, replace e' eb' h']⟩
    · cases h

/-- The part of a value that `partAt` selects, a field or an element, lies at its offset in the
value's bytes, and replacing it replaces just its bytes. -/
theorem encodeIn_part {ty : Ty} {v : Val} {bytes : List UInt8} {k off : Nat} {fty : Ty}
    (enc : Ty.encodeIn width homeOf ty v = some bytes) (h : partAt width ty k = some (off, fty)) :
    ∃ elems e eb pre post, v = .agg elems ∧ elems[k]? = some e ∧
      Ty.encodeIn width homeOf fty e = some eb ∧ bytes = pre ++ eb ++ post ∧ pre.length = off ∧
      ∀ e' eb', Ty.encodeIn width homeOf fty e' = some eb' →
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
    exact ⟨_, _, chunk, pre, post, rfl, he, hx, split, plen, fun e' eb' h' => by
      simpa [Ty.encodeIn, same] using replace e' eb' h'⟩
  · -- a field lies at its offset
    rename_i fields _ _
    split at h <;> cases h
    rename_i hoff hk
    obtain ⟨inner, hinner, rfl⟩ := enc
    obtain ⟨e, eb, pre, post, he, heb, split, plen, replace⟩ :=
      encodeFieldsIn_at fields _ 0 inner hinner k fty off hk hoff
    refine ⟨_, e, eb, pre, post ++ Layout.zeros ((Layout.structShape (fields.shapes width)).size -
      inner.length), rfl, he, heb, by simp [split], by simpa using plen, fun e' eb' h' => ?_⟩
    have same := (Ty.encodeIn_length width homeOf fty e' eb' h').trans
      (Ty.encodeIn_length width homeOf fty e eb heb).symm
    simp [Ty.encodeIn, replace e' eb' h', split, same]

/-- A value's part at a path `selAddr` accepts lies at its address, and is replaced in place. -/
theorem Ty.encodeIn_set : (sel : List Nat) → ∀ (ty : Ty) (v : Val) (bytes : List UInt8)
    (addr : Nat) (found : Nat × Ty),
    Ty.encodeIn width homeOf ty v = some bytes → selAddr width ty addr sel = some found →
    ∃ part partBytes pre post, v.get sel = some part ∧
      Ty.encodeIn width homeOf found.2 part = some partBytes ∧ bytes = pre ++ partBytes ++ post ∧
      addr + pre.length = found.1 ∧
      ∀ v' bytes', Ty.encodeIn width homeOf found.2 v' = some bytes' →
        ∃ new, v.set sel v' = some new ∧
          Ty.encodeIn width homeOf ty new = some (pre ++ bytes' ++ post)
  | [], ty, v, bytes, addr, found, enc, h => by
    cases h
    exact ⟨v, bytes, [], [], rfl, enc, by simp, rfl,
      fun v' bytes' h' => ⟨v', rfl, by simpa using h'⟩⟩
  | k :: rest, ty, v, bytes, addr, found, enc, h => by
    -- the first number picks a field or an element, at an offset, from which `rest` goes on
    rw [selAddr_cons] at h
    obtain ⟨⟨off, fty⟩, hp, hrest⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨elems, e, eb, pre, post, rfl, he, heb, split, plen, replace⟩ := encodeIn_part enc hp
    obtain ⟨part, pb, pre', post', pget, penc, psplit, paddr, preplace⟩ :=
      Ty.encodeIn_set rest fty e eb (addr + off) found heb hrest
    refine ⟨part, pb, pre ++ pre', post' ++ post, by simp [Val.get, he, pget], penc,
      by simp [split, psplit], by simp [← paddr, plen]; omega, fun v' bytes' h' => ?_⟩
    obtain ⟨new, nset, nenc⟩ := preplace v' bytes' h'
    exact ⟨.agg (elems.set k new), by simp [Val.set, he, nset], by simpa using replace new _ nenc⟩

end

end Millipede.Lower.Sim
