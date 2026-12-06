module

public import Millipede.Compile.LowerSimBytes

/-!
# The bytes of a part of a value

A field of a structure or an element of an array is a run of the value's bytes, `Ty.encodeIn`, at
the part's offset, and replacing the part replaces just those bytes. `encodeIn_field` and
`encodeIn_elem` give the bytes as a prefix, the part's bytes and a suffix, and `Ty.encodeIn_set`
composes them along a path.
-/

@[expose] public section

namespace Millipede.Lower.Sim

open Millipede.Core

/-- The flattened chunks of elements of one size hold element `i`'s chunk after `i` chunks, and
replacing the element replaces just its chunk. -/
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

/-- An element of an array lies at its index times the element's size in the array's bytes, and
replacing it replaces just its bytes. -/
theorem encodeIn_elem {elem : Ty} {len : Nat} {elems : List Val} {bytes : List UInt8}
    (enc : Ty.encodeIn width homeOf (.arr elem len) (.agg elems) = some bytes) {i : Nat}
    (lt : i < len) :
    ∃ e eb pre post, elems[i]? = some e ∧ Ty.encodeIn width homeOf elem e = some eb ∧
      bytes = pre ++ eb ++ post ∧ pre.length = i * elem.size width ∧
      ∀ e' eb', Ty.encodeIn width homeOf elem e' = some eb' →
        Ty.encodeIn width homeOf (.arr elem len) (.agg (elems.set i e')) =
          some (pre ++ eb' ++ post) := by
  simp only [Ty.encodeIn] at enc
  split at enc
  · next same =>
    obtain ⟨chunks, hchunks, rfl⟩ := Option.map_eq_some_iff.1 enc
    have he := List.getElem?_eq_getElem (l := elems) (i := i) (by omega)
    obtain ⟨chunk, pre, post, hx, split, plen, replace⟩ :=
      mapM_flatten_at (Ty.encodeIn_length width homeOf elem) elems chunks hchunks i _ he
    exact ⟨_, chunk, pre, post, he, hx, split, plen, fun e' eb' h' => by
      simpa [Ty.encodeIn, same] using replace e' eb' h'⟩
  · cases enc

/-- A field of fields laid out from `offset` lies at its offset, and replacing it replaces just
its bytes. -/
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
          hhere, by simp, by simp; omega, fun e' eb' h' => by simp [TyList.encodeFieldsIn, h', hlater]⟩
      | succ k =>
        obtain ⟨e, eb, pre, post, he, heb, split, plen, replace⟩ :=
          encodeFieldsIn_at ts rest _ later hlater k fty off hk (by simpa using hoff)
        exact ⟨e, eb, Layout.zeros (Layout.roundUp offset (t.align width) - offset) ++ here ++ pre,
          post, by simpa using he, heb, by simp [split], by simp [hlen]; omega,
          fun e' eb' h' => by simp [TyList.encodeFieldsIn, hhere, replace e' eb' h']⟩
    · cases h

/-- A field of a structure lies at its offset in the structure's bytes, and replacing it replaces
just its bytes. -/
theorem encodeIn_field {fields : TyList} {name : Bool} {elems : List Val} {bytes : List UInt8}
    (enc : Ty.encodeIn width homeOf (.struct fields name) (.agg elems) = some bytes) {k : Nat}
    {fty : Ty} {off : Nat} (hk : fields.get? k = some fty)
    (hoff : (fields.fieldOffsets width)[k]? = some off) :
    ∃ e eb pre post, elems[k]? = some e ∧ Ty.encodeIn width homeOf fty e = some eb ∧
      bytes = pre ++ eb ++ post ∧ pre.length = off ∧
      ∀ e' eb', Ty.encodeIn width homeOf fty e' = some eb' →
        Ty.encodeIn width homeOf (.struct fields name) (.agg (elems.set k e')) =
          some (pre ++ eb' ++ post) := by
  simp only [Ty.encodeIn, Option.map_eq_some_iff] at enc
  obtain ⟨inner, hinner, rfl⟩ := enc
  obtain ⟨e, eb, pre, post, he, heb, split, plen, replace⟩ :=
    encodeFieldsIn_at fields elems 0 inner hinner k fty off hk hoff
  refine ⟨e, eb, pre, post ++ Layout.zeros ((Layout.structShape (fields.shapes width)).size -
    inner.length), he, heb, by simp [split], by simpa using plen, fun e' eb' h' => ?_⟩
  have same := (Ty.encodeIn_length width homeOf fty e' eb' h').trans
    (Ty.encodeIn_length width homeOf fty e eb heb).symm
  simp [Ty.encodeIn, replace e' eb' h', split, same]

/-- A value has a part at every list of field and element numbers that `selAddr` accepts, whose
bytes lie between a prefix that ends at the part's address and a suffix, and replacing the part
replaces just those bytes. -/
theorem Ty.encodeIn_set : (sel : List Nat) → ∀ (ty : Ty) (v : Val) (bytes : List UInt8)
    (addr : Nat) (found : Nat × Ty),
    Ty.encodeIn width homeOf ty v = some bytes → selAddr width ty addr sel = some found →
    ∃ part partBytes pre post, v.get sel = some part ∧
      Ty.encodeIn width homeOf found.2 part = some partBytes ∧ bytes = pre ++ partBytes ++ post ∧
      addr + pre.length = found.1 ∧
      ∀ v' bytes', Ty.encodeIn width homeOf found.2 v' = some bytes' →
        ∃ new, v.set sel v' = some new ∧ Ty.encodeIn width homeOf ty new = some (pre ++ bytes' ++ post)
  | [], ty, v, bytes, addr, found, enc, h => by
    cases h
    exact ⟨v, bytes, [], [], rfl, enc, by simp, rfl, fun v' bytes' h' => ⟨v', rfl, by simpa using h'⟩⟩
  | k :: rest, ty, v, bytes, addr, found, enc, h => by
    -- the first number picks a field or an element, at an offset, from which `rest` goes on
    obtain ⟨elems, fty, off, rfl, ⟨e, eb, pre, post, he, heb, split, plen, replace⟩, hrest⟩ :
        ∃ elems fty off, v = .agg elems ∧ (∃ e eb pre post, elems[k]? = some e ∧
          Ty.encodeIn width homeOf fty e = some eb ∧ bytes = pre ++ eb ++ post ∧
          pre.length = off ∧ ∀ e' eb', Ty.encodeIn width homeOf fty e' = some eb' →
            Ty.encodeIn width homeOf ty (.agg (elems.set k e')) = some (pre ++ eb' ++ post)) ∧
          selAddr width fty (addr + off) rest = some found := by
      cases ty <;> simp only [selAddr] at h <;> try cases h
      all_goals split at h <;> try cases h
      all_goals cases v <;> try (simp [Ty.encodeIn] at enc; done)
      · exact ⟨_, _, _, rfl, encodeIn_elem enc ‹_›, h⟩
      · exact ⟨_, _, _, rfl, encodeIn_field enc ‹_› ‹_›, h⟩
    obtain ⟨part, pb, pre', post', pget, penc, psplit, paddr, preplace⟩ :=
      Ty.encodeIn_set rest fty e eb (addr + off) found heb hrest
    refine ⟨part, pb, pre ++ pre', post' ++ post, by simp [Val.get, he, pget], penc,
      by simp [split, psplit], by simp [← paddr, plen]; omega, fun v' bytes' h' => ?_⟩
    obtain ⟨new, nset, nenc⟩ := preplace v' bytes' h'
    exact ⟨.agg (elems.set k new), by simp [Val.set, he, nset], by simpa using replace new _ nenc⟩

end

end Millipede.Lower.Sim
