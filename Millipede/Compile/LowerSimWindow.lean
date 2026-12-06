module

public import Millipede.Compile.LowerSimBytes

/-!
# The bytes of a part of a value

A value in memory is its encoding, `Ty.encodeIn`, and a field of a structure or an element of an
array is a run of those bytes at the part's offset. This file proves it, and that replacing the
part's value replaces just those bytes: `encodeIn_field` for a field and `encodeIn_elem` for an
element. Each gives the bytes as a prefix, the part's bytes and a suffix, so the two compose
along a path without arithmetic on offsets.
-/

@[expose] public section

namespace Millipede.Lower.Sim

open Millipede.Core

/-- Where a part's bytes lie in the bytes of a value, and what the value's bytes become when the
part's value is replaced: the value's bytes are `pre ++ part ++ post`, and a new value of the
part whose bytes are `part'` makes the whole `pre ++ part' ++ post`. This is proof-only
evidence. -/
structure PartBytes (whole part : List UInt8) (at_ : Nat) (pre post : List UInt8)
    (replaced : Val → List UInt8 → Prop) : Prop where
  /-- the whole is the part between a prefix and a suffix -/
  split : whole = pre ++ part ++ post
  /-- the prefix ends at the part's offset -/
  offset : pre.length = at_
  /-- a new part replaces exactly its bytes -/
  replace : ∀ v bytes, replaced v bytes

theorem mapM_some_getElem {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → ∀ {i : Nat} {x : α}, xs[i]? = some x →
      ∃ y, f x = some y ∧ ys[i]? = some y
  | [], _, _, i, x, hx => by simp at hx
  | x :: xs, ys, h, i, y, hx => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨y', hy', rest, hrest, rfl⟩ := h
    cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hx; subst hx; exact ⟨y', hy', rfl⟩
    | succ i => simpa using mapM_some_getElem hrest hx

/-- The chunks of a list of elements of one size, flattened, hold element `i`'s chunk after `i`
chunks, and replacing the element replaces just its chunk. -/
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
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
      subst hx
      refine ⟨c, [], rest.flatten, hc, by simp, by simp, fun x' chunk' h' => ?_⟩
      simp [List.mapM_cons, hrest, h']
    | succ i =>
      simp only [List.getElem?_cons_succ] at hx
      obtain ⟨chunk, pre, post, hx', split, len, replace⟩ := mapM_flatten_at each ys rest hrest i x hx
      refine ⟨chunk, c ++ pre, post, hx', by simp [split], ?_, fun x' chunk' h' => ?_⟩
      · simp [len, each y c hc, Nat.succ_mul, Nat.add_comm]
      · have := replace x' chunk' h'
        simp only [Option.map_eq_some_iff] at this
        obtain ⟨chunks', h'', flat⟩ := this
        simp [List.set_cons_succ, List.mapM_cons, hc, h'', ← flat]

section

-- the width of a word
variable {width : Width}
-- where the paths references name live
variable {homeOf : Path → Option PathHome}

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
    simp only [Option.map_eq_some_iff] at enc
    obtain ⟨chunks, hchunks, rfl⟩ := enc
    obtain ⟨e, he⟩ : ∃ e, elems[i]? = some e := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨chunk, pre, post, hx, split, plen, replace⟩ :=
      mapM_flatten_at (Ty.encodeIn_length width homeOf elem) elems chunks hchunks i e he
    refine ⟨e, chunk, pre, post, he, hx, split, plen, fun e' eb' h' => ?_⟩
    simp only [Ty.encodeIn, List.length_set, same, ↓reduceIte]
    exact replace e' eb' h'
  · cases enc

/-- A field of a structure's fields from `offset` lies at its offset, and replacing it replaces just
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
      simp only [Option.some.injEq] at h
      subst h
      have hstart := Layout.roundUp_ge offset (t.align width) (Ty.align_pos width t)
      have hlen := Ty.encodeIn_length width homeOf t v here hhere
      cases k with
      | zero =>
        simp only [TyList.get?, Option.some.injEq] at hk
        subst hk
        simp only [TyList.shapes, Layout.fieldOffsets, List.getElem?_cons_zero,
          Option.some.injEq] at hoff
        refine ⟨v, here, Layout.zeros (Layout.roundUp offset (t.align width) - offset), later, rfl,
          hhere, by simp, ?_,
          fun e' eb' h' => ?_⟩
        · have at_ : Layout.roundUp offset (t.align width) = off := hoff
          simp only [Layout.zeros_length]; omega
        · simp [TyList.encodeFieldsIn, h', hlater]
      | succ k =>
        simp only [TyList.get?] at hk
        simp only [TyList.shapes, Layout.fieldOffsets, List.getElem?_cons_succ] at hoff
        obtain ⟨e, eb, pre, post, he, heb, split, plen, replace⟩ :=
          encodeFieldsIn_at ts rest _ later hlater k fty off hk hoff
        refine ⟨e, eb, Layout.zeros (Layout.roundUp offset (t.align width) - offset) ++ here ++ pre, post, by simpa using he, heb,
          by simp [split], ?_, fun e' eb' h' => ?_⟩
        · simp only [List.length_append, Layout.zeros_length, hlen]
          omega
        · simp [TyList.encodeFieldsIn, hhere, replace e' eb' h']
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
  refine ⟨e, eb, pre,
    post ++ Layout.zeros ((Layout.structShape (fields.shapes width)).size - inner.length), he, heb, by simp [split], by simpa using plen,
    fun e' eb' h' => ?_⟩
  have same := (Ty.encodeIn_length width homeOf fty e' eb' h').trans
    (Ty.encodeIn_length width homeOf fty e eb heb).symm
  simp [Ty.encodeIn, replace e' eb' h', split, same]

/-- A value of a type with bytes has a part at every list of field and element numbers that
`selAddr` accepts, whose bytes lie between a prefix that ends at the part's address and a suffix,
and replacing the part with another value of its type replaces just those bytes. The proof follows
the list with `encodeIn_field` and `encodeIn_elem`, joining the prefixes and suffixes. -/
theorem Ty.encodeIn_set : (sel : List Nat) → ∀ (ty : Ty) (v : Val) (bytes : List UInt8)
    (addr : Nat) (found : Nat × Ty),
    Ty.encodeIn width homeOf ty v = some bytes → selAddr width ty addr sel = some found →
    ∃ part partBytes pre post, v.get sel = some part ∧
      Ty.encodeIn width homeOf found.2 part = some partBytes ∧ bytes = pre ++ partBytes ++ post ∧
      addr + pre.length = found.1 ∧
      ∀ v' bytes', Ty.encodeIn width homeOf found.2 v' = some bytes' →
        ∃ new, v.set sel v' = some new ∧ Ty.encodeIn width homeOf ty new = some (pre ++ bytes' ++ post)
  | [], ty, v, bytes, addr, found, enc, h => by
    simp only [selAddr, Option.some.injEq] at h
    subst h
    exact ⟨v, bytes, [], [], rfl, enc, by simp, rfl, fun v' bytes' h' => ⟨v', rfl, by simpa using h'⟩⟩
  | k :: rest, ty, v, bytes, addr, found, enc, h => by
    cases ty with
    | struct fields name =>
      simp only [selAddr] at h
      split at h
      · next fty off hget hoff =>
        cases v with
        | agg elems =>
          obtain ⟨e, eb, pre, post, he, heb, split, plen, replace⟩ := encodeIn_field enc hget hoff
          obtain ⟨part, pb, pre', post', pget, penc, psplit, paddr, preplace⟩ :=
            Ty.encodeIn_set rest fty e eb (addr + off) found heb h
          refine ⟨part, pb, pre ++ pre', post' ++ post, by simp [Val.get, he, pget], penc,
            by simp [split, psplit], by simp [← paddr, plen]; omega, fun v' bytes' h' => ?_⟩
          obtain ⟨new, nset, nenc⟩ := preplace v' bytes' h'
          exact ⟨.agg (elems.set k new), by simp [Val.set, he, nset], by simpa using replace new _ nenc⟩
        | _ => simp [Ty.encodeIn] at enc
      · simp at h
    | arr elem len =>
      simp only [selAddr] at h
      split at h
      · next lt =>
        cases v with
        | agg elems =>
          obtain ⟨e, eb, pre, post, he, heb, split, plen, replace⟩ := encodeIn_elem enc lt
          obtain ⟨part, pb, pre', post', pget, penc, psplit, paddr, preplace⟩ :=
            Ty.encodeIn_set rest elem e eb (addr + k * elem.size width) found heb h
          refine ⟨part, pb, pre ++ pre', post' ++ post, by simp [Val.get, he, pget], penc,
            by simp [split, psplit], by simp [← paddr, plen]; omega, fun v' bytes' h' => ?_⟩
          obtain ⟨new, nset, nenc⟩ := preplace v' bytes' h'
          exact ⟨.agg (elems.set k new), by simp [Val.set, he, nset], by simpa using replace new _ nenc⟩
        | _ => simp [Ty.encodeIn] at enc
      · simp at h
    | _ => simp [selAddr] at h

end

end Millipede.Lower.Sim
