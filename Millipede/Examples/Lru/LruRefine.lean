module

public import Millipede.Examples.Lru.LruCache
public import Millipede.Examples.Lru.LruModel

/-!
# The LRU cache behaves as its model

This module proves that the cache of `LruCache` refines the model of `LruModel`. The abstraction
`Cache.view` reads the entries of the slots in the order, from the least recently used to the
most, which is the model a cache stands for. The headline theorems `Cache.put_refines`,
`Cache.lookup_refines` and `Cache.clear_refines` say that each operation of the cache, run on a
cache that meets `Cache.Inv`, gives the cache whose view is what the model's operation gives from
the old view, and that `Cache.lookup` answers what `Model.get` answers.

The proofs read the operations' contracts alone, never their bodies. Each headline theorem is
derived from the lemma of its contract, `Cache.put_view`, `Cache.lookup_view` or
`Cache.clear_view`. Those lemmas are stated for `Cache.viewOf`, which reads the slots of the order
with the value a function gives each slot, so a model whose values the cache does not hold, such as
the store of `KvStore`, uses them too. They rest on facts about a cache that meets the invariant.
`Cache.Inv.length_order` says that the order holds each used slot once, so a full cache's view
holds 16 entries, and `Cache.Inv.lookup_viewOf` says that a view answers a key with the value of
the key's slot. `Cache.Inv.without_viewOf` says that dropping a key's entry from a view drops its
slot from the order, because the slots of the order hold distinct keys. `Cache.Placed.viewOf`
gives a view after a slot moves, which is what the contracts of `put` and `lookup` say happens.
-/

@[expose] public section

namespace Millipede.Examples.Lru

open Millipede.Lib

/-! ## Lists of slots read through their entries -/

section Entries

-- the type of the values, the slots of an order, the entry of each, a key and the one slot that
-- may hold it
variable {α : Type} {L : List Nat} {f : Nat → Nat × α} {k s : Nat}

/-- A list of entries answers a key with the value of the one slot whose entry holds it. -/
theorem lookup_map_of_unique (hs : s ∈ L) (hkey : ∀ t, t ∈ L → ((f t).1 = k ↔ t = s)) :
    (L.map f).lookup k = some (f s).2 := by
  induction L with
  | nil => cases hs
  | cons a L ih =>
    rw [List.map_cons, show f a = ((f a).1, (f a).2) from rfl, List.lookup_cons]
    by_cases ha : a = s
    · subst ha; simp [(hkey a List.mem_cons_self).mpr rfl]
    · have hne : (f a).1 ≠ k := fun h => ha ((hkey a List.mem_cons_self).mp h)
      simp only [show (k == (f a).1) = false by simpa using Ne.symm hne]
      exact ih (List.mem_of_ne_of_mem (Ne.symm ha) hs)
        fun t ht => hkey t (List.mem_cons_of_mem a ht)

/-- Dropping the entries of a key from a list of distinct slots, of which only `s` may hold the
key, drops `s`. -/
theorem filter_map_eq_erase (hnd : L.Nodup) (hkey : ∀ t, t ∈ L → ((f t).1 = k ↔ t = s)) :
    (L.map f).filter (fun e => e.1 != k) = (L.erase s).map f := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    have hrest := ih (List.nodup_cons.mp hnd).2 fun t ht => hkey t (List.mem_cons_of_mem a ht)
    by_cases ha : a = s
    · subst ha
      -- no other slot holds the key, so the filter keeps the rest
      have hnot : a ∉ L := (List.nodup_cons.mp hnd).1
      rw [List.erase_of_not_mem hnot] at hrest
      simp [(hkey a List.mem_cons_self).mpr rfl, hrest]
    · have hne : (f a).1 ≠ k := fun h => ha ((hkey a List.mem_cons_self).mp h)
      simp [ha, hne, hrest]

end Entries

/-! ## Views of a cache -/

/-- The entries of a cache's slots in its order, from the least recently used to the most, each the
slot's key and the value `g` gives the slot. A model whose values the cache does not hold reads
them through `g`, as the store of `KvStore` reads the bytes of a key and its value beside the
cache. -/
def Cache.viewOf {α : Type} (c : Cache) (g : Nat → α) : Model α :=
  c.order.toList.map fun t => ((c.entry t).1, g t)

/-- The model a cache stands for: the entries of the slots in its order, from the least recently
used to the most. -/
def Cache.view (c : Cache) : Model := c.viewOf fun t => (c.entry t).2

-- a cache, a key, the type of a view's values and the values of the slots
variable {c : Cache} {k : Nat} {α : Type} {g : Nat → α}

/-- The order of a cache that meets the invariant holds exactly its used slots, once each, so its
length is `used`. -/
theorem Cache.Inv.length_order (hinv : c.Inv) : c.order.toList.length = c.used := by
  have hperm : c.order.toList.Perm (List.range c.used) :=
    (List.perm_ext_iff_of_nodup hinv.order.nodup List.nodup_range).mpr fun s => by
      rw [hinv.slots, List.mem_range]
  rw [hperm.length_eq, List.length_range]

/-- A view of a cache that meets the invariant has an entry per used slot. -/
theorem Cache.Inv.length_viewOf (hinv : c.Inv) : (c.viewOf g).length = c.used := by
  rw [Cache.viewOf, List.length_map, hinv.length_order]

/-- A slot of the order holds key `k` exactly when the map sends `k` to it. -/
theorem Cache.Inv.key_iff {t : Nat} {s : UInt64} (hinv : c.Inv) (ht : t ∈ c.order.toList)
    (hs : c.index.get k = some s) : (c.entry t).1 = k ↔ t = s.toNat := by
  have htu : t < c.used := (hinv.slots t).mp ht
  have ht16 : t < 16 := Nat.lt_of_lt_of_le htu c.fits
  have hslot := hinv.slot t ht16 htu
  constructor
  · intro h
    simp only [Cache.entry, Vector.getElem?_eq_getElem ht16, Option.getD_some] at h
    rw [h, hs, Option.some.injEq] at hslot
    rw [hslot]; simp; omega
  · rintro rfl
    have := (hinv.key k s hs).2
    simp only [Cache.entry, Vector.getElem?_eq_getElem ht16, Option.map_some, Option.some.injEq,
      Option.getD_some] at this ⊢
    exact this

/-- No slot of the order holds a key the map has no entry for. -/
theorem Cache.Inv.key_ne {t : Nat} (hinv : c.Inv) (ht : t ∈ c.order.toList)
    (hk : c.index.get k = none) : (c.entry t).1 ≠ k := by
  have htu : t < c.used := (hinv.slots t).mp ht
  have ht16 : t < 16 := Nat.lt_of_lt_of_le htu c.fits
  intro h
  have hslot := hinv.slot t ht16 htu
  simp only [Cache.entry, Vector.getElem?_eq_getElem ht16, Option.getD_some] at h
  rw [h, hk] at hslot
  cases hslot

/-- A view answers a key with the value of the key's slot. -/
theorem Cache.Inv.lookup_viewOf (hinv : c.Inv) :
    (c.viewOf g).lookup k = (c.index.get k).map fun s => g s.toNat := by
  cases hs : c.index.get k with
  | none =>
    simp only [Option.map_none, List.lookup_eq_none_iff, Cache.viewOf, List.mem_map]
    rintro _ ⟨t, ht, rfl⟩
    simpa using Ne.symm (hinv.key_ne ht hs)
  | some s =>
    rw [Cache.viewOf, lookup_map_of_unique (f := fun t => ((c.entry t).1, g t))
      ((hinv.slots _).mpr (hinv.key k s hs).1) fun t ht => hinv.key_iff ht hs]
    rfl

/-- The view answers a key with the value the cache holds under it. -/
theorem Cache.Inv.lookup_view (hinv : c.Inv) : c.view.lookup k = c.get k := by
  rw [Cache.view, hinv.lookup_viewOf]
  unfold Cache.get
  cases hs : c.index.get k with
  | none => rfl
  | some s =>
    have hs16 : s.toNat < 16 := Nat.lt_of_lt_of_le (hinv.key k s hs).1 c.fits
    simp [Cache.entry, Vector.getElem?_eq_getElem hs16]

/-- Dropping a cached key's entry from a view drops its slot from the order. -/
theorem Cache.Inv.without_viewOf {s : UInt64} (hinv : c.Inv) (hs : c.index.get k = some s) :
    (c.viewOf g).without k =
      (c.order.toList.erase s.toNat).map fun t => ((c.entry t).1, g t) :=
  filter_map_eq_erase hinv.order.nodup fun _ ht => hinv.key_iff ht hs

/-- After slot `s` takes key `k` and moves to the back, a view whose values change only at `s` is
the other slots' entries in their order, then the new entry. -/
theorem Cache.Placed.viewOf {c' : Cache} {s v : Nat} {g' : Nat → α} (hinv : c.Inv)
    (hp : c.Placed c' s k v) (hg : ∀ t, t ≠ s → g' t = g t) :
    c'.viewOf g' = (c.order.toList.erase s).map (fun t => ((c.entry t).1, g t)) ++ [(k, g' s)] := by
  rw [Cache.viewOf, hp.order, List.map_append, List.map_singleton, hp.entry s]
  simp only [↓reduceIte, List.append_cancel_right_eq]
  apply List.map_congr_left
  intro t ht
  have hne := ((hinv.order.nodup.mem_erase_iff).mp ht).1
  simp [hp.entry t, hne, hg t hne]

/-- A put moves a view as the model's put does, when the view's values change only at the slot
the put picks. -/
theorem Cache.put_viewOf {c' : Cache} {v : Nat} {g' : Nat → α} (hinv : c.Inv)
    (hp : c.Placed c' (c.slotFor k) k v) (hg : ∀ t, t ≠ c.slotFor k → g' t = g t) :
    c'.viewOf g' = (c.viewOf g).put k (g' (c.slotFor k)) := by
  rw [hp.viewOf hinv hg, Model.put, hinv.lookup_viewOf]
  cases hs : c.index.get k with
  | some s => simp [Cache.slotFor, hs, hinv.without_viewOf hs]
  | none =>
    -- a new key goes to the next unused slot, or to the front slot of a full cache
    have hnot : c.used ∉ c.order.toList := fun h => Nat.lt_irrefl _ ((hinv.slots _).mp h)
    simp only [Cache.slotFor, hs, Option.map_none, Option.isSome_none, Bool.false_eq_true,
      ↓reduceIte, hinv.length_viewOf, capacity]
    split
    · rw [List.erase_of_not_mem hnot]; rfl
    · have hlen := hinv.length_order
      have := c.fits
      simp only [Cache.viewOf]
      cases hL : c.order.toList with
      | nil => rw [hL] at hlen; simp at hlen; omega
      | cons a L => simp

/-- Moving a cached key's slot to the back moves a view as the model's get of the key does. -/
theorem Cache.Inv.touch_viewOf {c' : Cache} {s : UInt64} (hinv : c.Inv)
    (hk : c.index.get k = some s) (ht : Cache.touch.Post c s.toNat () c') :
    c'.viewOf g = ((c.viewOf g).get k).after := by
  have hs16 : s.toNat < 16 := Nat.lt_of_lt_of_le (hinv.key k s hk).1 c.fits
  have hkey := (hinv.key k s hk).2
  simp only [Vector.getElem?_eq_getElem hs16, Option.map_some, Option.some.injEq] at hkey
  have hkk : c.keys[s.toNat].toNat = k := hkey
  have hp := hinv.placed_touch (k := c.keys[s.toNat]) (by rw [hkk]; exact hk) hs16 ht
  rw [hkk] at hp
  rw [hp.viewOf hinv (g := g) fun _ _ => rfl, Model.get, hinv.lookup_viewOf, hk]
  simp [Cache.slotFor, hk, hinv.without_viewOf hk]

/-- A view whose value changes only at a cached key's slot changes only at the key's entry. -/
theorem Cache.Inv.viewOf_update {s : UInt64} {g' : Nat → α} (hinv : c.Inv)
    (hk : c.index.get k = some s) (hg : ∀ t, t ≠ s.toNat → g' t = g t) :
    c.viewOf g' = (c.viewOf g).map fun e => if e.1 = k then (k, g' s.toNat) else e := by
  rw [Cache.viewOf, Cache.viewOf, List.map_map]
  apply List.map_congr_left
  intro t ht
  by_cases hts : t = s.toNat
  · subst hts; simp [(hinv.key_iff ht hk).mpr rfl]
  · simp [mt (hinv.key_iff ht hk).mp hts, hg t hts]

/-- After a slot moves, the view reads the cache's own values, with the moved slot's new one. -/
theorem Cache.Placed.view_eq {c' : Cache} {s v : Nat} (hp : c.Placed c' s k v) :
    c'.view = c'.viewOf (fun t => if t = s then v else (c.entry t).2) := by
  unfold Cache.view Cache.viewOf
  apply List.map_congr_left
  intro t _
  by_cases h : t = s <;> simp [hp.entry, h]

/-! ## The operations commute with the view -/

/-- A put moves the view as the model's put does. -/
theorem Cache.put_view {c' : Cache} {k v : UInt64} (hinv : c.Inv)
    (hpost : Cache.put.Post c k v () c') : c'.view = c.view.put k.toNat v.toNat := by
  rw [hpost.2.2.2.view_eq, Cache.view,
    Cache.put_viewOf (g := fun t => (c.entry t).2) hinv hpost.2.2.2 fun t ht => by simp [ht]]
  simp

/-- What a lookup's result answers: the value read, or `none` for `err`. -/
def answer : Result Unit UInt64 → Option Nat
  | .ok v => some v.toNat
  | .err _ => none

/-- A lookup answers as the model's get does and moves the view as it does. -/
theorem Cache.lookup_view {c' : Cache} {k : UInt64} {r : Result Unit UInt64} (hinv : c.Inv)
    (hpost : Cache.lookup.Post c k r c') : c.view.get k.toNat = ⟨answer r, c'.view⟩ := by
  obtain ⟨-, -, hok, herr, hplaced, hsame⟩ := hpost
  rw [Model.get, hinv.lookup_view]
  cases r with
  | ok v =>
    have hget := hok v rfl
    have hp := hplaced v rfl
    rw [hget, hp.view_eq, hp.viewOf hinv (g := fun t => (c.entry t).2) fun t ht => by simp [ht],
      answer]
    cases hs : c.index.get k.toNat with
    | none => simp [Cache.get, hs] at hget
    | some s => simp [Cache.slotFor, hs, Cache.view, hinv.without_viewOf hs]
  | err e => rw [herr rfl, hsame rfl, answer]

/-- A clear empties every view. -/
theorem Cache.clear_viewOf {c' : Cache} (hpost : Cache.clear.Post c () c') (g : Nat → α) :
    c'.viewOf g = [] := by
  obtain ⟨hinv, hnone⟩ := hpost
  -- a slot in the order would leave its key cached
  rw [Cache.viewOf, List.map_eq_nil_iff, List.eq_nil_iff_forall_not_mem]
  intro t ht
  have htu : t < c'.used := (hinv.slots t).mp ht
  have ht16 : t < 16 := Nat.lt_of_lt_of_le htu c'.fits
  have := hnone c'.keys[t].toNat
  have ht64 : (UInt64.ofNat t).toNat = t := by simp; omega
  simp [Cache.get, hinv.slot t ht16 htu, ht64, Vector.getElem?_eq_getElem ht16] at this

/-- A clear empties the view. -/
theorem Cache.clear_view {c' : Cache} (hpost : Cache.clear.Post c () c') : c'.view = [] :=
  Cache.clear_viewOf hpost _

/-! ## The headline theorems -/

/-- Putting `v` under `k` into a cache that meets the invariant gives a cache that meets it and
whose view is the model's put. -/
theorem Cache.put_refines {c' : Cache} {k v : UInt64} {u : Unit} (hinv : c.Inv)
    (h : c.put k v = some (u, c')) : c'.Inv ∧ c'.view = c.view.put k.toNat v.toNat := by
  have hpost :=
    Triple.post_of_eq_some (u, c') (Cache.put.spec c k v) (Cache.put.pre_of_isSome c k v) h
  exact ⟨hpost.1, Cache.put_view hinv hpost⟩

/-- Looking up `k` in a cache that meets the invariant gives a cache that meets it, answers as the
model's get does, and leaves the view the model's get leaves. -/
theorem Cache.lookup_refines {c' : Cache} {k : UInt64} {r : Result Unit UInt64} (hinv : c.Inv)
    (h : c.lookup k = some (r, c')) : c'.Inv ∧ c.view.get k.toNat = ⟨answer r, c'.view⟩ := by
  have hpost :=
    Triple.post_of_eq_some (r, c') (Cache.lookup.spec c k) (Cache.lookup.pre_of_isSome c k) h
  exact ⟨hpost.1, Cache.lookup_view hinv hpost⟩

/-- Clearing any cache gives a cache that meets the invariant with the empty model as its view. -/
theorem Cache.clear_refines {c' : Cache} {u : Unit} (h : c.clear = some (u, c')) :
    c'.Inv ∧ c'.view = [] := by
  have hpost := Triple.post_of_eq_some (u, c') (Cache.clear.spec c) (Cache.clear.pre_of_isSome c) h
  exact ⟨hpost.1, Cache.clear_view hpost⟩

end Millipede.Examples.Lru
