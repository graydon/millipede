module

public import Millipede.Lib.Map
public import Millipede.Lib.Links

/-!
# An LRU cache of a key-value server

`Lru.Cache` caches word values under word keys in 16 slots and evicts the least recently used
entry when a new key finds it full. It joins two containers of `Millipede/Lib`: a `Map UInt64 16`
from each cached key to its slot, and a `Links 16` that orders the used slots from the least
recently used to the most. Each slot holds its key and its value in two arrays, and the slots in use
are the first `used`.

The number of slots used is at most 16 by the ghost field `fits`. The invariant `Cache.Inv` is
stated on the abstract models of the two containers alone, `Map.get` and `Links.toList`, and never
on probes or codes: the slots in the order are the used ones, the map sends a key to a used slot
holding that key, it sends the key of each used slot to that slot, and its size is the number of
slots used. What the cache holds is read through `Cache.get`, the value cached under a key.

`Cache.lookup` reads a key's value and moves its slot to the back of the order. `Cache.put`
updates a cached key, or fills the next unused slot, or, when every slot is used, pops the least
recently used slot from the front of the order, removes its key from the map and reuses it. The
proofs read only the contracts of the containers' operations, so the probing of the map and the
codes of the list never appear in them. `LruServer` serves requests with the cache in another
module.

The contracts of `Cache.lookup` and `Cache.put` also say which slot each one moves, by
`Cache.Placed`: the slot that `Cache.slotFor` picks holds the key and the value and moves to the
back of the order, and every other slot keeps its entry. `LruRefine` derives from this that the
cache behaves as the model of an LRU cache in `LruModel`.
-/

set_option experimental.vcgen true

namespace Millipede.Examples.Lru

open Millipede.Lib

/-- An LRU cache in 16 slots, of which the first `used` hold entries. This is data. -/
public structure Cache where
  /-- the slot of each cached key -/
  index : Map UInt64 16
  /-- the used slots, from the least recently used to the most -/
  order : Links 16
  /-- the key of each used slot -/
  keys : Arr UInt64 16
  /-- the value of each used slot -/
  vals : Arr UInt64 16
  /-- the number of slots used -/
  used : usize
  /-- at most every slot is used -/
  fits : used ≤ 16
  deriving Data

/-- The value cached under key `k`, as a number, as contracts read words. -/
@[expose]
public def Cache.get (c : Cache) (k : Nat) : Option Nat :=
  (c.index.get k).bind fun s => (c.vals[s.toNat]?).map (·.toNat)

/-- The invariant of a cache, over the models of its map and its list: the list holds exactly the
used slots, the map sends a key only to a used slot that holds it and sends each used slot's key to
it, and the map has one entry per used slot. -/
public structure Cache.Inv (c : Cache) : Prop where
  /-- the list is well formed -/
  order : c.order.Inv
  /-- the list holds the used slots -/
  slots : ∀ s, s ∈ c.order.toList ↔ s < c.used
  /-- a key's slot is used and holds the key -/
  key : ∀ k s, c.index.get k = some s → s.toNat < c.used ∧ (c.keys[s.toNat]?).map (·.toNat) = some k
  /-- a used slot's key leads to it -/
  slot : ∀ s : Nat, ∀ h : s < 16, s < c.used → c.index.get c.keys[s].toNat = some (UInt64.ofNat s)
  /-- the map has an entry per used slot -/
  size : c.index.size = c.used

/-- A key's slot holds that key, so two keys with slots have the same slot only if they are one. -/
theorem Cache.Inv.slot_inj {c : Cache} {x y : Nat} {s : UInt64} (hinv : c.Inv)
    (hx : c.index.get x = some s) (hy : c.index.get y = some s) : x = y := by
  have hx2 := (hinv.key x s hx).2
  have hy2 := (hinv.key y s hy).2
  rw [hx2, Option.some.injEq] at hy2
  exact hy2

/-- The key and the value of slot `s`, as numbers. -/
@[expose]
public def Cache.entry (c : Cache) (s : Nat) : Nat × Nat :=
  ((c.keys[s]?.getD 0).toNat, (c.vals[s]?.getD 0).toNat)

/-- The slot that `Cache.put` gives key `k`: the key's own slot when it is cached, the next unused
slot when there is one, and otherwise the least recently used slot, the front of the order. -/
@[expose]
public def Cache.slotFor (c : Cache) (k : Nat) : Nat :=
  match c.index.get k with
  | some s => s.toNat
  | none => if c.used < 16 then c.used else c.order.toList.headD 0

/-- Slot `s` of `c'` holds key `k` and value `v` and has moved to the back of `c`'s order as the
most recently used, and every other slot keeps its entry from `c`. This is proof-only. -/
public structure Cache.Placed (c c' : Cache) (s k v : Nat) : Prop where
  /-- the slot leaves the order and comes back at its end -/
  order : c'.order.toList = c.order.toList.erase s ++ [s]
  /-- the slot holds the key and the value, and the others are as they were -/
  entry : ∀ t, c'.entry t = if t = s then (k, v) else c.entry t

/-- The entries of a cache whose slot `s` took key `k` and value `v`: slot `s` holds them, and the
others are as they were. -/
theorem Cache.entry_set {c c' : Cache} {s : Nat} {k v : UInt64} {h1 h2 : s < 16}
    (hkeys : c'.keys = c.keys.set s k h1) (hvals : c'.vals = c.vals.set s v h2) (t : Nat) :
    c'.entry t = if t = s then (k.toNat, v.toNat) else c.entry t := by
  simp only [Cache.entry, hkeys, hvals, Vector.getElem?_set]
  split <;> rename_i h
  · simp [h]
  · simp [Ne.symm h]

/-- When a cached key's slot takes the value `v` and moves to the back of the order, the key and
`v` are placed in the slot `Cache.slotFor` picks, because the slot already holds the key. -/
theorem Cache.Inv.placed {c c' : Cache} {k s v : UInt64} {hs : s.toNat < 16} (hinv : c.Inv)
    (hk : c.index.get k.toNat = some s) (hkeys : c'.keys = c.keys)
    (hvals : c'.vals = c.vals.set s.toNat v hs)
    (hord : c'.order.toList = c.order.toList.erase s.toNat ++ [s.toNat]) :
    c.Placed c' (c.slotFor k.toNat) k.toNat v.toNat := by
  have hkey : c.keys[s.toNat] = k := by
    have := (hinv.key _ s hk).2
    simp only [Vector.getElem?_eq_getElem hs, Option.map_some, Option.some.injEq] at this
    exact UInt64.toNat_inj.mp this
  simp only [Cache.slotFor, hk]
  exact
    ⟨hord,
      Cache.entry_set (h1 := hs)
        (by
          rw [hkeys, ← hkey]; simp)
        hvals⟩

/-- Writing a value into the slot of key `k` caches it under `k` and changes no other key. -/
theorem Cache.Inv.setVal {c b : Cache} {k : Nat} {s v : UInt64} {hs : s.toNat < 16} (hinv : c.Inv)
    (hk : c.index.get k = some s) (hidx : b.index = c.index)
    (hvals : b.vals = c.vals.set s.toNat v hs) :
    b.get k = some v.toNat ∧ ∀ x, x ≠ k → b.get x = c.get x := by
  refine ⟨by simp [Cache.get, hidx, hvals, hk], fun x hx => ?_⟩
  unfold Cache.get; rw [hidx, hvals]
  cases h : c.index.get x with
  | none => rfl
  | some s' =>
    have : s' ≠ s := fun e => hx (hinv.slot_inj h (e ▸ hk))
    have : s'.toNat ≠ s.toNat := fun e => this (UInt64.toNat_inj.mp e)
    simp [Vector.getElem?_set, Ne.symm this]

/-- Filling the next unused slot with a new key keeps the invariant and caches the key. -/
theorem Cache.Inv.fill {c : Cache} {idx : Map UInt64 16} {ord : Links 16} {k v : UInt64}
    {h1 : c.used < 16} {h2 : c.used < 16} {hf : c.used + 1 ≤ 16} (hinv : c.Inv)
    (hk : c.index.get k.toNat = none)
    (hidx : ∀ x, idx.get x = if x = k.toNat then some (UInt64.ofNat c.used) else c.index.get x)
    (hsize : idx.size = if c.index.get k.toNat = none then c.index.size + 1 else c.index.size)
    (hord : ord.Inv ∧ ord.toList = c.order.toList ++ [c.used]) :
    let c' : Cache :=
      Cache.mk idx ord (c.keys.set c.used k h1) (c.vals.set c.used v h2) (c.used + 1) hf
    c'.Inv ∧
      c'.get k.toNat = some v.toNat ∧
      (c.used < 16 → ∀ x, x ≠ k.toNat → c'.get x = c.get x) ∧
      c.Placed c' (c.slotFor k.toNat) k.toNat v.toNat := by
  intro c'
  have hu : (UInt64.ofNat c.used).toNat = c.used := by
    simp; omega
  refine ⟨⟨hord.1, fun s => ?_, fun x s hs => ?_, fun s hs hsu => ?_, ?_⟩, ?_, fun _ x hx => ?_, ?_⟩
  · simp only [c', hord.2, List.mem_append, List.mem_singleton, hinv.slots]; omega
  · simp only [c', hidx] at hs
    split at hs
    · cases hs; simp [c', *]
    · have := hinv.key x s hs
      have hne : s.toNat ≠ c.used := Nat.ne_of_lt this.1
      simp only [c', Vector.getElem?_set, Ne.symm hne, ↓reduceIte]
      exact ⟨Nat.lt_succ_of_lt this.1, this.2⟩
  · simp only [c', hidx]
    by_cases hsc : s = c.used
    · subst hsc; simp
    · have hlt : s < c.used := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hsu) hsc
      have := hinv.slot s hs hlt
      have hne : c.keys[s].toNat ≠ k.toNat := fun e => by
        rw [e, hk] at this; cases this
      simp [Ne.symm hsc, hne, this]
  · simp [c', hsize, hk, hinv.size]
  · simp [c', Cache.get, hidx, hu]
  · simp only [c', Cache.get, hidx, hx, ↓reduceIte]
    cases h : c.index.get x with
    | none => rfl
    | some s =>
      have hne : s.toNat ≠ c.used := Nat.ne_of_lt (hinv.key x s h).1
      simp [Vector.getElem?_set, Ne.symm hne]
  · -- the next unused slot, which is not in the order, takes the entry
    have hnot : c.used ∉ c.order.toList := fun h => Nat.lt_irrefl _ ((hinv.slots _).mp h)
    simp only [Cache.slotFor, hk, h1, ↓reduceIte]
    exact
      ⟨by simp [c', hord.2, List.erase_of_not_mem hnot],
        Cache.entry_set (h1 := h1) (h2 := h2) rfl rfl⟩

/-- Evicting the least recently used slot `j`, the front of the list, and filling it with a new
key keeps the invariant and caches the key. -/
theorem Cache.Inv.evict {c : Cache} {ord0 ord : Links 16} {idx1 idx2 : Map UInt64 16} {j : Nat}
    {k v : UInt64} {hj : j < 16} {h1 : j < 16} {h2 : j < 16} {hf : c.used ≤ 16} (hinv : c.Inv)
    (hfull : ¬c.used < 16) (hk : c.index.get k.toNat = none)
    (hpop : c.order.toList = j :: ord0.toList)
    (hidx1 : ∀ x, idx1.get x = if x = (c.keys[j]'hj).toNat then none else c.index.get x)
    (hsize1 : idx1.size + 1 = c.index.size)
    (hidx2 : ∀ x, idx2.get x = if x = k.toNat then some (UInt64.ofNat j) else idx1.get x)
    (hsize2 : idx2.size = if idx1.get k.toNat = none then idx1.size + 1 else idx1.size)
    (hord : ord.Inv ∧ ord.toList = ord0.toList ++ [j]) :
    let c' : Cache := Cache.mk idx2 ord (c.keys.set j k h1) (c.vals.set j v h2) c.used hf
    c'.Inv ∧
      c'.get k.toNat = some v.toNat ∧
      (c.used < 16 → ∀ x, x ≠ k.toNat → c'.get x = c.get x) ∧
      c.Placed c' (c.slotFor k.toNat) k.toNat v.toNat := by
  intro c'
  have hjL : j ∈ c.order.toList := hpop ▸ List.mem_cons_self
  have hju : j < c.used := (hinv.slots j).mp hjL
  have hnd := hinv.order.nodup
  rw [hpop, List.nodup_cons] at hnd
  have hj64 : (UInt64.ofNat j).toNat = j := by
    simp; omega
  have hkj : idx1.get k.toNat = none := by
    rw [hidx1]; split <;> simp [hk]
  have hslotj := hinv.slot j hj hju
  refine
    ⟨⟨hord.1, fun s => ?_, fun x s hs => ?_, fun s hs hsu => ?_, ?_⟩, ?_, fun h => absurd h hfull,
      ?_⟩
  · simp only [c', hord.2, ← hinv.slots, hpop, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false]
    exact or_comm
  · simp only [c', hidx2] at hs
    split at hs
    · cases hs; simp [c', *]
    · rw [hidx1] at hs
      split at hs
      · cases hs
      · rename_i hne'
        have hkey := hinv.key x s hs
        have hne : s.toNat ≠ j := fun e => by
          have h2 := hkey.2
          rw [e, Vector.getElem?_eq_getElem hj] at h2
          exact hne' (Option.some.inj h2).symm
        simp only [c', Vector.getElem?_set, Ne.symm hne, ↓reduceIte]
        exact hkey
  · simp only [c', hidx2]
    by_cases hsj : s = j
    · subst hsj; simp
    · have hslot := hinv.slot s hs hsu
      have hne : c.keys[s].toNat ≠ k.toNat := fun e => by
        rw [e, hk] at hslot; cases hslot
      have hne' : c.keys[s].toNat ≠ c.keys[j].toNat := fun e => by
        rw [e, hslotj] at hslot
        have := congrArg UInt64.toNat (Option.some.inj hslot)
        have hs64 : (UInt64.ofNat s).toNat = s := by
          simp; omega
        rw [hj64, hs64] at this
        exact hsj this.symm
      simp [Ne.symm hsj, hne, hidx1, hne', hslot]
  · simp [c', hsize2, hkj, hsize1, hinv.size]
  · simp [c', Cache.get, hidx2, hj64]
  · -- the least recently used slot takes the entry and moves to the back
    simp only [Cache.slotFor, hk, hfull, ↓reduceIte, hpop, List.headD_cons]
    exact ⟨by simp [c', hord.2, hpop], Cache.entry_set (h1 := h1) (h2 := h2) rfl rfl⟩

-- empty the cache, which the server's `init` calls
set_option mp.autoProve false in
public mp def Cache.clear (c : &mut Cache) ensures c'.Inv ∧ ∀ k, c'.get k = none : Unit := do
  Map.clear (&mut c.index)
  Links.clear (&mut c.order)
  c.used := 0

mp prove Cache.clear by
  mp_vcgen
  all_goals
    simp only [Cache.clear.Post, Map.clear.Pre, Map.clear.Post, Links.clear.Pre,
      Links.clear.Post] at *
  all_goals try trivial
  -- an empty map and an empty list with no slot used
  case post =>
    obtain ⟨hm, hm0⟩ := h_clear
    obtain ⟨hl, hl0⟩ := h_clear_2
    refine
      ⟨⟨hl, by simp [hl0], fun k s h => by simp [hm] at h, fun s _ h => by simp at h, by
          simp [hm0]⟩,
        fun k => by simp [Cache.get, hm]⟩

-- move slot `i` to the back of the order, as the most recently used
set_option mp.autoProve false in
public mp def Cache.touch (c : &mut Cache) (i : usize) requires c.Inv ∧ i < c.used ensures
  c'.Inv ∧
    c'.index = c.index ∧
    c'.vals = c.vals ∧ c'.keys = c.keys ∧ c'.order.toList = c.order.toList.erase i ++ [i] :
  Unit := do
  Links.unlink (&mut c.order) i
  Links.pushBack (&mut c.order) i

mp prove Cache.touch by
  mp_vcgen
  all_goals
    simp only [Cache.touch.Pre, Cache.touch.Post, Links.unlink.Pre, Links.unlink.Post,
      Links.pushBack.Pre, Links.pushBack.Post] at *
  all_goals obtain ⟨hinv, hi, hi32⟩ := h_pre
  -- the slot leaves the list and comes back at its end, so the list holds the same slots
  case pre.Millipede.Lib.Links.unlink => exact ⟨hinv.order, (hinv.slots i).mpr hi, hi32⟩
  case pre.Millipede.Lib.Links.pushBack =>
    exact
      ⟨h_unlink.1, Nat.lt_of_lt_of_le hi c.fits, by
        rw [h_unlink.2]; exact (Links.Inv.nodup hinv.order).not_mem_erase, hi32⟩
  case
    post =>
    refine
      ⟨⟨h_pushBack.1, fun s => ?_, hinv.key, hinv.slot, hinv.size⟩, trivial, trivial, trivial, by
        rw [h_pushBack.2, h_unlink.2]⟩
    dsimp only
    rw [h_pushBack.2, h_unlink.2, List.mem_append, List.mem_singleton,
      (Links.Inv.nodup hinv.order).mem_erase_iff, hinv.slots]
    by_cases hs : s = i <;> simp [hs, hi]

/-- When `touch` moves a cached key's slot to the back, the key and its value are placed in the
slot `Cache.slotFor` picks. -/
public theorem Cache.Inv.placed_touch {c c' : Cache} {k s : UInt64} (hinv : c.Inv)
    (hk : c.index.get k.toNat = some s) (hs : s.toNat < 16)
    (ht : Cache.touch.Post c s.toNat () c') :
    c.Placed c' (c.slotFor k.toNat) k.toNat (c'.vals[s.toNat]'hs).toNat :=
  hinv.placed (hs := hs) hk ht.2.2.2.1
    (by
      rw [ht.2.2.1]; simp)
    ht.2.2.2.2

-- the value cached under `k`, which makes `k` the most recently used, or `err` when it is absent
set_option mp.autoProve false in
public mp def Cache.lookup (c : &mut Cache) (k : UInt64) requires c.Inv ensures
  c'.Inv ∧
    (∀ x, c'.get x = c.get x) ∧
    (∀ v, result = ok v → c.get k = some v.toNat) ∧
    (result = err () → c.get k = none) ∧
    (∀ v, result = ok v → c.Placed c' (c.slotFor k) k v.toNat) ∧ (result = err () → c' = c) :
  Result Unit UInt64 := do
  let s :=
    try
      Map.find (&c.index) k
  let i := s.toUsize
  Cache.touch (&mut c) i
  return ok c.vals[i]

mp prove Cache.lookup by
  mp_vcgen
  case pre.Millipede.Lib.Map.find => simp [Map.find.Pre]
  all_goals simp only [Cache.lookup.Pre, Cache.lookup.Post, Cache.touch.Pre, Map.find.Post] at *
  -- a hit moves the key's slot, which the map gives and which is used, to the back of the order
  case post.find_err => simp [Cache.get, h_find.2 h_find_err, h_pre]
  case post.find_ok =>
    have hfk := h_find.1 _ h_find_ok
    have hs16 : _ < 16 := Nat.lt_of_lt_of_le (h_pre.key _ _ hfk).1 c.fits
    have hpl := h_pre.placed_touch hfk hs16 h_touch
    simp only [Cache.touch.Post] at h_touch
    obtain ⟨htinv, hidx, hvals, _hkeys, _hord⟩ := h_touch
    rw [hvals] at hpl
    simp [Cache.get, hfk, hvals, hidx, htinv, Vector.getElem?_eq_getElem hs16, hpl]
  all_goals
    have hslot := h_pre.key _ _ (h_find.1 _ h_find_ok)
    have := c.fits
    try rw [sizeMax_eq] at *
    first
    | omega
    | ( exfalso
        omega)
    | exact ⟨h_pre, hslot.1, by omega⟩

-- cache `v` under `k` as the most recently used; a new key in a full cache evicts the least
-- recently used entry
set_option mp.autoProve false in
public mp def Cache.put (c : &mut Cache) (k v : UInt64) requires c.Inv ensures
  c'.Inv ∧
    c'.get k = some v ∧
    (c.used < 16 → ∀ x, x ≠ k → c'.get x = c.get x) ∧ c.Placed c' (c.slotFor k) k v :
  Unit := do
  match Map.find (&c.index) k with
  | ok s =>
    let i := s.toUsize
    c.vals[i] := v
    Cache.touch (&mut c) i
  | err _ =>
    let mut i := c.used
    if c.used < 16 then
      c.used := c.used + 1
    else
      match Links.popFront (&mut c.order) with
      | err _ =>
        return
      | ok j =>
        match Map.remove (&mut c.index) c.keys[j] with
        | err _ =>
          return
        | ok _ =>
          i := j
    let s := i.toUInt64
    match Map.insert (&mut c.index) k &s with
    | err _ =>
      return
    | ok _ =>
      c.keys[i] := k
    c.vals[i] := v
    Links.pushBack (&mut c.order) i

mp prove Cache.put by
  mp_vcgen
  case pre.Millipede.Lib.Map.find => simp [Map.find.Pre]
  all_goals
    simp only [Cache.put.Pre, Cache.put.Post, Map.find.Post, Cache.touch.Pre, Cache.touch.Post,
      Map.insert.Pre, Map.insert.Post, Map.remove.Pre, Map.remove.Post, Links.pushBack.Pre,
      Links.pushBack.Post, Links.popFront.Pre, Links.popFront.Post, Scalar.toNat_usize,
      Scalar.bound_usize] at *
  all_goals subst_vars
  all_goals
    simp only [reduceCtorEq, false_implies, implies_true, and_true, true_and, forall_const,
      Result.ok.injEq, forall_eq', decide_eq_true_eq] at *
  all_goals have := c.fits
  -- a cached key: its slot takes the value
  case touch.find_ok =>
    have := (h_pre.key _ _ h_find).1
    exact ⟨⟨h_pre.order, h_pre.slots, h_pre.key, h_pre.slot, h_pre.size⟩, this, by omega⟩
  case post.find_ok =>
    obtain ⟨hset, hother⟩ := h_pre.setVal h_find h_touch.2.1 h_touch.2.2.1
    exact
      ⟨h_touch.1, hset, fun _ => hother,
        h_pre.placed h_find h_touch.2.2.2.1 h_touch.2.2.1 h_touch.2.2.2.2⟩
  -- a new key in a cache with a slot unused: the next slot takes it
  case pushBack.find_err.then.insert_ok =>
    exact
      ⟨h_pre.order, by assumption, fun h => absurd ((h_pre.slots _).mp h) (Nat.lt_irrefl _), by
        omega⟩
  case post.find_err.then.insert_ok => exact h_pre.fill h_find h_insert.1 h_insert.2 h_pushBack
  -- a new key in a full cache: the least recently used slot takes it
  case popFront.find_err.else => exact h_pre.order
  case pushBack.find_err.else.popFront_ok.remove_ok.insert_ok =>
    have hnd := h_pre.order.nodup
    rw [h_popFront.2, List.nodup_cons] at hnd
    exact ⟨h_popFront.1, by assumption, hnd.1, by omega⟩
  case post.find_err.else.popFront_ok.remove_ok.insert_ok =>
    exact
      h_pre.evict h_else h_find h_popFront.2 h_remove.1 h_remove.2 h_insert.1 h_insert.2 h_pushBack
  -- the failures cannot happen: the map has room after a removal, the slot's key is in the map
  -- and a full cache's list is not empty
  case post.find_err.then.insert_err =>
    have := h_insert.1.2
    have := h_pre.size
    omega
  case post.find_err.else.popFront_ok.remove_ok.insert_err =>
    have := h_insert.1.2
    have := h_remove.2
    have := h_pre.size
    omega
  case
    post.find_err.else.popFront_ok.remove_err =>
    have hj : _ < c.used := (h_pre.slots _).mp (h_popFront.2 ▸ List.mem_cons_self)
    rw [h_pre.slot _ _ hj] at h_remove
    cases h_remove.1
  case post.find_err.else.popFront_err =>
    have := (h_pre.slots 0).mpr (by omega)
    rw [h_popFront.2.1] at this
    cases this
  -- the bounds of slots and the count of slots used
  all_goals
    exfalso
    try have := (h_pre.key _ _ h_find).1
    try have := (h_pre.slots _).mp (h_popFront.2 ▸ List.mem_cons_self)
    unfold sizeMax at *
    omega

end Millipede.Examples.Lru

mp unit
