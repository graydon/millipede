module

public import Millipede.Examples.Kv.KvProto
public import Millipede.Examples.Lru.LruRefine

/-!
# The store of a key-value server

`Store` keeps up to 16 entries. A key is hashed to a word with FNV-1a, and the LRU cache of
`LruCache` maps the hash to a slot and orders the slots from the least recently used to the most,
so a new key in a full store evicts the least recently used entry. Each slot holds the key, of at
most 16 bytes, and the value, of at most 32, in fixed-size buffers beside the cache, and the cache's
own value of a slot is the value's length. Two keys with one hash share a slot: a read compares the
key it is given with the slot's, and a write gives the slot to the newer key.

The cache has no operation that removes an entry, so a delete marks the slot's length `tombstone`,
which reads as absent, and the slot is freed when it is evicted. Writing the length into the
cache's field directly keeps the cache's invariant, which says nothing of lengths, by
`Cache.Inv.vals`.

`handle` serves one request against the store and is `atomic`: it validates the request against
the configuration first and returns `err` with the status of the refusal before it writes anything,
so a refused request leaves the store and the reply as they were, and its `ensures` clause speaks
only of requests it serves. Every function here keeps the cache's invariant.

The store refines the model of `KvModel`. `Store.view` reads the model's entries from the cache's
order and the slots, and the contracts of `Store.get`, `Store.put` and `Store.del` are the model's
operations on that view. `handle`'s contract is that, with the configuration's limits those of the
model, the model's answer to the request is the store's view afterwards and the response that
`Reply.response` reads from the result and the reply.
-/

set_option experimental.vcgen true

namespace Millipede.Examples.Kv

open Millipede Millipede.Lib Millipede.Examples.Lru

/-- The limits of the store, which the server's `init` sets and nothing changes afterwards. This is
data. -/
public structure Config where
  /-- the longest key, at most 16 -/
  maxKey : UInt64
  /-- the longest value, at most 32 -/
  maxVal : UInt64
  deriving Data

/-- The store: the cache of slots by hash and the key and value of each slot. This is data. -/
public structure Store where
  /-- the slot of each hash, the order of use, and the length of each slot's value -/
  cache : Cache
  /-- the length of each slot's key -/
  klens : Arr UInt8 16
  /-- the key of each slot -/
  keys : Arr (Arr UInt8 16) 16
  /-- the value of each slot -/
  vals : Arr (Arr UInt8 32) 16
  deriving Data

/-- The offset basis of 64-bit FNV-1a, the hash of no bytes. -/
public abbrev hashBasis : UInt64 :=
  14695981039346656037

/-- The prime of 64-bit FNV-1a, which each step multiplies the hash by. -/
public abbrev hashPrime : UInt64 :=
  1099511628211

/-- The length that marks a deleted slot's value. -/
public abbrev tombstone : UInt64 :=
  255

/-- Writing the lengths of a cache keeps its invariant, which says nothing of them. -/
@[grind ←]
public theorem Cache.Inv.vals {c : Cache} {vals : Arr UInt64 16} {h : c.used ≤ 16} (inv : c.Inv) :
    (Cache.mk c.index c.order c.keys vals c.used h).Inv :=
  ⟨inv.order, inv.slots, inv.key, inv.slot, inv.size⟩

/-- The bytes of the first `n` elements of an array, as numbers. -/
@[expose]
public def bytesOf {m : Nat} (a : Arr UInt8 m) (n : Nat) : List Nat :=
  (a.toList.take n).map UInt8.toNat

/-- One step of the hash on words is FNV-1a's step on numbers. -/
public theorem toNat_hashStep (h : UInt64) (b : UInt8) :
    ((h ^^^ b.toUInt64) * 1099511628211).toNat = Spec.fnvStep h.toNat b.toNat := by
  simp [Spec.fnvStep, Spec.fnvPrime, UInt64.toNat_mul, UInt64.toNat_xor]

/-- The first `j + 1` bytes of an array are the first `j` and the byte at `j`. -/
public theorem bytesOf_succ {m j : Nat} (a : Arr UInt8 m) (h : j < m) :
    bytesOf a (j + 1) = bytesOf a j ++ [a[j].toNat] := by simp [bytesOf, List.take_add_one, h]

/-- Arrays whose first `n` bytes agree agree at each index below `n`. -/
public theorem getElem_of_bytesOf_eq {m n j : Nat} {a b : Arr UInt8 m}
    (h : bytesOf a n = bytesOf b n) (hj : j < n) (hm : j < m) : a[j] = b[j] := by
  have := congrArg (·[j]?) h
  simp only [bytesOf, List.getElem?_map, List.getElem?_take, hj, ↓reduceIte, Vector.getElem?_toList,
    hm, getElem?_pos, Option.map_some, Option.some.injEq] at this
  exact UInt8.toNat_inj.mp this

-- the FNV-1a hash of the first `klen` bytes of `key`
set_option mp.autoProve false in
mp def hashKey (key : &Arr UInt8 16) (klen : usize) requires klen ≤ 16 ensures
  result = Spec.fnv (bytesOf key klen) : UInt64 := do
  let mut h : UInt64 := hashBasis
  -- the hash of the bytes of the key before the current one
  for j in 0...<16
      invariant pref _ => h'.toNat = Spec.fnv (bytesOf key (min pref.length klen)) do
    if j < klen then
      h := (h ^^^ key[j].toUInt64) *% hashPrime
  h

mp prove hashKey by
  mp_vcgen
  case loop_entry => rfl
  -- a byte of the key mixes into the hash, and a byte past it leaves the hash as it was
  mp_case loop_step =>
    obtain ⟨rfl, -⟩ := Range.split_usize hsplit
    simp only [List.length_append, List.length_singleton]
    first
    | have hj : pref.length < klen := by simp_all
      rw [toNat_hashStep, hinv, Nat.min_eq_left (Nat.succ_le_of_lt hj),
        Nat.min_eq_left (Nat.le_of_lt hj), bytesOf_succ key ‹_›, Spec.fnv_append]
    | have hj : klen ≤ pref.length := by simp_all
      rw [hinv, Nat.min_eq_right hj, Nat.min_eq_right (by omega)]
  mp_case loop_exit =>
    simp only [hashKey.Pre, hashKey.Post, Range.toList] at *
    simp_all [Nat.min_eq_right]
  all_goals
    first
    | contradiction
    | (have := Range.split_usize hsplit; omega)

-- whether the first `n` bytes of `a` and `b` are equal
set_option mp.autoProve false in
mp def keyEq (a : &Arr UInt8 16) (b : &Arr UInt8 16) (n : usize) requires n ≤ 16 ensures
  (result = true ↔ bytesOf a n = bytesOf b n) : Bool := do
  -- the bytes before the current one agree, until one differs
  for j in 0...<16
      invariant pref _ =>
      (result = none → bytesOf a (min pref.length n) = bytesOf b (min pref.length n)) ∧
        ∀ r, result = some r → r = false ∧ bytesOf a n ≠ bytesOf b n do
    if j < n then
      if a[j] != b[j] then
        return false
  true

mp prove keyEq by
  mp_vcgen
  case loop_entry => simp [bytesOf]
  mp_case loop_step =>
    obtain ⟨rfl, hlen⟩ := Range.split_usize hsplit
    obtain ⟨hleft, hnone, -⟩ := hinv
    simp only [List.length_append, List.length_singleton]
    first
    -- a byte differs, so the prefixes differ
    | have hne : a[pref.length] ≠ b[pref.length] := by simp_all
      have hj : pref.length < n := by simp_all
      exact
        ⟨by simp, by simp, fun r hr => ⟨by simp_all, fun h => hne (getElem_of_bytesOf_eq h hj ‹_›)⟩⟩
    -- the bytes agree, or the byte is past the prefix
    | refine ⟨by simp, fun _ => ?_, by simp⟩
      have heq := hnone (hleft (by simp))
      by_cases hj : pref.length < n
      · have hab : a[pref.length]'(by omega) = b[pref.length]'(by omega) := by simp_all
        rw [Nat.min_eq_left hj, Nat.min_eq_left (Nat.le_of_lt hj)] at *
        rw [bytesOf_succ a (by omega), bytesOf_succ b (by omega), heq, hab]
      · rw [Nat.min_eq_right (by omega)] at heq ⊢
        exact heq
  mp_case loop_exit =>
    simp only [keyEq.Pre, keyEq.Post, Range.toList] at *
    simp_all [Nat.min_eq_right]
  all_goals
    first
    | contradiction
    | (have := Range.split_usize hsplit; omega)

/-- What slot `t` of a store binds its hash to: the slot's key and value, when the cache's length
of the slot is a value's and the key's length fits its buffer, and nothing otherwise, as after a
delete. -/
@[expose]
public def Store.binding (s : Store) (t : Nat) : Spec.Binding :=
  if h : t < 16 then
    if (s.cache.vals[t]).toNat ≤ 32 ∧ (s.klens[t]).toNat ≤ 16 then
      some (bytesOf s.keys[t] s.klens[t].toNat, bytesOf s.vals[t] s.cache.vals[t].toNat)
    else none
  else none

/-- The model a store stands for: the entries of the cache's slots in its order, each the slot's
hash and binding. -/
@[expose]
public def Store.view (s : Store) : Lru.Model Spec.Binding :=
  s.cache.viewOf s.binding

/-- The first `n` bytes of an array of `m` are `min n m` bytes. -/
@[simp]
public theorem length_bytesOf {m n : Nat} (a : Arr UInt8 m) : (bytesOf a n).length = min n m := by
  simp [bytesOf]

/-- The view answers a hash the cache has no slot for with nothing. -/
public theorem Store.lookup_view_none {s : Store} {h : Nat} (hinv : s.cache.Inv)
    (hk : s.cache.index.get h = none) : s.view.lookup h = none := by
  rw [Store.view, hinv.lookup_viewOf, hk]; rfl

/-- The view answers a hash with the binding of its slot. -/
public theorem Store.lookup_view {s : Store} {h p : Nat} (hinv : s.cache.Inv)
    (hk : (s.cache.index.get h).map UInt64.toNat = some p) :
    s.view.lookup h = some (s.binding p) := by
  rw [Store.view, hinv.lookup_viewOf]
  cases hs : s.cache.index.get h <;> simp_all

/-- A slot that fails one of the tests of `Store.get` binds no value to the key: its length is a
tombstone's, its key's length differs, or its key's bytes do. -/
public theorem Store.binding_ne {s : Store} {p klen : Nat} {key : Arr UInt8 16} (hp : p < 16)
    (hklen : klen ≤ 16)
    (hfail :
      32 < s.cache.vals[p].toNat ∨
        s.klens[p].toNat ≠ klen ∨ bytesOf s.keys[p] klen ≠ bytesOf key klen)
    (v : List Nat) : s.binding p ≠ some (bytesOf key klen, v) := by
  simp only [Store.binding, hp, ↓reduceDIte]
  split
  · intro he
    simp only [Option.some.injEq, Prod.mk.injEq] at he
    have hlen := congrArg List.length he.1
    simp only [length_bytesOf] at hlen
    have hk : s.klens[p].toNat = klen := by omega
    rcases hfail with h | h | h
    · omega
    · exact h hk
    · exact h (hk ▸ he.1)
  · simp

/-- The slot the cache gives hash `h`, if it gives one, fails a test by which `Store.get` and
`Store.del` find the key of bytes `key` and length `klen`: its length is a tombstone's, or its key's
length or bytes differ. -/
@[expose]
public def Store.Misses (s : Store) (h klen : Nat) (key : Arr UInt8 16) : Prop :=
  ∀ p,
    (s.cache.index.get h).map UInt64.toNat = some p →
      ∀ hp : p < 16,
        32 < s.cache.vals[p].toNat ∨
          s.klens[p].toNat ≠ klen ∨ bytesOf s.keys[p] klen ≠ bytesOf key klen

/-- When the slot of a hash misses a key, the view binds the hash to no value of the key. -/
public theorem Store.lookup_ne {s : Store} {h klen : Nat} {key : Arr UInt8 16} (hinv : s.cache.Inv)
    (hklen : klen ≤ 16) (hmiss : s.Misses h klen key) (v : List Nat) :
    s.view.lookup h ≠ some (some (bytesOf key klen, v)) := by
  cases hs : s.cache.index.get h with
  | none => simp [Store.lookup_view_none hinv hs]
  | some
    w =>
    have hp16 : w.toNat < 16 := by
      have := (hinv.key _ w hs).1; have := s.cache.fits; omega
    rw [Store.lookup_view hinv (h := h) (p := w.toNat) (by simp [hs])]
    simpa using Store.binding_ne hp16 hklen (hmiss _ (by simp [hs]) hp16) v

/-- A read whose hash's slot misses the key changes nothing and answers that the key is
missing. -/
public theorem Store.get_miss {s : Store} {h klen : Nat} {key : Arr UInt8 16} (hinv : s.cache.Inv)
    (hklen : klen ≤ 16) (hmiss : s.Misses h klen key) :
    Spec.getAt s.view h (bytesOf key klen) = ⟨s.view, Spec.Status.missing, []⟩ := by
  unfold Spec.getAt
  split
  · next v he =>
      split
      · next hk =>
          subst hk; exact absurd he (Store.lookup_ne hinv hklen hmiss v)
      · rfl
  · rfl

/-- A delete whose hash's slot misses the key changes nothing and answers that the key is
missing. -/
public theorem Store.del_miss {s : Store} {h klen : Nat} {key : Arr UInt8 16} (hinv : s.cache.Inv)
    (hklen : klen ≤ 16) (hmiss : s.Misses h klen key) :
    Spec.delAt s.view h (bytesOf key klen) = ⟨s.view, Spec.Status.missing, []⟩ := by
  unfold Spec.delAt
  split
  · next v he =>
      split
      · next hk =>
          subst hk; exact absurd he (Store.lookup_ne hinv hklen hmiss v)
      · rfl
  · rfl

/-- A slot that passes the tests of `Store.get` binds the key to the slot's value. -/
theorem Store.binding_pass {s : Store} {klen p : Nat} {key : Arr UInt8 16} (hp : p < 16)
    (hpass :
      s.cache.vals[p].toNat ≤ 32 ∧
        s.klens[p].toNat = klen ∧ klen ≤ 16 ∧ bytesOf s.keys[p] klen = bytesOf key klen) :
    s.binding p = some (bytesOf key klen, bytesOf s.vals[p] s.cache.vals[p].toNat) := by
  obtain ⟨h32, hkl, hk16, heq⟩ := hpass
  simp only [Store.binding, hp, ↓reduceDIte, h32, hkl, hk16, heq, and_self, ↓reduceIte]

/-- A delete whose hash's slot passes the tests marks the slot's length a tombstone, which unbinds
the hash's entry in place. -/
public theorem Store.del_hit {s : Store} {h klen p : Nat} {key : Arr UInt8 16} (hinv : s.cache.Inv)
    (hk : (s.cache.index.get h).map UInt64.toNat = some p) (hp : p < 16)
    (hpass :
      s.cache.vals[p].toNat ≤ 32 ∧
        s.klens[p].toNat = klen ∧ klen ≤ 16 ∧ bytesOf s.keys[p] klen = bytesOf key klen) :
    Spec.delAt s.view h (bytesOf key klen) =
      ⟨({ s with cache := { s.cache with vals := s.cache.vals.set p tombstone hp } } : Store).view,
        Spec.Status.ok, []⟩ := by
  obtain ⟨w, hw, rfl⟩ : ∃ w, s.cache.index.get h = some w ∧ w.toNat = p := by
    cases hs : s.cache.index.get h <;> simp_all
  have hb := Store.binding_pass hp hpass
  -- the tombstone unbinds the slot and leaves every other slot's binding
  let s' : Store :=
    { s with cache := { s.cache with vals := s.cache.vals.set w.toNat tombstone hp } }
  have hnone : s'.binding w.toNat = none := by simp [s', Store.binding, hp, tombstone]
  have hu :=
    hinv.viewOf_update hw (g := s.binding) (g' := s'.binding) fun t ht => by
      simp only [s', Store.binding]
      split
      · simp [Vector.getElem_set_ne _ _ (Ne.symm ht)]
      · rfl
  rw [hnone] at hu
  have hview : s'.view = s.view.map fun e => if e.1 = h then (h, none) else e := hu
  show Spec.delAt s.view h (bytesOf key klen) = ⟨s'.view, Spec.Status.ok, []⟩
  rw [hview]
  simp [Spec.delAt, Store.lookup_view hinv (h := h) (p := w.toNat) (by simp [hw]), hb]

/-- A read of a key that its hash's slot binds answers the key's value and moves the slot to the
back, as `Cache.touch` does. -/
public theorem Store.getAt_hit {s : Store} {c' : Cache} {h : Nat} {w : UInt64} {k v : List Nat}
    (hinv : s.cache.Inv) (hk : s.cache.index.get h = some w) (hb : s.binding w.toNat = some (k, v))
    (ht : Cache.touch.Post s.cache w.toNat () c') :
    Spec.getAt s.view h k = ⟨({ s with cache := c' } : Store).view, Spec.Status.ok, v⟩ := by
  have hview : ({ s with cache := c' } : Store).view = (s.view.get h).after := by
    have hb' : ({ s with cache := c' } : Store).binding = s.binding := by
      funext t; simp [Store.binding, ht.2.2.1]
    rw [Store.view, hb', hinv.touch_viewOf hk ht]
    rfl
  rw [hview]
  simp [Spec.getAt, Store.lookup_view hinv (h := h) (p := w.toNat) (by simp [hk]), hb]

/-- A read whose hash's slot passes the tests of `Store.get` answers the slot's value and moves the
slot to the back. -/
public theorem Store.get_hit {s : Store} {c' : Cache} {h klen p : Nat} {key : Arr UInt8 16}
    (hinv : s.cache.Inv) (hk : (s.cache.index.get h).map UInt64.toNat = some p) (hp : p < 16)
    (hpass :
      s.cache.vals[p].toNat ≤ 32 ∧
        s.klens[p].toNat = klen ∧ klen ≤ 16 ∧ bytesOf s.keys[p] klen = bytesOf key klen)
    (ht : Cache.touch.Post s.cache p () c') :
    Spec.getAt s.view h (bytesOf key klen) =
      ⟨({ s with cache := c' } : Store).view, Spec.Status.ok,
        bytesOf s.vals[p] s.cache.vals[p].toNat⟩ := by
  obtain ⟨w, hw, rfl⟩ : ∃ w, s.cache.index.get h = some w ∧ w.toNat = p := by
    cases hs : s.cache.index.get h <;> simp_all
  exact Store.getAt_hit hinv hw (Store.binding_pass hp hpass) ht

/-- A slot that keeps its entry keeps the cache's length of its value. -/
theorem Cache.entry_vals {c c' : Cache} {t : Nat} (ht : t < 16) (he : c'.entry t = c.entry t) :
    c'.vals[t].toNat = c.vals[t].toNat := by
  have := congrArg Prod.snd he
  simpa [Cache.entry, Vector.getElem?_eq_getElem ht] using this

/-- A put of key bytes `key` and value bytes `val` under hash `h` binds them in the slot the cache's
put picks, the slot the map then sends the hash to, and moves the view as the model's put does. -/
public theorem Store.put_view {s : Store} {c' : Cache} {h : UInt64} {klen vlen i : Nat}
    {key : Arr UInt8 16} {val : Arr UInt8 32} (hinv : s.cache.Inv) (hfit : klen ≤ 16 ∧ vlen ≤ 32)
    {u : Unit} (hput : Cache.put.Post s.cache h (UInt64.ofNat vlen) u c')
    (hk : (c'.index.get h.toNat).map UInt64.toNat = some i) (hi : i < 16) :
    ({ cache := c', klens := s.klens.set i (UInt8.ofNat klen) hi, keys := s.keys.set i key hi,
       vals := s.vals.set i val hi } :
          Store).view =
      Spec.putAt s.view h.toNat (bytesOf key klen) (bytesOf val vlen) := by
  have hp := hput.2.2.2
  have hv : (UInt64.ofNat vlen).toNat = vlen := by
    simp; omega
  rw [hv] at hp
  -- the map sends the hash to the slot the put picked
  obtain ⟨w, hw, rfl⟩ : ∃ w, c'.index.get h.toNat = some w ∧ w.toNat = i := by
    cases hs : c'.index.get h.toNat <;> simp_all
  have hmem : s.cache.slotFor h.toNat ∈ c'.order.toList := by simp [hp.order]
  have hslot : s.cache.slotFor h.toNat = w.toNat := (hput.1.key_iff hmem hw).mp (by simp [hp.entry])
  unfold Store.view Spec.putAt
  rw [Cache.put_viewOf hinv hp (g := s.binding) fun t ht => ?_, hslot]
  · -- the slot binds the key and the value
    have hvals : c'.vals[w.toNat].toNat = vlen := by
      have := congrArg Prod.snd (hp.entry (s.cache.slotFor h.toNat))
      simpa [Cache.entry, ← hslot, Vector.getElem?_eq_getElem (hslot ▸ hi)] using this
    have hkl : (UInt8.ofNat klen).toNat = klen := by
      simp; omega
    simp [Store.binding, hi, hvals, hkl, hfit.1, hfit.2]
  · -- every other slot keeps its binding
    simp only [Store.binding]
    split
    · next ht16 =>
        have hne : t ≠ w.toNat := hslot ▸ ht
        have hvt := Cache.entry_vals ht16 (by simpa [ht] using hp.entry t)
        simp [hvt, Vector.getElem_set_ne _ _ (Ne.symm hne)]
    · rfl

-- empty the store, which the server's `init` calls
set_option mp.autoProve false in
public mp def Store.clear (s : &mut Store) ensures s'.cache.Inv ∧ s'.view = [] : Unit := do
  Cache.clear (&mut s.cache)

mp prove Store.clear by
  mp_vcgen
  case pre => trivial
  case post => exact ⟨‹Cache.clear.Post _ _ _›.1, Cache.clear_viewOf ‹_› _⟩

-- the slot the cache gives the hash `h`, or `err` when it gives none
set_option mp.autoProve false in
mp def slotOf (c : &Cache) (h : UInt64) requires c.Inv ensures
  (∀ i, result = ok i → (c.index.get h).map UInt64.toNat = some i ∧ i < c.used) ∧
    (result = err () → c.index.get h = none) :
  Result Unit usize := do
  let w :=
    try
      Map.find (&c.index) h
  return ok w.toUsize

mp prove slotOf by
  mp_vcgen
  case pre => trivial
  -- the map sends the hash only to a used slot, and at most 16 slots are used
  mp_case post =>
    obtain ⟨hok, herr⟩ := ‹Map.find.Post _ _ _›
    subst_vars
    first
    | have hw := hok _ rfl
      exact
        ⟨fun i hi => by
          cases hi; exact ⟨by simp [hw], (Cache.Inv.key ‹_› _ _ hw).1⟩, by simp⟩
    | exact ⟨by simp, fun _ => herr rfl⟩
  mp_case obligation =>
    first
    | contradiction
    | have hw := (‹Map.find.Post _ _ _›).1 _ ‹_ = ok _›
      have := (Cache.Inv.key ‹_› _ _ hw).1
      have := Cache.fits c
      unfold sizeMax at *
      omega

-- read the value of `key`, of length `klen` and hash `h`, into `rep`, and make its slot the most
-- recently used, or answer that the store has none
set_option mp.autoProve false in
mp def Store.get (s : &mut Store) (h : UInt64) (key : &Arr UInt8 16) (klen : usize)
  (rep : &mut Reply) requires s.cache.Inv ∧ klen ≤ 16 ∧ rep.vlen ≤ valMax ensures
  s'.cache.Inv ∧
    rep'.vlen ≤ valMax ∧
    Spec.getAt s.view h (bytesOf key klen) =
      ⟨s'.view, rep'.status.toNat, bytesOf rep'.val rep'.vlen⟩ :
  Unit := do
  rep.status := statusMissing
  rep.vlen := 0
  match slotOf (&s.cache) h with
  | err _ =>
    return
  | ok i =>
    let len := s.cache.vals[i]
    if len > 32 || s.klens[i].toUsize != klen then
      return
    let stored := s.keys[i]
    if !keyEq (&stored) (&key) klen then
      return
    Cache.touch (&mut s.cache) i
    rep.val := s.vals[i]
    rep.vlen := len.toUsize
    rep.status := statusOk

mp prove Store.get by
  mp_vcgen
  all_goals
    simp only [Store.get.Pre, Store.get.Post, slotOf.Pre, slotOf.Post, keyEq.Pre, keyEq.Post,
      Cache.touch.Pre, decide_eq_true_eq, bne_iff_ne, ne_eq, Bool.not_eq_eq_eq_not, Bool.not_true,
      UInt64.lt_iff_toNat_lt, UInt64.reduceToNat] at *
  all_goals mp_split_hyps
  all_goals try subst_vars
  all_goals
    first
    | contradiction
    | assumption
    | exact ⟨‹_›, ‹_›⟩
    | exact ⟨‹_›, ‹_›, ‹_›⟩
    | skip
  -- a hash with no slot, or a slot that fails a test, answers that the key is missing
  all_goals
    try
      refine ⟨‹_›, by simp, (Store.get_miss ‹_› ‹_› ?_).trans (by simp [bytesOf])⟩
      intro p hp hp16
      grind
  -- a slot that passes the tests is used, answers its value and moves to the back
  all_goals
    first
    | (exfalso; apply ‹¬(_ ∧ _)›; exact ⟨‹_›, ‹_›, ‹_›⟩)
    | have hk := ‹∀ i, ok _ = ok i → _ ∧ _› _ rfl
      first
      | exact ⟨‹_›, hk.2, by omega⟩
      | obtain ⟨⟩ := ‹PUnit›
        refine ⟨(‹Cache.touch.Post _ _ _ _›).1, by omega, Store.get_hit ‹_› hk.1 ‹_› ?_ ‹_›⟩
        grind
      | exfalso; have := s.cache.fits; unfold sizeMax at *; omega

-- give `key`, of length `klen` and hash `h`, the first `vlen` bytes of `val` as its value
set_option mp.autoProve false in
mp def Store.put (s : &mut Store) (h : UInt64) (key : &Arr UInt8 16) (klen : usize)
  (val : &Arr UInt8 32) (vlen : usize) requires s.cache.Inv ∧ klen ≤ 16 ∧ vlen ≤ 32 ensures
  s'.cache.Inv ∧ s'.view = Spec.putAt s.view h (bytesOf key klen) (bytesOf val vlen) : Unit := do
  Cache.put (&mut s.cache) h vlen.toUInt64
  match slotOf (&s.cache) h with
  | err _ =>
    return
  | ok i =>
    s.klens[i] := klen.toUInt8
    s.keys[i] := key
    s.vals[i] := val

mp prove Store.put by
  mp_vcgen
  all_goals simp only [Store.put.Pre, Store.put.Post, Cache.put.Pre, slotOf.Pre, slotOf.Post] at *
  all_goals mp_split_hyps
  all_goals try subst_vars
  all_goals
    first
    | assumption
    | (exfalso; apply ‹¬(_ ∧ _)›; exact ⟨‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩)
    | exact (‹Cache.put.Post _ _ _ _ _›).1
    -- the map sends the hash to a slot, whose key and value are written
    | have hk := ‹∀ i, ok _ = ok i → _ ∧ _› _ rfl
      first
      |
        exact
          ⟨(‹Cache.put.Post _ _ _ _ _›).1,
            Store.put_view ‹_› ⟨‹_›, ‹_›⟩ ‹Cache.put.Post _ _ _ _ _› hk.1 _⟩
      | exfalso; have := (‹Cache.put.Post _ _ _ _ _›).1; have := Cache.fits ‹Cache›; omega
    -- the put caches the hash, so the map has a slot for it
    | exfalso
      have hget := (‹Cache.put.Post _ _ _ _ _›).2.1
      simp [Cache.get, ‹_ = err () → _› rfl] at hget
    | exfalso; unfold sizeMax at *; omega

-- delete the value of `key`, of length `klen` and hash `h`, and say whether it had one
set_option mp.autoProve false in
mp def Store.del (s : &mut Store) (h : UInt64) (key : &Arr UInt8 16) (klen : usize) requires
  s.cache.Inv ∧ klen ≤ 16 ensures
  s'.cache.Inv ∧
    Spec.delAt s.view h (bytesOf key klen) =
      ⟨s'.view, if result then Spec.Status.ok else Spec.Status.missing, []⟩ :
  Bool := do
  match slotOf (&s.cache) h with
  | err _ =>
    return false
  | ok i =>
    if s.cache.vals[i] > 32 || s.klens[i].toUsize != klen then
      return false
    let stored := s.keys[i]
    if !keyEq (&stored) (&key) klen then
      return false
    s.cache.vals[i] := tombstone
    return true

mp prove Store.del by
  mp_vcgen
  all_goals
    simp only [Store.del.Pre, Store.del.Post, slotOf.Pre, slotOf.Post, keyEq.Pre, keyEq.Post,
      decide_eq_true_eq, bne_iff_ne, ne_eq, Bool.not_eq_eq_eq_not, Bool.not_true,
      UInt64.lt_iff_toNat_lt, UInt64.reduceToNat, Bool.false_eq_true, ↓reduceIte] at *
  all_goals mp_split_hyps
  all_goals try subst_vars
  all_goals
    first
    | contradiction
    | assumption
    | exact ⟨‹_›, ‹_›⟩
    | exact ⟨‹_›, ‹_›, ‹_›⟩
    | skip
  -- a hash with no slot, or a slot that fails a test, deletes nothing
  all_goals
    try
      refine ⟨‹_›, Store.del_miss ‹_› ‹_› ?_⟩
      intro p hp hp16
      grind
  -- a slot that passes the tests is marked a tombstone, which leaves the cache's invariant
  all_goals
    first
    | (exfalso; apply ‹¬(_ ∧ _)›; exact ⟨‹_›, ‹_›, ‹_›⟩)
    | have hk := ‹∀ i, ok _ = ok i → _ ∧ _› _ rfl
      first
      | have hinv : s.cache.Inv := ‹_›
        refine
          ⟨⟨hinv.order, hinv.slots, hinv.key, hinv.slot, hinv.size⟩, Store.del_hit hinv hk.1 ‹_› ?_⟩
        grind
      | exfalso; have := s.cache.fits; omega

/-- Writing the next byte of `e` over a list that holds `e`'s first `n` bytes from `off` holds its
first `n + 1`. -/
theorem set_spliced {α : Type} {l e : List α} {off n : Nat} (hn : n < e.length)
    (hl : off + n < l.length) :
    (l.take off ++ e.take n ++ l.drop (off + n)).set (off + n) e[n] =
      l.take off ++ e.take (n + 1) ++ l.drop (off + n + 1) := by
  have hlen : (l.take off ++ e.take n).length = off + n := by
    simp [List.length_take]; omega
  rw [List.set_append_right _ _ (by omega), hlen, Nat.sub_self, List.drop_eq_getElem_cons hl,
    List.set_cons_zero, List.take_add_one, List.getElem?_eq_getElem hn]
  simp only [Option.toList, List.append_assoc, List.singleton_append]

-- write `v` big-endian into the eight bytes of `val` from `off`
set_option mp.autoProve false in
mp def putBE8 (val : &mut Arr UInt8 32) (off : usize) (v : UInt64) requires off ≤ 24 ensures
  val'.toList = val.toList.take off ++ encodeBE 8 v ++ val.toList.drop (off + 8) : Unit := do
  let b := BE8.of v
  -- the bytes of `v` before the current one are written after the first `off`
  for j in 0...<8
      invariant pref _ =>
      val'.toList =
        val.toList.take off ++ (encodeBE 8 v.toNat).take pref.length ++
          val.toList.drop (off + pref.length) do
    val[off + j] := b.bytes[j]

mp prove putBE8 by
  mp_vcgen
  case loop_entry => simp
  mp_case loop_step =>
    obtain ⟨rfl, -⟩ := Range.split_usize hsplit
    have he : r.bytes.toList = encodeBE 8 v.toNat := ‹BE8.of.Post _ _›
    have h8 : (encodeBE 8 v.toNat).length = 8 := by simp [encodeBE]
    have hj : r.bytes[pref.length] = (encodeBE 8 v.toNat)[pref.length]'(by omega) := by simp [← he]
    rw [Vector.toList_set, hinv, hj, List.length_append, List.length_singleton]
    exact
      set_spliced _
        (by
          simp; omega)
  mp_case loop_exit =>
    have h8 : (encodeBE 8 v.toNat).length = 8 := by simp [encodeBE]
    simp only [putBE8.Post, Range.toList] at *
    simp only [Scalar.toNat, List.length_map, List.length_range', id, Nat.sub_zero] at hinv
    rw [hinv, List.take_of_length_le (Nat.le_of_eq h8)]
  all_goals
    first
    | trivial
    | contradiction
    | ( have := Range.split_usize hsplit
        try simp only [putBE8.Pre, Scalar.toNat, Scalar.bound, id, sizeMax] at *
        omega)

/-- The response to the request of identifier `id` that `handle` gives by its result `r` and its
reply `rep`: the reply's status and value when it serves the request, and the status it refuses the
request with and no value otherwise. -/
@[expose]
public def Reply.response (r : Result UInt8 Unit) (rep : Reply) (id : Nat) : Spec.Response :=
  match r with
  | ok _ => ⟨rep.status.toNat, id, bytesOf rep.val rep.vlen⟩
  | err e => ⟨e.toNat, id, []⟩

-- serve the request `q`, whose statistics are `served`, the requests served before it, and the
-- slots in use, writing the reply into `rep`; refuse a request that the configuration does not
-- allow with `err` and its status before writing anything. Under the configuration of the model,
-- the store's view and the response are the model's.
set_option mp.autoProve false in
public mp def atomic handle (s : &mut Store) (q : &Request) (cfg : &Config) (served : UInt64)
  (rep : &mut Reply) requires
  s.cache.Inv ∧
    q.klen ≤ keyMax ∧
    q.vlen ≤ valMax ∧ rep.vlen ≤ valMax ∧ cfg.maxKey.toNat ≤ 16 ∧ cfg.maxVal.toNat ≤ 32 ensures
  (∀ u, result = ok u → s'.cache.Inv) ∧
    rep'.vlen ≤ valMax ∧
    (cfg.maxKey.toNat = 16 →
      cfg.maxVal.toNat = 32 →
      (⟨s.view, served⟩ : Spec.Model).answer q.spec =
        ⟨⟨s'.view, served⟩, Reply.response result rep' q.id.toNat⟩) :
  Result UInt8 Unit := do
  let op := q.op
  if op == opStats || op == opQuit then
    if q.klen != 0 || q.vlen != 0 then
      return err statusBad
    rep.status := statusOk
    rep.vlen := 0
    if op == opStats then
      putBE8 (&mut rep.val) 0 served
      putBE8 (&mut rep.val) 8 s.cache.used.toUInt64
      rep.vlen := 16
    return ok ()
  if op == 0 || op > opDel then
    return err statusBad
  if q.klen == 0 || q.klen.toUInt64 > cfg.maxKey then
    return err statusBad
  if op != opPut && q.vlen != 0 then
    return err statusBad
  if q.vlen.toUInt64 > cfg.maxVal then
    return err statusBad
  let h := hashKey (&q.key) q.klen
  if op == opGet then
    Store.get (&mut s) h (&q.key) q.klen (&mut rep)
  else if op == opPut then
    Store.put (&mut s) h (&q.key) q.klen (&q.val) q.vlen
    rep.status := statusOk
    rep.vlen := 0
  else
    let found := Store.del (&mut s) h (&q.key) q.klen
    rep.status := if found then statusOk else statusMissing
    rep.vlen := 0
  return ok ()

/-- The key of a request is empty exactly when its length is 0. -/
theorem key_eq_nil {q : Request} (hk : q.klen ≤ keyMax) :
    bytesOf q.key q.klen = [] ↔ q.klen = 0 := by
  have : q.klen ≤ 16 := hk
  simp [bytesOf]

/-- The value of a request is empty exactly when its length is 0. -/
theorem val_eq_nil {q : Request} (hv : q.vlen ≤ valMax) :
    bytesOf q.val q.vlen = [] ↔ q.vlen = 0 := by
  have : q.vlen ≤ 32 := hv
  simp [bytesOf]

/-- `encodeBE w` gives `w` bytes. -/
@[simp]
public theorem length_encodeBE (w v : Nat) : (encodeBE w v).length = w := by
  induction w generalizing v <;> simp_all [encodeBE]

/-- No bytes of an array are none. -/
@[simp]
public theorem bytesOf_zero {m : Nat} (a : Arr UInt8 m) : bytesOf a 0 = [] := by simp [bytesOf]

/-- The view of a store has an entry per used slot. -/
theorem Store.length_view {s : Store} (hinv : s.cache.Inv) : s.view.length = s.cache.used :=
  hinv.length_viewOf

/-- The request a `Request` holds is its opcode, its identifier, its key and its value. -/
theorem spec_eq (q : Request) :
    q.spec = ⟨q.op.toNat, q.id.toNat, bytesOf q.key q.klen, bytesOf q.val q.vlen⟩ :=
  rfl

mp prove handle by
  mp_vcgen
  all_goals
    simp only [handle.Pre, putBE8.Pre, putBE8.Post, hashKey.Pre, hashKey.Post, Store.get.Pre,
      Store.get.Post, Store.put.Pre, Store.put.Post, Store.del.Pre, Store.del.Post, beq_iff_eq,
      bne_iff_ne, ne_eq, decide_eq_true_eq] at *
  all_goals mp_split_hyps
  all_goals try subst_vars
  -- a path that serves the request keeps the invariant, and each path's tests are the model's
  all_goals
    try
      (refine
          ⟨by simp_all, by
            simp_all; try omega, fun hk hv => ?_⟩)
  all_goals try simp only [← UInt8.toNat_inj, UInt8.lt_iff_toNat_lt, UInt8.reduceToNat] at *
  all_goals
    try (
        have hk16 : q.klen ≤ 16 := by omega
        have hv32 : q.vlen ≤ 32 := by omega
        rw [spec_eq]
        simp_all [Spec.Model.answer, Reply.response, key_eq_nil hk16, val_eq_nil hv32,
          UInt64.lt_iff_toNat_lt, Nat.mod_eq_of_lt (show q.klen < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt (show q.vlen < 2 ^ 64 by omega)])
  -- the statistics are the count of requests served and the length of the view
  all_goals
    try (
        have hl := Store.length_view ‹s.cache.Inv›
        have := s.cache.fits
        simp only [not_true_eq_false, hl,
          Nat.mod_eq_of_lt (show s.cache.used < 2 ^ 64 by omega)] at *
        simp_all [bytesOf]
        simp only [← List.append_assoc]
        rw [List.take_left' (by simp)])
  -- the remaining goals are the bounds of the callees' arguments, and paths that cannot be taken
  all_goals
    have : q.klen ≤ 16 := by omega
    have : q.vlen ≤ 32 := by omega
    have := s.cache.fits
    try unfold sizeMax at *
    first
    | contradiction
    | omega
    | exact ⟨‹_›, by omega⟩
    | exact ⟨‹_›, by omega, by omega⟩
    | (intro; omega)
    | (exfalso; apply ‹¬(_ ∧ _)›; exact ⟨‹_›, ‹_›, ‹_›⟩)

end Millipede.Examples.Kv

mp unit
