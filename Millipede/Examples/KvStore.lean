module

public import Millipede.Examples.KvProto
public import Millipede.Examples.LruCache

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
only of requests it serves. Every function here keeps the cache's invariant, which is all the
server's proofs need of the store.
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

/-- The length that marks a deleted slot's value. -/
public abbrev tombstone : UInt64 := 255

/-- Writing the lengths of a cache keeps its invariant, which says nothing of them. -/
@[grind ←] public theorem Cache.Inv.vals {c : Cache} {vals : Arr UInt64 16} {h : c.used ≤ 16}
    (inv : c.Inv) : (Cache.mk c.index c.order c.keys vals c.used h).Inv :=
  ⟨inv.order, inv.slots, inv.key, inv.slot, inv.size⟩

-- the FNV-1a hash of the first `klen` bytes of `key`
mp def hashKey (key : &Arr UInt8 16) (klen : usize) requires klen ≤ 16 : UInt64 := do
  let mut h : UInt64 := 14695981039346656037
  for j in 0...<16 do
    if j < klen then
      h := (h ^^^ key[j].toUInt64) *% 1099511628211
  h

-- whether the first `n` bytes of `a` and `b` are equal
mp def keyEq (a : &Arr UInt8 16) (b : &Arr UInt8 16) (n : usize) requires n ≤ 16 : Bool := do
  for j in 0...<16 do
    if j < n then
      if a[j] != b[j] then return false
  true

-- empty the store, which the server's `init` calls
mp def Store.clear (s : &mut Store) ensures s'.cache.Inv : Unit := do
  Cache.clear (&mut s.cache)

-- the slot the cache gives the hash `h`, or `err` when it gives none
set_option mp.autoProve false in
mp def slotOf (c : &Cache) (h : UInt64) requires c.Inv
    ensures ∀ i, result = ok i → i < c.used : Result Unit usize := do
  match Map.find (&c.index) h with
  | err e => return err e
  | ok w => return ok w.toUsize

mp prove slotOf by
  intro c h
  vcgen [slotOf, slotOf.Pre, slotOf.Post]
  all_goals simp only [slotOf.Pre, slotOf.Post, Map.find.Pre, Map.find.Post] at *
  all_goals try contradiction
  -- the map sends the hash only to a used slot, and at most 16 slots are used
  case vc2 _ _ hpost _ hw _ =>
    have := (Cache.Inv.key ‹c.Inv› _ _ (hpost.1 _ hw)).1
    intro i hi; cases hi; exact this
  case vc3 _ _ hpost _ hw hbig =>
    have := (Cache.Inv.key ‹c.Inv› _ _ (hpost.1 _ hw)).1
    have := Cache.fits c
    unfold sizeMax at hbig; dsimp only [usize] at *; omega
  all_goals simp

-- read the value of `key`, of length `klen` and hash `h`, into `rep`, and make its slot the most
-- recently used, or answer that the store has none
mp def Store.get (s : &mut Store) (h : UInt64) (key : &Arr UInt8 16) (klen : usize)
    (rep : &mut Reply) requires s.cache.Inv ∧ klen ≤ 16 ensures s'.cache.Inv : Unit := do
  rep.status := statusMissing
  rep.vlen := 0
  match slotOf (&s.cache) h with
  | err _ => return
  | ok i =>
    let len := s.cache.vals[i]
    if len > 32 || s.klens[i].toUsize != klen then return
    let stored := s.keys[i]
    if !keyEq (&stored) (&key) klen then return
    Cache.touch (&mut s.cache) i
    rep.val := s.vals[i]
    rep.vlen := len.toUsize
    rep.status := statusOk

-- give `key`, of length `klen` and hash `h`, the first `vlen` bytes of `val` as its value
mp def Store.put (s : &mut Store) (h : UInt64) (key : &Arr UInt8 16) (klen : usize)
    (val : &Arr UInt8 32) (vlen : usize) requires s.cache.Inv ∧ klen ≤ 16 ∧ vlen ≤ 32
    ensures s'.cache.Inv : Unit := do
  Cache.put (&mut s.cache) h vlen.toUInt64
  match slotOf (&s.cache) h with
  | err _ => return
  | ok i =>
    s.klens[i] := klen.toUInt8
    s.keys[i] := key
    s.vals[i] := val

-- delete the value of `key`, of length `klen` and hash `h`, and say whether it had one
mp def Store.del (s : &mut Store) (h : UInt64) (key : &Arr UInt8 16) (klen : usize)
    requires s.cache.Inv ∧ klen ≤ 16 ensures s'.cache.Inv : Bool := do
  match slotOf (&s.cache) h with
  | err _ => return false
  | ok i =>
    if s.cache.vals[i] > 32 || s.klens[i].toUsize != klen then return false
    let stored := s.keys[i]
    if !keyEq (&stored) (&key) klen then return false
    s.cache.vals[i] := tombstone
    return true

-- write `v` big-endian into the eight bytes of `val` from `off`
mp def putBE8 (val : &mut Arr UInt8 32) (off : usize) (v : UInt64) requires off ≤ 24 : Unit := do
  let b := BE8.of v
  for j in 0...<8 do
    val[off + j] := b.bytes[j]

-- serve the request `q`, whose statistics are `served`, the requests served before it, and the
-- slots in use, writing the reply into `rep`; refuse a request that the configuration does not
-- allow with `err` and its status before writing anything
mp def atomic handle (s : &mut Store) (q : &Request) (cfg : &Config) (served : UInt64)
    (rep : &mut Reply) requires s.cache.Inv ∧ cfg.maxKey.toNat ≤ 16 ∧ cfg.maxVal.toNat ≤ 32
    ensures ∀ u, result = ok u → s'.cache.Inv : Result UInt8 Unit := do
  let op := q.op
  if op == 4 || op == 5 then
    if q.klen != 0 || q.vlen != 0 then return err statusBad
    rep.status := statusOk
    rep.vlen := 0
    if op == 4 then
      putBE8 (&mut rep.val) 0 served
      putBE8 (&mut rep.val) 8 s.cache.used.toUInt64
      rep.vlen := 16
    return ok ()
  if op == 0 || op > 3 then return err statusBad
  if q.klen == 0 || q.klen.toUInt64 > cfg.maxKey then return err statusBad
  if op != 2 && q.vlen != 0 then return err statusBad
  if q.vlen.toUInt64 > cfg.maxVal then return err statusBad
  let h := hashKey (&q.key) q.klen
  if op == 1 then
    Store.get (&mut s) h (&q.key) q.klen (&mut rep)
  else if op == 2 then
    Store.put (&mut s) h (&q.key) q.klen (&q.val) q.vlen
    rep.status := statusOk
    rep.vlen := 0
  else
    let found := Store.del (&mut s) h (&q.key) q.klen
    rep.status := if found then statusOk else statusMissing
    rep.vlen := 0
  return ok ()

end Millipede.Examples.Kv

mp unit
