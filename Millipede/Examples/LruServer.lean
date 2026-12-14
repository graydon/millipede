module

public import Millipede.Examples.LruCache

/-!
# A key-value server over the LRU cache

The program `lru` is the cache of a key-value server. Its root holds an `Lru.Cache` of
`LruCache`, an inbox of four requests and an outbox of four answers. `init` empties the cache, and
each step serves the requests in order: a put caches a value under a key, and a get answers the
value cached under a key, or 0 when there is none.

The program's invariant is the cache's, `Cache.Inv`, which is stated on the models of the map and
the list. `lru_establishes` and `lru_preserves` prove it from the contracts of `Cache.clear`,
`Cache.put` and `Cache.lookup` alone, so neither the map's probes nor the list's codes appear here,
and the contracts of the containers in `Millipede/Lib` cross two module boundaries to reach it.
-/

set_option experimental.vcgen true

@[expose] public section

namespace Millipede.Examples.Lru

/-- A request: 1 puts `val` under `key`, and any other operation gets the value under `key`. This
is data. -/
structure Request where
  /-- the operation -/
  op : UInt64
  /-- the key -/
  key : UInt64
  /-- the value of a put -/
  val : UInt64
  deriving Data

/-- The root of the server. This is data. -/
structure LruRoot where
  /-- the cache -/
  cache : Cache
  /-- the requests of this step -/
  inbox : Arr Request 4
  /-- the answer to each request -/
  outbox : Arr UInt64 4
  deriving Data

mp def lruInit (r : &mut LruRoot) ensures r'.cache.Inv : Unit := do
  Cache.clear (&mut r.cache)

set_option mp.autoProve false in
mp def lruStep (r : &mut LruRoot) requires r.cache.Inv ensures r'.cache.Inv : Unit := do
  for i in 0...<4 do
    let q := r.inbox[i]
    if q.op == 1 then
      Cache.put (&mut r.cache) q.key q.val
      r.outbox[i] := 0
    else
      match Cache.lookup (&mut r.cache) q.key with
      | ok v => r.outbox[i] := v
      | err _ => r.outbox[i] := 0

mp prove lruStep by
  intro r
  vcgen [lruStep, lruStep.Pre, lruStep.Post] invariants
    · fun _ _ (s : Option Empty × LruRoot) => s.2.cache.Inv
  -- each request keeps the cache's invariant, by the contract of `Cache.put` or `Cache.lookup`
  all_goals simp_all [lruStep.Pre, lruStep.Post, Cache.put.Pre, Cache.put.Post, Cache.lookup.Pre,
    Cache.lookup.Post]
  -- the loop's counter is below its bound
  obtain ⟨rfl, -⟩ := Range.split_usize ‹_ = _ ++ _ :: _›
  have := Range.split_usize ‹_ = _ ++ _ :: _›
  omega

mp program lru units [Millipede.Lib.Map, Millipede.Lib.Links, Millipede.Examples.LruCache]
  (root : LruRoot) init lruInit step lruStep invariant fun r => r.cache.Inv

/-- `init` establishes the invariant. -/
theorem lru_establishes : lru.InitEstablishes := by
  intro r r' h
  exact (Triple.post_of_eq_some r' (lruInit.spec r) (lruInit.pre_of_isSome r) h)

/-- Each step keeps the invariant. -/
theorem lru_preserves : lru.StepPreserves := by
  intro r r' _ h
  exact (Triple.post_of_eq_some r' (lruStep.spec r) (lruStep.pre_of_isSome r) h)

end Millipede.Examples.Lru

mp unit
