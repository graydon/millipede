module

public import Millipede.Examples.Lru.LruCache

/-!
# A run of the LRU cache

The program `lruDemo` runs the cache of `LruCache` on a fixed sequence of requests and exits with
a sum of the values it reads, so `scripts/test-multimodule.sh` checks the compiled map and list
against the behaviour their models give. It puts keys 1 to 20, each with ten times its value, into
the 16 slots, which evicts keys 1 to 4. It reads key 5, which makes it the most recently used, and
puts key 21, which evicts key 6, the least recently used then. Reading keys 1, 5, 6 and 7 gives 0,
50, 0 and 70, so the program exits with 120.
-/

set_option experimental.vcgen true

namespace Millipede.Examples.Lru

/-- The root of `lruDemo`. This is data. -/
public structure DemoRoot where
  /-- the cache -/
  cache : Cache
  deriving Data

mp extern syscall 60 demoExit (status : UInt64) : UInt64

public mp def demoInit (r : &mut DemoRoot) ensures r'.cache.Inv : Unit := do
  Cache.clear (&mut r.cache)

-- the value cached under `k`, or 0
mp def getOr0 (c : &mut Cache) (k : UInt64) requires c.Inv ensures c'.Inv : UInt64 := do
  match Cache.lookup (&mut c) k with
  | ok v => return v
  | err _ => return 0

-- the requests of the run, which give the sum of the four values read at the end
set_option mp.autoProve false in
mp def demoRun (c : &mut Cache) requires c.Inv ensures c'.Inv : UInt64 := do
  let mut k : UInt64 := 1
  for _ in 0...<20 do
    Cache.put (&mut c) k (k *% 10)
    k := k +% 1
  let _ := getOr0 (&mut c) 5
  Cache.put (&mut c) 21 210
  let a := getOr0 (&mut c) 1
  let b := getOr0 (&mut c) 5
  let d := getOr0 (&mut c) 6
  let e := getOr0 (&mut c) 7
  return a +% b +% d +% e

mp prove demoRun by
  intro c
  vcgen [demoRun, demoRun.Pre, demoRun.Post] invariants
    · fun _ _ (s : Option Empty × Cache × UInt64) => s.2.1.Inv
  all_goals simp_all [demoRun.Pre, demoRun.Post, Cache.put.Pre, Cache.put.Post, getOr0.Pre,
    getOr0.Post]

public mp def demoStep (r : &mut DemoRoot) requires r.cache.Inv : Unit := do
  let s := demoRun (&mut r.cache)
  let _ := demoExit s

mp program lruDemo units [Millipede.Lib.Map, Millipede.Lib.Links, Millipede.Examples.Lru.LruCache]
  (root : DemoRoot) init demoInit step demoStep invariant fun _ => True

end Millipede.Examples.Lru

mp unit
