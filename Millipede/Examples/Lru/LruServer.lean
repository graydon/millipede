module

public import Millipede.Examples.Lru.LruRefine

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

The server also answers as an LRU cache does. `lruStep`'s contract, `Served r r' 4`, says that a
step serves the four requests of its inbox as the model of `LruModel` serves them from the view
of the cache. Its loop keeps `Served` for the requests done by `Served.put` and `Served.lookup`,
which rest on `Cache.put_view` and `Cache.lookup_view` of `LruRefine`. The headline theorem
`lru_refines` follows a run from `init` through any list of batches, each placed in the inbox
before a step, and says that the outboxes hold what an empty model answers to the requests in
order, with 0 where the model answers `none`. `serveBatches_refines` is its induction on the
batches.
-/

set_option experimental.vcgen true

namespace Millipede.Examples.Lru

/-- A request: 1 puts `val` under `key`, and any other operation gets the value under `key`. This
is data. -/
public structure Request where
  /-- the operation -/
  op : UInt64
  /-- the key -/
  key : UInt64
  /-- the value of a put -/
  val : UInt64
  deriving Data

/-- The root of the server. This is data. -/
public structure LruRoot where
  /-- the cache -/
  cache : Cache
  /-- the requests of this step -/
  inbox : Arr Request 4
  /-- the answer to each request -/
  outbox : Arr UInt64 4
  deriving Data

/-- The model's request for a request of the server: operation 1 puts, and any other gets. -/
@[expose] public def Request.toOp (q : Request) : Op :=
  if q.op = 1 then .put q.key.toNat q.val.toNat else .get q.key.toNat

/-- The model's requests for a batch of the server's requests. -/
@[expose] public def opsOf (b : Arr Request 4) : List Op := b.toList.map Request.toOp

/-- Root `r'` holds what serving the first `n` requests of `r`'s inbox gives in the model, from
the view of `r`'s cache: the cache of `r'` stands for the model after them, and the first `n`
answers of the outbox are theirs, with 0 for a put or an absent key. -/
@[expose] public def Served (r r' : LruRoot) (n : Nat) : Prop :=
  r'.cache.view = (r.cache.view.run ((opsOf r.inbox).take n)).after ∧
    (r'.outbox.toList.take n).map UInt64.toNat =
      (r.cache.view.run ((opsOf r.inbox).take n)).answers.map (·.getD 0)

/-- Every root holds what serving none of its requests gives. -/
theorem Served.zero (r : LruRoot) : Served r r 0 := by
  simp [Served, Model.run]

/-- When the first `i` requests are served and the inbox is unchanged, writing request `i`'s
answer in the model and taking a cache whose view is the model's after the request serves the
first `i + 1`. -/
theorem Served.step {r r' : LruRoot} {c : Cache} {i : Nat} {x : UInt64} {a : Option Nat}
    (hi : i < 4) (h : Served r r' i) (hin : r'.inbox = r.inbox)
    (hrep : r'.cache.view.serve r'.inbox[i].toOp = ⟨a, c.view⟩) (hx : x.toNat = a.getD 0) :
    Served r { cache := c, inbox := r'.inbox, outbox := r'.outbox.set i x hi } (i + 1) := by
  have htake : (opsOf r.inbox).take (i + 1) = (opsOf r.inbox).take i ++ [r.inbox[i].toOp] := by
    simp [opsOf, List.take_add_one, hi]
  obtain ⟨hview, hout⟩ := h
  rw [hin, hview] at hrep
  constructor
  · -- the cache stands for the model after one more request
    simp [htake, Model.run_append, Model.run, hrep]
  · -- the outbox holds one more answer, and the answers before it are as they were
    simp only [htake, Model.run_append]
    simp only [Model.run, hrep, List.map_append, List.map_cons, List.map_nil, ← hout, ← hx,
      List.take_add_one]
    simp only [Vector.toList_set, List.map_set, List.take_set]
    rw [List.set_eq_of_length_le (by simp [Nat.min_le_left])]
    simp [hi]

/-- A put of request `i` serves it: the model puts and answers `none`, which the server writes as
0. -/
theorem Served.put {r r' : LruRoot} {c : Cache} {i : Nat} {u : Unit} (hi : i < 4)
    (hop : r'.inbox[i].op = 1) (hinv : r'.cache.Inv ∧ r'.inbox = r.inbox ∧ Served r r' i)
    (hpost : Cache.put.Post r'.cache r'.inbox[i].key r'.inbox[i].val u c) :
    Served r { cache := c, inbox := r'.inbox, outbox := r'.outbox.set i 0 hi } (i + 1) :=
  hinv.2.2.step (a := none) hi hinv.2.1
    (by simp [Request.toOp, hop, Model.serve, Cache.put_view hinv.1 hpost])
    rfl

/-- A get of request `i` serves it: the model gets and answers what the lookup answers, which the
server writes with 0 for `none`. -/
theorem Served.lookup {r r' : LruRoot} {c : Cache} {i : Nat} {res : Result Unit UInt64}
    {x : UInt64} (hi : i < 4) (hop : ¬r'.inbox[i].op = 1)
    (hinv : r'.cache.Inv ∧ r'.inbox = r.inbox ∧ Served r r' i)
    (hpost : Cache.lookup.Post r'.cache r'.inbox[i].key res c)
    (hx : x.toNat = (answer res).getD 0) :
    Served r { cache := c, inbox := r'.inbox, outbox := r'.outbox.set i x hi } (i + 1) :=
  hinv.2.2.step hi hinv.2.1
    (by simp [Request.toOp, hop, Model.serve, Cache.lookup_view hinv.1 hpost]) hx

public mp def lruInit (r : &mut LruRoot)
    ensures r'.cache.Inv ∧ ∀ k, r'.cache.get k = none : Unit := do
  Cache.clear (&mut r.cache)

set_option mp.autoProve false in
public mp def lruStep (r : &mut LruRoot) requires r.cache.Inv ensures r'.cache.Inv ∧ Served r r' 4 :
    Unit := do
  -- after the first requests the cache stands for the model after them, and their answers are
  -- written
  for i in 0...<4 invariant pref _ => r'.cache.Inv ∧ r'.inbox = r.inbox ∧
      Served r r' pref.length do
    let q := r.inbox[i]
    if q.op == 1 then
      Cache.put (&mut r.cache) q.key q.val
      r.outbox[i] := 0
    else
      match Cache.lookup (&mut r.cache) q.key with
      | ok v => r.outbox[i] := v
      | err _ => r.outbox[i] := 0

mp prove lruStep by
  mp_vcgen
  -- before the loop no request is served, and after it all four are
  case loop_entry => exact ⟨h_pre, rfl, Served.zero r⟩
  case loop_exit => exact ⟨hinv.1, by simpa [length_range_usize] using hinv.2.2⟩
  -- each request is served by the contract of `Cache.put` or `Cache.lookup`
  mp_case loop_step =>
    obtain ⟨rfl, -⟩ := Range.split_usize hsplit
    simp only [List.length_append, List.length_singleton, beq_iff_eq] at *
    subst_vars
    first
      | exact ⟨h_put.1, hinv.2.1, .put _ h_then hinv h_put⟩
      | exact ⟨h_lookup.1, hinv.2.1, .lookup _ h_else hinv h_lookup rfl⟩
  -- the cache meets its invariant at each call, and the counter is below its bound
  all_goals first
    | exact hinv.1
    | exfalso
      have := Range.split_usize hsplit
      omega

mp program lru units [Millipede.Lib.Map, Millipede.Lib.Links, Millipede.Examples.Lru.LruCache]
  (root : LruRoot) init lruInit step lruStep invariant fun r => r.cache.Inv

/-- `init` establishes the invariant. -/
public theorem lru_establishes : lru.InitEstablishes := by
  intro r r' h
  exact (Triple.post_of_eq_some r' (lruInit.spec r) (lruInit.pre_of_isSome r) h).1

/-- Each step keeps the invariant. -/
public theorem lru_preserves : lru.StepPreserves := by
  intro r r' _ h
  exact (Triple.post_of_eq_some r' (lruStep.spec r) (lruStep.pre_of_isSome r) h).1

/-- The answers of the server's run on a list of batches of requests, the outboxes of its steps
joined in order: before each step the next batch is placed in the inbox, and the run gives `none`
if a step fails. -/
@[expose] public noncomputable def serveBatches (r : LruRoot) :
    List (Arr Request 4) → Option (List UInt64)
  | [] => some []
  | b :: bs => match lruStep { r with inbox := b } with
    | some (_, r') => (serveBatches r' bs).map (r'.outbox.toList ++ ·)
    | none => none

/-- The answers and final root of the server's run on a list of batches of requests. -/
@[expose] public noncomputable def serveBatchesState (r : LruRoot) :
    List (Arr Request 4) → Option (List UInt64 × LruRoot)
  | [] => some ([], r)
  | b :: bs => match lruStep { r with inbox := b } with
    | some (_, r') => (serveBatchesState r' bs).map fun p => (r'.outbox.toList ++ p.1, p.2)
    | none => none

/-- Taking only the answers from `serveBatchesState` matches `serveBatches`. -/
public theorem serveBatchesState_fst (r : LruRoot) (bs : List (Arr Request 4)) :
    (serveBatchesState r bs).map Prod.fst = serveBatches r bs := by
  induction bs generalizing r with
  | nil => rfl
  | cons b bs ih =>
    simp only [serveBatchesState, serveBatches]
    cases lruStep { r with inbox := b } with
    | none => rfl
    | some p =>
      dsimp only
      rw [← ih p.2]
      simp only [Option.map_map, Function.comp_def]

/-- From a root whose cache meets its invariant, `serveBatchesState` succeeds, answers every
request as the model does, preserves the cache invariant, updates the cache view to match the
model's state after all batches, and agrees with `Model.lookup` on every key. -/
public theorem serveBatchesState_refines (bs : List (Arr Request 4)) :
    ∀ r : LruRoot, r.cache.Inv →
      ∃ out r', serveBatchesState r bs = some (out, r') ∧
        out.map UInt64.toNat =
          (r.cache.view.run (bs.flatMap opsOf)).answers.map (·.getD 0) ∧
        r'.cache.Inv ∧
        r'.cache.view = (r.cache.view.run (bs.flatMap opsOf)).after ∧
        ∀ k, r'.cache.get k = (r.cache.view.run (bs.flatMap opsOf)).after.lookup k := by
  induction bs with
  | nil =>
    intro r hinv
    exact ⟨[], r, rfl, rfl, hinv, rfl, fun k => (hinv.lookup_view (k := k)).symm⟩
  | cons b bs ih =>
    intro r hinv
    obtain ⟨⟨u, r'⟩, hstep, hpost, hview, hout⟩ :=
      Triple.option_some (lruStep.spec { r with inbox := b }) hinv
    have hlen : (opsOf b).length = 4 := by simp [opsOf]
    simp only [List.take_of_length_le (Nat.le_of_eq hlen), Vector.length_toList, Nat.le_refl,
      List.take_of_length_le] at hview hout
    obtain ⟨out', rFinal, hrest, hans, hinvF, hviewF, hgetF⟩ := ih r' hpost
    refine ⟨r'.outbox.toList ++ out', rFinal, by simp [serveBatchesState, hstep, hrest], ?_,
      hinvF, ?_, ?_⟩
    · simp [Model.run_append, ← hview, hout, hans]
    · simp [Model.run_append, ← hview, hviewF]
    · intro k
      simpa [Model.run_append, ← hview] using hgetF k

/-- From `init`, the server answers every list of batches as an empty LRU cache of 16 entries and
leaves its live cache matching the final model state on every key. -/
public theorem lru_refines_state {r : LruRoot} {r0 : Unit × LruRoot} (h : lruInit r = some r0)
    (bs : List (Arr Request 4)) :
    ∃ out r', serveBatchesState r0.2 bs = some (out, r') ∧
      out.map UInt64.toNat = (Model.run [] (bs.flatMap opsOf)).answers.map (·.getD 0) ∧
      r'.cache.Inv ∧
      r'.cache.view = (Model.run [] (bs.flatMap opsOf)).after ∧
      ∀ k, r'.cache.get k = (Model.run [] (bs.flatMap opsOf)).after.lookup k := by
  have hpost := Triple.post_of_eq_some r0 (lruInit.spec r) (lruInit.pre_of_isSome r) h
  simpa [Cache.clear_view (c := r.cache) hpost] using serveBatchesState_refines bs r0.2 hpost.1

/-- From a root whose cache meets its invariant, the server's run answers every list of batches
as the model answers their requests in order from the view of the cache, with 0 where the model
answers `none`. The proof is an induction on the batches, and each step is `lruStep`'s
contract. -/
theorem serveBatches_refines (bs : List (Arr Request 4)) :
    ∀ r : LruRoot, r.cache.Inv →
      (serveBatches r bs).map (·.map UInt64.toNat) =
        some ((r.cache.view.run (bs.flatMap opsOf)).answers.map (·.getD 0)) := by
  induction bs with
  | nil =>
    intro r _
    simp [serveBatches, Model.run]
  | cons b bs ih =>
    intro r hinv
    obtain ⟨⟨u, r'⟩, hstep, hpost, hview, hout⟩ :=
      Triple.option_some (lruStep.spec { r with inbox := b }) hinv
    -- the step served all four requests of the batch, and the rest of the run the others
    have hlen : (opsOf b).length = 4 := by simp [opsOf]
    simp only [List.take_of_length_le (Nat.le_of_eq hlen), Vector.length_toList, Nat.le_refl,
      List.take_of_length_le] at hview hout
    simp [serveBatches, hstep, Model.run_append, ← hview, hout]
    simpa using ih r' hpost

/-- From `init`, the server answers every list of batches as an empty LRU cache of 16 entries
answers their requests in order, with 0 where it answers `none`. -/
theorem lru_refines {r : LruRoot} {r0 : Unit × LruRoot} (h : lruInit r = some r0)
    (bs : List (Arr Request 4)) :
    (serveBatches r0.2 bs).map (·.map UInt64.toNat) =
      some ((Model.run [] (bs.flatMap opsOf)).answers.map (·.getD 0)) := by
  have hpost := Triple.post_of_eq_some r0 (lruInit.spec r) (lruInit.pre_of_isSome r) h
  rw [serveBatches_refines bs r0.2 hpost.1, Cache.clear_view (c := r.cache) hpost]

end Millipede.Examples.Lru

mp unit
