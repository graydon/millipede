module

/-!
# The model of an LRU cache

This module states what an LRU cache of 16 entries does, as plain Lean over lists, so that the
cache of `LruCache` and the server of `LruServer` can be proved to behave as it says. A model is
the list of the cached entries, each a key and a value, from the least recently used to the most.
Keys are natural numbers, because the contracts of Millipede read words as the numbers they stand
for, and so are values unless a model says otherwise: the store of `KvModel` keeps a key's bytes and
its value's bytes under the key's hash.

`Model.get` reads a key's value and moves its entry to the back. `Model.put` replaces a cached
key's entry by one at the back, or appends a new key's entry, dropping the front entry first when
the model already holds 16. `Model.serve` answers one request, and `Model.run` answers a list of
them in order, which is what `lru_refines` in `LruServer` compares the server's answers with.
-/

@[expose] public section

namespace Millipede.Examples.Lru

/-- The number of entries an LRU cache holds. -/
def capacity : Nat := 16

/-- The model of an LRU cache: its entries, each a key and its value, from the least recently
used to the most. The values are numbers unless the type `α` says otherwise. -/
abbrev Model (α : Type := Nat) := List (Nat × α)

/-- What a request gives: its answer, and the model after it. This is proof-only data. -/
structure Model.Reply (α : Type := Nat) where
  /-- the value read, or `none` when the key is absent or the request is a put -/
  value : Option α
  /-- the model after the request -/
  after : Model α

/-- What a list of requests gives: the answer of each, and the model after the last. This is
proof-only data. -/
structure Model.Run where
  /-- the answer of each request, in order -/
  answers : List (Option Nat)
  /-- the model after the last request -/
  after : Model

/-- A request to the model: a put of a value under a key, or a get of a key. -/
inductive Op where
  /-- cache `val` under `key` -/
  | put (key val : Nat)
  /-- read the value under `key` -/
  | get (key : Nat)

namespace Model

-- the type of the values
variable {α : Type}

/-- The entries of `m` whose key is not `k`. -/
def without (m : Model α) (k : Nat) : Model α := m.filter fun e => e.1 != k

/-- Read key `k`: its value, with its entry moved to the back as the most recently used, or
`none` and the model as it was. -/
def get (m : Model α) (k : Nat) : Reply α :=
  match m.lookup k with
  | some v => ⟨some v, m.without k ++ [(k, v)]⟩
  | none => ⟨none, m⟩

/-- Cache `v` under `k` as the most recently used. A cached key loses its old entry, and a new
key in a full model drops the front entry, the least recently used. -/
def put (m : Model α) (k : Nat) (v : α) : Model α :=
  if (m.lookup k).isSome then m.without k ++ [(k, v)]
  else if m.length < capacity then m ++ [(k, v)]
  else m.tail ++ [(k, v)]

/-- Answer one request. -/
def serve (m : Model) : Op → Reply
  | .put k v => ⟨none, m.put k v⟩
  | .get k => m.get k

/-- Answer a list of requests in order: the answer of each, and the model after the last. -/
def run (m : Model) : List Op → Run
  | [] => ⟨[], m⟩
  | o :: os =>
    ⟨(m.serve o).value :: ((m.serve o).after.run os).answers, ((m.serve o).after.run os).after⟩

/-- Answering two lists of requests in turn answers their concatenation. -/
theorem run_append (m : Model) (xs ys : List Op) :
    m.run (xs ++ ys) = ⟨(m.run xs).answers ++ ((m.run xs).after.run ys).answers,
      ((m.run xs).after.run ys).after⟩ := by
  induction xs generalizing m <;> simp_all [run]

end Model

/-- The requests of the run of `LruDemo`: keys 1 to 20, each put with ten times the key as its
value, a get of key 5, a put of key 21, and gets of keys 1, 5, 6 and 7. -/
def demoOps : List Op :=
  (List.range 20).map (fun i => .put (i + 1) (10 * (i + 1))) ++
    [.get 5, .put 21 210, .get 1, .get 5, .get 6, .get 7]

/-- The model answers the last four gets of `demoOps` with `none`, 50, `none` and 70, which match
the 0, 50, 0 and 70 that `LruDemo` sums, because the puts evict keys 1 to 4, the put of key 21
evicts key 6, and keys 5 and 7 stay cached. -/
theorem demo_answers : (Model.run [] demoOps).answers.drop 22 = [none, some 50, none, some 70] := by
  decide

end Millipede.Examples.Lru
