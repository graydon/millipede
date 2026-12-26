module

public import Millipede.Lib.Map

/-!
# Tests of `Map` functional model and refinement

Checks `Map.toAssoc`, `Map.assocInsert`, `Map.assocDelete`, `List.lookup`, key-uniqueness and
non-loss refinement theorems for `insert`, `find`, `remove`, and `clear`, and `#print axioms`
confirming only standard Lean axioms.
-/

set_option experimental.vcgen true

namespace Millipede.Tests.LibMap

open Millipede Millipede.Lib Millipede.Lib.Map

/-! ## Pure association-list model checks -/

example :
    List.lookup 2 (assocInsert [(1, 10), (2, 20)] 2 99) = some 99 := by
  decide

example :
    List.lookup 1 (assocInsert [(1, 10), (2, 20)] 2 99) = some 10 := by
  decide

example :
    List.lookup 2 (assocDelete [(1, 10), (2, 20)] 2) = none := by
  decide

example :
    List.lookup 1 (assocDelete [(1, 10), (2, 20)] 2) = some 10 := by
  decide

/-! ## Refinement and invariant checks -/

example {V : Type} {n : Nat} (m : Map V n) :
    (m.toAssoc.map Prod.fst).Nodup :=
  m.toAssoc_nodupKeys

example {V : Type} {n : Nat} (m : Map V n) :
    m.toAssoc.length = m.size :=
  m.toAssoc_length

example {V : Type} {n : Nat} (m : Map V n) (k : Nat) :
    List.lookup k m.toAssoc = m.get k :=
  m.lookup_toAssoc k

example {V : Type} {n : Nat} {m : Map V n} {k : UInt64} {res : Result Unit V}
    (h : Map.find.Post m k res) :
    (∀ v, res = ok v → List.lookup k.toNat m.toAssoc = some v) ∧
      (res = err () → List.lookup k.toNat m.toAssoc = none) :=
  Map.find_refines_toAssoc h

example {V : Type} {n : Nat} {m m' : Map V n} {k : UInt64} {v : V} {res : Result Unit Unit}
    (h : Map.insert.Post m k v res m') (hok : res = ok ()) (x : Nat) :
    List.lookup x m'.toAssoc = List.lookup x (assocInsert m.toAssoc k.toNat v) :=
  (Map.insert_refines_toAssoc h).1 hok |>.1 x

example {V : Type} {n : Nat} {m m' : Map V n} {k : UInt64} {res : Result Unit Unit}
    (h : Map.remove.Post m k res m') (hok : res = ok ()) (x : Nat) :
    List.lookup x m'.toAssoc = List.lookup x (assocDelete m.toAssoc k.toNat) :=
  (Map.remove_refines_toAssoc h).1 hok |>.1 x

example {V : Type} {n : Nat} {m m' : Map V n} (h : Map.clear.Post m () m') :
    m'.toAssoc = [] :=
  Map.clear_refines_toAssoc h

example {V : Type} {n : Nat} {m m' : Map V n} {k : Nat} {v : V}
    (hget : ∀ x, m'.get x = if x = k then some v else m.get x)
    {x : Nat} {w : V} (hx : x ≠ k) :
    (x, w) ∈ m'.toAssoc ↔ (x, w) ∈ m.toAssoc := by
  have h := (Map.toAssoc_insert_refines hget).2.1 x w
  simpa [hx] using h

/-! ## Axiom audit -/

/--
info: 'Millipede.Lib.Map.toAssoc_nodupKeys' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Millipede.Lib.Map.toAssoc_nodupKeys

/--
info: 'Millipede.Lib.Map.insert_refines_toAssoc' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Millipede.Lib.Map.insert_refines_toAssoc

/--
info: 'Millipede.Lib.Map.remove_refines_toAssoc' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Millipede.Lib.Map.remove_refines_toAssoc

end Millipede.Tests.LibMap

mp unit
