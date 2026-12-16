module

public import Millipede.Lib.Map
public import Millipede.Lib.Links
public import Millipede.Examples.Lru.LruServer

/-!
# Tests of the map, the linked list and the LRU cache

The models evaluate on small values: a map whose probe for a key passes a full slot of another key
and stops at a vacant one, a map whose probe passes a removed slot, and a list threaded out of the
order of its slots. A caller reads the clause of atomicity of `Map.insert` from its specification,
so a failed insert leaves the map as it was, and `Links.unlink` and `Links.pushBack` compose on the
model to move a slot to the back. The invariant of the LRU server holds at every step.
-/

namespace Millipede.Tests.Programs.MapLinks
open Millipede Millipede.Lib

/-- A map of four slots with key 5 in its home slot 1, key 9 after it in slot 2, since its home
is taken too, and slot 3 removed. -/
def m4 : Map UInt64 4 :=
  ⟨#v[0, 5, 9, 13], #v[50, 51, 91, 131], #v[0, 1, 1, 2], by decide⟩

-- a key in its home slot, a key one slot on, and a key whose probe meets a vacant slot
example : m4.get 5 = some 51 := by decide
example : m4.get 9 = some 91 := by decide
example : m4.get 1 = none := by decide
-- a removed slot holds no entry, and the probe passes it
example : m4.get 13 = none := by decide
example : m4.size = 2 := by decide

/-- A map whose every full slot is not on its key's probe is not a value of the type: its ghost
field fails. Key 6's home is slot 2, which is vacant, so a probe for 6 stops there and never sees
slot 3. -/
example : ¬ MapWf (n := 4) #v[0, 0, 0, 6] #v[0, 0, 0, 1] := by decide

/-- A list of four slots that links slot 2, then 0, then 1, and leaves slot 3 out. -/
def l4 : Links 4 := ⟨#v[2, 0, 1, 0], #v[3, 1, 0, 0], 3, 2, by decide⟩

example : l4.toList = [2, 0, 1] := by decide

/-- A failed insert leaves the map as it was: its specification carries the clause of atomicity
to the caller. -/
example {n : Nat} {m m' : Map UInt64 n} {k v : UInt64}
    (h : Map.insert m k v = some (err (), m')) : m' = m := by
  have hpost := Triple.post_of_eq_some (err (), m') (Map.insert.spec m k v)
    (Map.insert.pre_of_isSome m k v) h
  exact hpost.2 () rfl

/-- Unlinking a slot and linking it at the back moves it to the end of the model. -/
example {n : Nat} {l l₁ l₂ : Links n} {x : Nat} (_hinv : l.Inv) (_hx : x ∈ l.toList)
    (h₁ : Links.unlink l x = some ((), l₁)) (h₂ : Links.pushBack l₁ x = some ((), l₂)) :
    l₂.Inv ∧ l₂.toList = l.toList.erase x ++ [x] := by
  have p₁ := Triple.post_of_eq_some ((), l₁) (Links.unlink.spec l x)
    (Links.unlink.pre_of_isSome l x) h₁
  have p₂ := Triple.post_of_eq_some ((), l₂) (Links.pushBack.spec l₁ x)
    (Links.pushBack.pre_of_isSome l₁ x) h₂
  exact ⟨p₂.1, by rw [p₂.2, p₁.2]⟩

/-- The LRU server keeps its cache's invariant at every step after `init`. -/
example : Examples.Lru.lru.InitEstablishes ∧ Examples.Lru.lru.StepPreserves :=
  ⟨Examples.Lru.lru_establishes, Examples.Lru.lru_preserves⟩

end Millipede.Tests.Programs.MapLinks
