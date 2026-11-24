module

public import Millipede.Object.Module
public import Std.Data.String.ToNat

@[expose] public section

/-!
# The names a module's object renames

Selection names function `g` of a view `Sel.fnSym g`, the buffer of the extern call at position
`pc` of function `i` `Sel.dataSym i pc`, and the data region `Sel.memSym`. `fwdName` reads the
numbers back out of the first two and keeps the third, which these lemmas show.
-/

namespace Millipede.Mod

theorem splitUS_append : ∀ (a b : List Char), '_' ∉ a → splitUS (a ++ '_' :: b) = (a, b)
  | [], b, _ => by simp [splitUS]
  | c :: a, b, h => by
    simp only [List.mem_cons, not_or] at h
    simp [splitUS, Ne.symm h.1, splitUS_append a b h.2]

theorem toList_fnSym (g : Nat) : (Sel.fnSym g).toList = ['m', 'p', '_', 'f'] ++ Nat.toDigits 10 g := by
  simp [Sel.fnSym, Nat.toString_eq_repr, Nat.toList_repr]

theorem toList_dataSym (i pc : Nat) : (Sel.dataSym i pc).toList =
    ['m', 'p', '_', 'd'] ++ Nat.toDigits 10 i ++ '_' :: Nat.toDigits 10 pc := by
  simp [Sel.dataSym, Nat.toString_eq_repr, Nat.toList_repr]

@[simp] theorem fnNum?_fnSym (g : Nat) : fnNum? (Sel.fnSym g) = some g := by
  unfold fnNum?
  rw [toList_fnSym]
  simp [← Nat.repr_eq_ofList_toDigits, Nat.toNat?_repr]

@[simp] theorem fnNum?_dataSym (i pc : Nat) : fnNum? (Sel.dataSym i pc) = none := by
  unfold fnNum?
  rw [toList_dataSym]
  simp

@[simp] theorem dataNum?_dataSym (i pc : Nat) : dataNum? (Sel.dataSym i pc) = some (i, pc) := by
  unfold dataNum?
  rw [toList_dataSym]
  simp only [List.cons_append, List.nil_append]
  rw [splitUS_append _ _ Nat.underscore_not_in_toDigits]
  simp [← Nat.repr_eq_ofList_toDigits, Nat.toNat?_repr]

@[simp] theorem fnNum?_memSym : fnNum? Sel.memSym = none := by
  simp [fnNum?, Sel.memSym]

@[simp] theorem dataNum?_memSym : dataNum? Sel.memSym = none := by
  simp [dataNum?, Sel.memSym]

theorem fwdName_fnSym {mod : String} {base : Nat} {names : Array String} {g : Nat}
    (h : g < names.size) : fwdName mod base names (Sel.fnSym g) = names[g] := by
  simp [fwdName, h]

theorem fwdName_dataSym (mod : String) (base : Nat) (names : Array String) (i pc : Nat) :
    fwdName mod base names (Sel.dataSym i pc) = s!"{mod}$d{i - base}_{pc}" := by
  simp [fwdName]

@[simp] theorem fwdName_memSym (mod : String) (base : Nat) (names : Array String) :
    fwdName mod base names Sel.memSym = Sel.memSym := by
  simp [fwdName]

end Millipede.Mod
