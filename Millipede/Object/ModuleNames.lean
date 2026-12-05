module

public import Millipede.Object.Module
public import Std.Data.String.ToNat

@[expose] public section

/-!
# The names a module's object renames

Selection names function `g` of a view `Sel.fnSym g`, the buffer of the extern call at position
`pc` of function `i` `Sel.dataSym i pc`. `fwdName` reads the numbers back out of these names
and keeps any other name, such as `Sel.memSym`, which these lemmas show.
-/

namespace Millipede.Mod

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

theorem fwdName_fnSym {mod : String} {base : Nat} {names : Array String} {g : Nat}
    (h : g < names.size) : fwdName mod base names (Sel.fnSym g) = names[g] := by
  simp [fwdName, h]

end Millipede.Mod
