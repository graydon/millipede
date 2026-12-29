module

public import Millipede.Meta.Data

/-!
# Units of measure

A quantity `Q u` is a word that counts one category of thing at one scale, its unit `u`. A program
declares its dimensions as a Lean type, such as an enum with `time` and `bytes`, and each unit as
a `Measure`: a dimension and the number of base units, the smallest of the dimension, in one of
this unit. A unit is a type index, which the elaborator compares and erases, so `Q ns` and
`Q ms` are different types whose Core type is that of a structure holding one `UInt64`.

`mp def` lets `+`, `-` and `%` and the comparisons take two quantities of one unit, multiplies
and divides a quantity by a plain number, and divides two quantities of one unit into a plain
number. Multiplying two quantities is refused, because there is no algebra of dimensions.
`Q.conv q` converts `q` to the unit of the same dimension that its context expects, multiplying
by the exact factor from a coarse unit to a fine one, which carries the obligation that the product
fits, or dividing by it from a fine unit to a coarse one, which rounds down.
-/

namespace Millipede

/-- A unit of the dimensions `D`: a dimension and the number of base units in one of this unit.
This is data, which the elaborator reads when it converts between units. -/
public structure Measure (D : Type) where
  /-- the dimension the unit measures -/
  dim : D
  /-- the number of base units, the smallest of the dimension, in one of this unit -/
  perBase : Nat

@[expose] public section

/-- A quantity of the unit `u`, a word whose value counts units `u`. -/
structure Q {D : Type} (u : Measure D) where
  /-- the number of units -/
  val : UInt64
  deriving DecidableEq

end

/-- A quantity is laid out as the structure of its word, whatever its unit, as `deriving Data`
lays out a structure. -/
public instance {D : Type} {u : Measure D} : Data (Q u) where
  ty := Core.Ty.struct (Core.TyList.ofList [Data.ty UInt64]) false
  toVal q := Core.Val.agg [Data.toVal q.val]

/-- The encoding of a quantity, which the proofs of `f.denote_eq` rewrite with. -/
@[simp]
public theorem Q.toVal_eq {D : Type} {u : Measure D} (q : Q u) :
    Data.toVal q = Core.Val.agg [Data.toVal q.val] :=
  (rfl)

/-- The quantity `q` in the unit `v`: its number of base units divided by the base units in one
`v`, rounded down and wrapped to a word. `mp def` recognises a call of this function, refuses
units of different dimensions or scales that do not divide, and adds the obligation that a product
fits in a word, so a checked body never wraps. -/
@[expose]
public def Q.conv {D : Type} {u v : Measure D} (q : Q u) : Q v :=
  ⟨(q.val.toNat * u.perBase / v.perBase).toUInt64⟩

end Millipede
