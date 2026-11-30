module

@[expose] public section

/-!
# Labelled types

`Sec ℓ T` is a value of type `T` labelled `ℓ`, where `ℓ` is an information-flow label such as
`Integ.untrusted` or `Conf.secret`. It is a surface type only, as `Q u` is for quantities. `mp def`
reads the label from a parameter, result or structure field of type `Sec ℓ T` and erases the type
to `T`, so the value is a `T` in Core, at run time and in the normal form that proofs see.

`Sec` reduces to `T`, which lets a structure with a field of type `Sec ℓ T` derive `Data` as if
the field had type `T`. `LabelType L` names the lattice of the labels written in the current
section, so that `Sec .untrusted T` can be written without naming the lattice; `mp policy`
declares it.

## Theorem map

This file declares the type and the class and proves nothing.
-/

namespace Millipede

/-- The lattice `L` of the labels written in `Sec ℓ T` in the current section. -/
class LabelType (L : outParam Type) : Prop where

/-- A value of type `T` labelled `ℓ`. -/
@[reducible] def Sec {L : Type} [LabelType L] (_ℓ : L) (T : Type) : Type := T

end Millipede
