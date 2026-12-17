# Open claims of the elaborator

The elaborator in `Millipede/Meta/` defines no open claim, and it adds none for the functions it
defines. `mp def` proves `f.denote_eq` from `Typed.Exp.agrees` of `Millipede/Translate/Sound.lean`
for every function with a normal form, and proves `f.safe` and `f.contract` from `f.denote_eq`
and the normal form's specification for every environment that meets the callees' specs.

The Core statements of a generic function cover every instance at once, and `Millipede/Tests/Meta.lean`,
`Millipede/Tests/MetaEffect.lean` and `Millipede/Tests/MetaGeneric.lean` test the elaborator.
