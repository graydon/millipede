# Language extensions

This document summarises the status of the fourteen proposed language features and the six
general mechanisms that carry them. Full usage and syntax live in `doc/REFERENCE.md`.

## Architectural boundary

Surface types carry `MTy`, whose `MTy.core` erases Lean names, type indices, units, labels,
ghost proposition fields, and capability tokens. Because `FnDecl` (`Meta/Registry.lean`) and
`Core.Decl` (`Core/Decl.lean`) publish module interfaces, these mechanisms stay module-at-a-time
and leave Core semantics, `lower`, the backend, and the headline theorem unchanged. Two exceptions
remain absent from Core/surface: `Exp.borrow2` (double borrow) and `Ty.slots` (`Slots T n`) exist
in Core without surface syntax.

## Built features and mechanisms

| feature / mechanism | status & key locations |
|---|---|
| Structures, enums, `extends` parent (`toParent`) | built (`Meta/Derive.lean`, `Tests/Meta.lean`, `Tests/MetaIndices.lean`) |
| Generic structures & nested generic calls | built (`Meta/Generic.lean`, `Lib/Vec.lean`) |
| Accessors & element loops (place aliases) | built (`Meta/Place.lean`, `Meta/Accessor.lean`, `Tests/MetaPlace.lean`) |
| Linear values, `deriving Linear, Data`, `replace` | built (`Meta/Linear.lean`, `Compile/Borrow.lean`, `Examples/Small/Tokens.lean`) |
| Effectful normal forms & trace contracts | built (`Meta/Effect.lean`, `Link.Headline.Holds.prefixTraces_of_invariant`) |
| Temporal logic & two-party protocol monitors | built (`Meta/Trace.lean`, `Meta/TwoParty.lean`, `Monitor.project_coupled`) |
| Typestate via type indices | built (`Tests/MetaIndices.lean`) |
| Ghost proposition fields & refinements | built (`Meta/Ghost.lean`, `Tests/Ghost.lean`, `Lib/Bump.lean`) |
| Units of measure `Q u` & `Q.conv` | built (`Meta/Units.lean`, `Meta/Quantity.lean`) |
| Effect sets & capability tokens `Cap` | built (`Meta/Cap.lean`, `Meta/Capability.lean`, `Core.Fn.meaning_appendsOnly`) |
| Information-flow labels & Core noninterference | built (`Meta/Label.lean`, `Compile/LabelCheck.lean`, `LabelSound.statement`) |
| Constant-time mode `mp.constantTime` | built at source (`Examples/Crypto/CtA.lean`, `CtB.lean`) |
| Slices `&[T]`, `&mut [T]`, cursors & writers | built (`Meta/Slice.lean`, `Tests/MetaSlice.lean`) |

## Open, deferred, and cut items

- **Generators:** deferred by `EXTENSIONS_PLAN.md`; index/slice loops cover iteration and loop
  invariants remain the hard part.
- **Derived serialisation (`deriving Wire`):** cut by `EXTENSIONS_PLAN.md`; real wire formats do
  not match Core's padded 8-byte `usize` layout, so format code uses byte-order fields,
  bitfields, and cursors.
- **Multiparty session types (>2 parties, global syntax, typed `Chan`):** not built; replaced by
  `Trace.Monitor` and `Monitor.project` for two parties.
- **Refinement `?` runtime check returning `Result`:** open (written with `if` today).
- **Capabilities:** ledger entry for granted token classes and per-function trace theorem are open.
- **Information flow & constant time:** functions using `declassify` or `endorse` are trusted
  rather than checked, whole-program noninterference is open, a slice of a secret local array has
  a secret length over Core, and a machine-level constant-time theorem is open (tested on pairs of
  secrets in Core; machine preservation is not in the ledger).
- **Record extension:** width subtyping on `&mut` and row polymorphism are open (avoided for
  DECISIONS 23 call-copy semantics).
- **Units:** unit polymorphism is deferred (`DECISIONS.md` item 6).
- **Default linearity:** making user types linear by default unless marked copyable is an open
  owner decision in `Meta/Derive.lean`.
