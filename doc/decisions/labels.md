# Labels and constant time

These notes cover information-flow labels, label variables, releases, the check over Core, its proof
of noninterference, and constant-time mode. `doc/REFERENCE.md` describes the forms under "Labels and
constant time".

## Labels in the elaborator

- Labels follow the index-and-erase pattern of units and capabilities. `Labeled ℓ T` of
  `Meta/Labeled.lean` is an abbreviation of `T`, so the type checker never compares labels. A label
  needs an order rather than equality, and putting it in `MTy` would make every comparison of types
  decide flows. `checkLabels` of `Meta/Label.lean` reads labels from the binders' syntax, walks the
  typed body once after the linearity check, and publishes `FnDecl.labels`.
- A label on a type ascription is refused, since an ascription is not a binder and its label would
  be lost. A loop's body is walked until no label changes, at most 64 times. A reference parameter
  has its target's label.
- Labels are a constant part with a set of variables, and a variable flows only to a label that
  names it, since the check cannot assume it is the top. `LabelSig` publishes the constants, the
  variables of each parameter and the result, whether the function was checked, whether it releases,
  and its lattice.

## Lengths of slices

- A slice's length is public whatever its elements' label (DECISIONS 43), and a slice is cut only
  at public bounds, in the elaborator and over Core, so a length computed from a secret is released
  first. Noninterference is stated in its standard form: two runs whose public arguments agree and
  whose slice arguments have equal lengths give the same public events, result and final values.
- Over Core a slice's length is public when the slice is fixed, so that two runs hold the same
  slice and it lies within its array in each. A fixed array keeps its length: a slice parameter's
  array, and an array bound by `let` that the body never names whole, as `namesWhole` decides from
  the syntax. A fixed slice is a slice parameter or a slice of a fixed slice or of a fixed array.
  `Cell.fixed` marks both; the check refuses a place that names a fixed array whole, so a write
  into one lands on an element and keeps its length. `Cell.seen` is the cells two related runs hold
  equal. `FnLabels.slices` says which parameters are slices and `slicesFit` checks it at each call
  and entry, and `ShapeAgree` is the hypothesis that slices have equal lengths.
- Core's check does not see types, so an array it cannot see as fixed may change its length, and a
  slice of it has its elements' label as its length's: a slice of an array behind a reference, or
  of a local array the body assigns, copies or lends whole, as `&mut buf` to a reference parameter
  does, since the callee's final value replaces the whole array. Passing such a slice to a slice
  parameter is refused over Core, which the elaborator does not foresee for a local array lent
  whole. Making every slice's length public needs Core's label proof to rely on the type check's
  invariant, that a cell holds a value of its type, which is the way to close this.
- The way chosen is to assume the type check in the label theorem, not to keep lengths in the
  label state. Untyped Core cannot keep them: a whole write under a secret condition, or a callee's
  final value, may shorten an array that a live slice views, and a slice passed after it carries
  fewer elements in one run than in the other. `TypeSound.fn_typed` proves the typing facts this
  needs at every visit of a run, `Typed.within`, that each slice lies within its array, and
  `Typed.passed`, that a call passes what fits its parameters. What remains:
  - `LabelSound.Statement` assumes `Check.fn` and `Borrow.fn` of the function, with words of 64
    bits as the type check's proof has them; `Noninterferes` takes the parameter types and assumes
    the arguments fit them; and the callees' noninterference and `MeaningFits` are assumed at each
    call site's signature, as `TypeSound.FnPremises` assumes them, in place of
    `EnvLabelled.noninterferes`.
  - `Rel` gains that every cell holding a slice holds one of the same length in both runs, which a
    slice cut at public bounds keeps, and `Keeps` keeps every cell that holds a reference, which no
    write reaches.
  - `LockOk` assumes that each run's visits lie within their arrays, which each part's lemma passes
    on from the visits of the whole, and the lemma for a call uses it so that a slice passes as
    many elements as its length in each run.
  - The check then gives every slice variable's length the public label and lets any slice pass
    to a slice parameter, and `Cell.fixed`, `namesWhole` and `SliceOk` go.
- An extern answers as many bytes for each exclusive parameter as its type's size or slice's length,
  both public, so each final value lies at the same offset in two answers, `ExclAgree`, and an
  extern's result is not joined into its final values.
- A slice argument cut at computed bounds binds the bounds first and the slice after them, which
  Core's check needs.

## The check over Core and its proof

- The elaborator's check is not the guarantee. Labels are carried to Core as `Fn.labels` and
  `Decl.labels`, a bit for secret on each parameter, final value and result, and the published
  labels of each callee. `LabelCheck.module` of `Compile/LabelCheck.lean` runs after the other
  checks of the compile, compares each function's record of its callees with what they publish, and
  checks the body against those alone, so the check is modular as linking is. A function generic
  over labels is checked once for each instantiation, `2 ^ n` for `n` variables.
- The Core check labels each cell and is flow-insensitive within a scope, so a `let` assigned a
  secret is checked again with a secret label. A reference or slice is a cell only when a `let`
  binds a borrow, a slice or a copy of another reference, and takes the label of the cell it points
  into; a reference bound any other way is refused in a function that names labels. Under a secret
  program counter, a call that reaches the world and an exit from a function with a public result
  are refused. A loop whose body may exit under a secret condition is checked again under a secret
  program counter.
- A function that releases with `declassify` or `endorse` is not checked over Core, and its labels
  are trusted, as an extern's are. The examples keep each release in a small function of its own.
- `Millipede.LabelSound.statement` proves that a function the check accepts noninterferes at every
  instantiation of its variables when its callees do for their published labels. The proof is in
  `LabelSoundRun.lean`, one run keeps what labels say and under a secret program counter changes no
  public cell or event; `LabelSoundLock.lean`, two runs under a public program counter end related;
  `LabelSoundFn.lean`, entry cells and final values; and `LabelSoundState.lean`, the store
  invariants. Because the headline gives the machine the source's events, the machine's traces
  noninterfere too.

## Constant-time mode

- The mode is recorded in `FnDecl.labels`, and it treats a parameter slice's length as public, since
  a protocol's lengths are public, and a slice's bound by `let` as its bounds'.
- The variable-latency operations belong to the target, `Toolchain.variableLatency`, but the
  elaborator does not know the target, so it refuses the union of the targets' lists, and a test
  checks that every target's list is in it.
- `mulHi` is in no target's `variableLatency`, as `*%` is not, so constant-time mode allows a
  secret operand; its patterns, `mul`, `umulh` and `mulhu`, have no branch.
- Constant time has no theorem. `Tests/MetaLabels.lean` runs Core's semantics on pairs of secrets
  and compares step counts, and the machine model is not run.
