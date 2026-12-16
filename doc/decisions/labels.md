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

- A slice's length is public whatever its elements' label, and a slice is cut only at public
  bounds in the elaborator and over Core, so a length computed from a secret is released first.
  Noninterference takes its standard form, in which two runs whose arguments fit the parameter
  types, agree on their public parts and pass equal lengths for their slice parameters give the same
  public events, result and final values.
- Three designs exist for slice lengths under information flow. Giving a slice's length the same
  label as its elements catches secret-length leaks directly, which forces protocol and
  cryptographic code to call `declassify` on lengths and drops those functions out of Core's
  checked proof. Carrying two separate labels on every slice distinguishes secret-length views from
  public-length ones, which doubles label polymorphism and multiplies Core's `2 ^ n` instantiation
  checks. Keeping every slice's length public while requiring public cut bounds fits a language
  without a heap where constant-time loops and I/O require public sizes, while still catching
  secret-length leaks at the cut site. Code that tracks a secret length without releasing it
  carries a fixed-capacity array together with a secret `usize` count rather than a slice.
- Existing label-checked languages divide along the same line. Constant-time systems languages such
  as FaCT, Jasmin, HACL* and CT-Wasm keep buffer lengths public and require public bounds for
  loops and memory access, whereas general-purpose information-flow languages such as Jif,
  FlowCaml and LIO carry separate labels for container length and elements.
- Untyped Core cannot keep array lengths on its own because a whole assignment or an exclusive
  write-back may replace an array with one of another length while a slice views it.
  `LabelSound.Statement` therefore assumes `Check.fn` and `Borrow.fn` of the function with 64-bit
  words as the type check's proof has them, `Noninterferes` assumes that the arguments fit the
  parameter types, and each callee's noninterference and `MeaningFits` are assumed at each call
  site's signature as `TypeSound.FnPremises` assumes them.
- `TypeSound.fn_typed` gives `Typed` at every visit of a run, which supplies `Typed.within` so every
  live slice lies within its array, `Typed.call_slice` so a variable passed to a slice parameter
  holds a slice, and `Typed.passed` so a call passes values that fit its parameters.
- Core's label check gives every slice variable's length the public label and lets any slice pass
  to a slice parameter, and `FnLabels.slices` says which parameters are slices so `slicesFit` and
  `ShapeAgree` check and state equal slice lengths at each call and entry.
- `Rel` requires both stores to hold, to agree on every public cell, to hold a slice of the same
  length in both runs at every slice cell and to agree on public events, which a slice cut at
  public bounds preserves. `Keeps` preserves every public cell and every cell holding a reference
  or slice, because no write targets one directly.
- `LockOk` assumes that every visit of each run is typed and that each call site's function
  noninterferes at its signature, which each term's lemma passes on from the visits and call sites
  of the whole, so the call lemma passes equal-length slices that fit the callee's signature.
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
- `Millipede.LabelSound.statement` proves that a function whose label, type and borrow checks
  succeed noninterferes at every instantiation of its variables when its callees do at each call
  site's signature. The proof is in `LabelSoundRun.lean`, one run keeps what labels say and under a
  secret program counter changes no public cell, reference cell or event; `LabelSoundLock.lean`, two
  runs under a public program counter end related; `LabelSoundFn.lean`, entry cells and final
  values; and `LabelSoundState.lean`, the store invariants. Because the headline gives the machine
  the source's events, the machine's traces noninterfere too.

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
