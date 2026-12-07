# Open claims of the composition

These claims of `Millipede/Link/` stand between the headline theorem and the claims of the
passes. `Millipede.Link.Compose.x64_headline` proves the headline theorem for x86-64 Linux from
`Millipede.Link.PassClaims`, which bundles `Millipede.Inline.Statement` and the last four claims
below; `lower`'s claim is proved, by `Millipede.Lower.statement`.

- `Millipede.Link.Headline.Statement`: for every program whose modules a target compiles one at
  a time with `Millipede.Driver.compileUnit`, as `Millipede.Link.Separate` says, and whose units
  it links with `Millipede.Link.linkUnits`, the machine's run from the loaded executable never
  gets stuck, has the source reactor's trace prefixes and keeps the stack and step bounds. It
  assumes of the source only `Millipede.Link.SourceObligations`: each function of each module
  realises its spec against the specs of the functions its body calls, each an import or an
  earlier function of its module, and `init` and `step` keep an invariant of the root. Of the
  loader it assumes only that its stack region holds the stack bound.
  `Millipede.Link.SourceObligations.safe` proves from these, by the fold over modules of
  `Millipede.Link.Sources`, that the source reactor never gets stuck. Blocked by the claims
  below, from which `Millipede.Link.Compose.x64_headline` proves it for x86-64 Linux.
- `Millipede.Link.Pending.Cost.Statement`: the code of a function, which realises its symbol's
  canonical meaning when the symbols it calls realise their declarations, does so within the
  instructions its own declaration bounds a call by, when that bound is a number. The
  declaration is `Millipede.Core.Fn.costBound` of the function after the inliner, with each
  callee's declared cost in place of its name, and the build checks that the code is no longer
  than the cost model allows for one pass over the body. Blocked by a proof that the selected
  code of each Core construct takes at most the model's instructions, which no claim of the
  passes states. The step bound is checked on `countdown`, `bumper` and `multi` by the runs of
  the machine model in `Millipede/Tests/E2EPrograms.lean`.
- `Millipede.Link.Pending.Typed.Statement`: a function that passes the type and borrow checks,
  with the signatures of its own calls, gives only results a call can write as its outcome, as
  `Millipede.Link.MeaningRepresentable` says, and gives back no reference when passed none, as
  `Millipede.Inline.RefFree` says, when the functions it calls do the same at the signatures it
  calls them at. Blocked by a proof that evaluation keeps the types the checks give a body, so
  that a checked function given values of its parameter types gives back values of its result
  type and slices of their lengths.
- `Millipede.Link.Pending.UnitBuilt.Statement`: a concrete module, one that defines no generic
  function and calls no instance, that `Millipede.Driver.compileUnit`
  compiles to a unit, in a setting that places it as `Millipede.Link.UnitPlaced` says and whose
  meanings give its own symbols and the bodies its imports publish their functions' meanings,
  has a `Millipede.Link.UnitBuild` of that compile: its functions are the module's, each lowered
  and compiled from the inliner's output, its patched bytes placed at its symbol's address, its
  calls made at their callees' signatures, its data block aligned in its frame, its stack and
  cost those of its declaration, and each calling only functions before it, declarations of the
  compile or C functions the unit lists. Blocked by a proof that reads the stages of
  `Millipede.Driver.compileUnit` for each function. `Millipede/Tests/BuiltCheck.lean` checks the
  parts that do not depend on placement on every function of `countdown`, `bumper` and `multi`.
- `Millipede.Link.Pending.Built.Statement`: for every run the headline is about on x86-64 Linux
  and its compiles in link order, the link and the loader give what
  `Millipede.Link.ProgramBuilt` lists: each module placed as `Millipede.Link.UnitPlaced` says,
  its functions' patched bytes at their symbols' addresses with no C entry there and its
  declarations giving their symbols' signatures, stacks and costs; and the reactor's code
  assembled and patched at the entry, with the stacks and costs of `init` and `step` within the
  stack region and the program's bounds. Blocked by a proof that the patched bytes of each
  function lie in the loaded memory where `Millipede.Linker.link_relocation` and
  `Millipede.Loader.load_executableBytes` put them, and by one that reads `init`'s and `step`'s
  bounds off `Millipede.Link.linkUnits`. `Millipede/Tests/NonVacuous.lean` checks the data of
  the reactor's code on `countdown`, `bumper` and `multi`, and the premises of
  `Millipede.Link.core_realises` at a call of `countdown_step`.
