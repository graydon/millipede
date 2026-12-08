# Open claims of the composition

These claims of `Millipede/Link/` stand between the headline theorem and the claims of the
passes. `Millipede.Link.Compose.x64_headline` proves the headline theorem for x86-64 Linux from
`Millipede.Link.PassClaims`, which bundles the last two claims below. The claims of the passes
are proved, the inliner's by `Millipede.Inline.statement` and `lower`'s by
`Millipede.Lower.statement`, the compile of each module gives its functions built as the
composition needs them, by `Millipede.Link.unitBuilt`, and the link and the loader place each
module and the reactor, by `Millipede.Link.programBuilt`.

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
