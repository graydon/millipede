# Open claims of the composition

These claims of `Millipede/Link/` stand between the headline theorem and the claims of the
passes. `Millipede.Link.Compose.x64_headline` proves the headline theorem for x86-64 Linux from
`Millipede.Link.PassClaims`, which holds `Millipede.Link.Pending.Cost.Statement`. The claims of the passes are
proved, the inliner's by `Millipede.Inline.statement` and `lower`'s by
`Millipede.Lower.statement`; a checked function gives back what fits its signature and no
reference when its callees do, by `Millipede.TypeSound.fn_fits` and
`Millipede.TypeSound.fn_refFree`; the compile of each module gives its functions built as the
composition needs them, by `Millipede.Link.unitBuilt`; and the link and the loader place each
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
- `Millipede.Link.Pending.CCall.Statement`: a C entry that the target's table makes from a
  function's symbol and signature, whose call is one step that makes one extern call against the
  oracle, realises Core's extern call of that function at that signature, up to the bytes above a
  narrow result. `Millipede.Link.ProgramCode.CFn.of_claim` builds the program's C function from it.
  Blocked by a proof, for `Millipede.X64.cCallMeaning` and `CEntry.ofSig`, that follows the
  parameters one at a time as `Lower.Sim.syscall_perform` does for system calls, over references,
  byte slices, the hidden result pointer and two-word results. `Millipede.Tests.CCallRealises`
  evaluates its conclusion on calls of each of these kinds.

The headline covers programs that call no C. The theorems of a function and of a module,
`Millipede.Link.FnBuild.realises` and `Millipede.Link.UnitBuild.realises`, hold for functions that
call C functions that are the program's, `Millipede.Link.ProgramCode.CFn`, but the link does not
give a program one, for three reasons. `Millipede.Link.linkUnits` takes no object that defines a C
function, so `Millipede.Link.Steps.noC` shows that a linked program calls none, and the machine
environment of a loaded program, `Millipede.Link.LinkTarget.loadEnv`, has no C entries, which the
link would have to place at the addresses it gives the symbols. `Millipede.Driver.bounds` leaves
the bounds of a function that calls C unbounded, because a C function has no declaration, so such
a program has no stack bound and the machine may fault at the end of its stack; `mp extern c` has
no `cost` and `stack`. And `Millipede.Link.unitBuilt` is proved for units that call no C, because
the stack of a call of C, which `CFn` bounds below by the return address, is not part of the
declaration that `Millipede.Link.FnBuild.stack` equates it with.
