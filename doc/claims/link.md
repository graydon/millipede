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
  than the cost model allows for one pass over the body. `Millipede.Lower.statement` proves the
  first half of the bound: the Flat run of a lowered function charges one unit of cost for each
  node of Core's run, which `Millipede.Lower.Sim.Inv.cost` carries, so it charges at most
  `Millipede.Core.Exp.stepBound` of the body. The machine's steps are blocked by two proofs that
  no theorem states. The first is that the selected code between two units of cost takes at most
  the instructions the cost model gives a node. The length check does not give it, because the
  declared bound charges the larger branch of a choice once, and the check sums the code of every
  branch, so a node could hold more instructions than the model gives it and the check would
  still pass. The second is that the calls a run makes of each callee stay within the count of
  calls that `Millipede.Core.Exp.callCount` gives, which Core's semantics does not record. The
  step bound is checked on `countdown`, `bumper` and `multi` by the runs of the machine model in
  `Millipede/Tests/E2EPrograms.lean`.
- `Millipede.Link.Pending.CCall.Statement`: a C entry that the target's table makes from a
  function's symbol and signature, whose call is one step that makes one extern call against the
  oracle, realises Core's extern call of that function at that signature, up to the bytes above a
  narrow result. `Millipede.Link.ProgramCode.CFn.of_claim` builds the program's C function from it.
  Blocked by a proof, for `Millipede.cCallMeaning` and `CEntry.ofSig`, that follows the
  parameters one at a time as `Lower.Sim.syscall_perform` does for system calls, over references,
  byte slices, the hidden result pointer and two-word results. `Millipede.Tests.CCallRealises`
  evaluates its conclusion on calls of each of these kinds.

The headline covers programs that call no C. The theorems of a function and of a module,
`Millipede.Link.FnBuild.realises` and `Millipede.Link.UnitBuild.realises`, hold for functions that
call C functions that are the program's, `Millipede.Link.ProgramCode.CFn`, but the link does not
give a program one, for two reasons. `Millipede.Link.linkUnits` takes no object that defines a C
function, so `Millipede.Link.Steps.noC` shows that a linked program calls none, and the machine
environment of a loaded program, `Millipede.Link.LinkTarget.loadEnv`, has no C entries, which the
link would have to place at the addresses it gives the symbols. A C function that declares its
`cost` and `stack` with `mp extern c` has a declaration, `Millipede.Driver.cDecl`, among those its
module is compiled against, so `Millipede.Driver.bounds` bounds its callers by them; a C function
that declares less than both leaves its callers unbounded, and a program with such a caller has no
stack bound, so the machine may fault at the end of its stack. The declared bounds are trusted, and
the theorems of a module do not yet discharge the declaration of a C function among its imports as
they discharge another import's.
