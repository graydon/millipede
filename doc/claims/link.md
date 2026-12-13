# Open claims of the composition

These claims of `Millipede/Link/` stand between the headline theorem and the claims of the
passes. The claims of the passes are proved, the inliner's by `Millipede.Inline.statement` and
`lower`'s by `Millipede.Lower.statement`; the code of a function keeps the cost its declaration
states, by `Millipede.Link.FnBuild.coreWithin`; a checked function gives back what fits its
signature and no reference when its callees do, by `Millipede.TypeSound.fn_fits` and
`Millipede.TypeSound.fn_refFree`; the compile of each module gives its functions built as the
composition needs them, by `Millipede.Link.unitBuilt`; and the link and the loader place each
module and the reactor, by `Millipede.Link.programBuilt`.

- `Millipede.Link.Headline.Statement`: for every program whose modules a target compiles one at
  a time with `Millipede.Driver.compileUnit`, as `Millipede.Link.Separate` says, and whose units
  it links with `Millipede.Link.linkUnits`, the machine's run from the loaded executable never
  gets stuck, has the source reactor's trace prefixes and keeps the stack and step bounds. It
  assumes of the source only `Millipede.Link.SourceObligations`: each function of each module
  realises its spec against the specs of the functions its body calls, each an import or an
  earlier function of its module, and `init` and `step` keep an invariant of the root.
  `Millipede.Link.SourceObligations.safe` proves from these, by the fold over modules of
  `Millipede.Link.Sources`, that the source reactor never gets stuck. Of the loader it assumes
  only that its stack region holds the stack of the code, `Millipede.Link.Build.codeStack`: the
  reactor's frame and the larger declared stack of `init` and `step`. It is proved for x86-64,
  AArch64 and RISC-V 64 Linux with no further assumption, by `Millipede.Link.Compose.x64_headline`,
  `Millipede.Link.Compose.a64_headline` and `Millipede.Link.Compose.rv64_headline`, and stays a
  statement because it is stated for every target.
- `Millipede.Link.InstanceCost.Statement`: the code of an instance of a generic function that
  `Millipede.Driver.compileInstance` accepts costs at most what the instance's declaration bounds
  a call by: when that declaration bounds it by a number, the declaration
  `Millipede.Driver.declare` computes from the code bounds it by one no larger. Each compile of an
  instance in `Millipede.Link.Separate`, `Millipede.Link.CompileStep.Compiles.inst`, assumes it of
  its instance, so the headline covers a program with instances only when it holds of each. It is
  false in general: the declaration of a generic function bounds its cost under the cost model,
  `Millipede.Driver.modelCost`, while the declaration from code is `Driver.costFactor` times twice
  the selected code, which is larger for small bodies. `Millipede/Tests/Programs/GenericHeadline.lean`
  computes it, and it fails for the three instances of the program `generic`, by a factor of about
  six, and for three of the six instances of `stack`. What blocks it is the driver: once the
  declaration of a generic function bounds the cost from code, as `Driver.bounds` does for a
  function that is not generic, `compileInstance` can check the instance's code against it and the
  claim follows from that check, as `Millipede.Driver.InstanceBuild` records the stack's.
- `Millipede.Link.Pending.CCall.Statement`: a C entry that the target's table makes from a
  function's symbol and signature, whose call is one step that makes one extern call against the
  oracle, realises Core's extern call of that function at that signature, up to the bytes above a
  narrow result. `Millipede.Link.ProgramCode.CFn.of_claim` builds the program's C function from
  it. It is proved for every target whose C step means `Millipede.cCallMeaning` of
  `CEntry.ofSig`, by `Millipede.Link.Pending.CCall.of_ofSig` and `Millipede.Link.Pending.CCall.of_table` from
  `Millipede.Lower.Sim.cCallMeaning_realises`, which follows the parameters one at a time as
  `Lower.Sim.syscall_perform` does for system calls, over references, slices of any element, the
  hidden result pointer and results of one or two words. It is `Millipede.Link.Compose.x64_ccall`
  for x86-64, `Millipede.Link.Compose.a64_ccall` for AArch64 and
  `Millipede.Link.Compose.rv64_ccall` for RISC-V 64. `Millipede.Tests.CCallRealises` evaluates its conclusion on calls of
  each kind.

The headline for a program that calls C, `Millipede.Link.Headline.CStatement`, is proved for
x86-64 Linux by `Millipede.Link.Compose.x64_cheadline`, with no further assumption: for every
program whose units call C, with its C functions linked in the same call of `linkUnits` as C
objects or given at their addresses (`cSymbols`), every oracle and loader start, when the machine
holds the entries `Millipede.Link.cEntries` makes at the addresses the build gives the C functions,
`Build.cAddress`, for the signatures at which the program calls them, `CallSites`, the machine's
run has the four properties of `Headline.Holds`. The link refuses a symbol a unit declares at the
address of a C function a unit calls, so `Millipede.Link.Build.cAddress_apart` proves what the
hypothesis `CApart` used to assume. The trusted assumption is the machine
model's, not a hypothesis: a call of a C entry is one step that makes one extern call, so the C code
is assumed to conform to the C convention (`DECISIONS.md` 31). `Compose.link_cheadline` proves it
for any Linux target from `LinkTarget.CFacts`, which x86-64, AArch64 and RISC-V 64 prove as
`X64.link_cfacts`, `A64.link_cfacts` and `RV64.link_cfacts`, so `Millipede.Link.Compose.a64_cheadline`
and `Millipede.Link.Compose.rv64_cheadline` prove it for those targets. Both headlines are
`Millipede.Link.Compose.link_run` for one run, whose machine `HeadlineRun.CLinked` describes, and
`Millipede.Link.Headline.Statement` is the run with no C unit and no entry.

The statement as first written was false in three ways, each now fixed. It took any table of
addresses rather than the build's, and `Tests/CLink.lean` runs a table one byte off to a
different trace. It assumed only that the stack region holds the stack bound, which a program that
calls C does not have, so a tiny stack region met it; it now assumes `Build.codeStack ≤ stackSize`.
And it allowed two entries at one address, two symbols or one symbol at two signatures, which the
machine's lookup by address cannot tell apart; `cEntries` now refuses them.
- The stack and step bounds of a program with C. A C function that declares its `cost` and
  `stack` with `mp extern c` has a declaration, `Millipede.Driver.cDecl`, among those its module is
  compiled against, so `Millipede.Driver.bounds` bounds its callers by them, and a C function that
  declares less than both leaves its callers unbounded. The declared bounds are trusted, and the
  theorems of a module do not yet discharge the declaration of a C function among its imports as
  they discharge another import's.

`linkUnits` takes a C function in one of two ways: as a unit that declares nothing, whose object
the linker places, or with its address, `Linker.LinkOptions.cSymbols`, where the system places it,
which the resolution starts from as an export, so that no object may define it. The address is
in the image's addresses, and a load bias moves it with the image, as when the system linker
places the C code in the same image. `Steps.noC` says that with neither no unit calls C.
