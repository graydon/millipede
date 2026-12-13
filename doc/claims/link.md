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
  earlier function of its module, and `init` and `step` keep an invariant of the root. Of the
  loader it assumes only that its stack region holds the stack bound.
  `Millipede.Link.SourceObligations.safe` proves from these, by the fold over modules of
  `Millipede.Link.Sources`, that the source reactor never gets stuck. It is proved for x86-64,
  AArch64 and RISC-V 64 Linux with no further assumption, by `Millipede.Link.Compose.x64_headline`,
  `Millipede.Link.Compose.a64_headline` and `Millipede.Link.Compose.rv64_headline`, and stays a
  statement because it is stated for every target.
- `Millipede.Link.Pending.CCall.Statement`: a C entry that the target's table makes from a
  function's symbol and signature, whose call is one step that makes one extern call against the
  oracle, realises Core's extern call of that function at that signature, up to the bytes above a
  narrow result. `Millipede.Link.ProgramCode.CFn.of_claim` builds the program's C function from
  it. It is proved for every target whose C step means `Millipede.cCallMeaning` of
  `CEntry.ofSig`, by `Millipede.Link.Pending.CCall.of_ofSig` from
  `Millipede.Lower.Sim.cCallMeaning_realises`, which follows the parameters one at a time as
  `Lower.Sim.syscall_perform` does for system calls, over references, slices of any element, the
  hidden result pointer and results of one or two words. For x86-64 it is
  `Millipede.Link.Compose.x64_ccall`. AArch64 and RISC-V have no C entry, so their statement
  holds of an empty table. `Millipede.Tests.CCallRealises` evaluates its conclusion on calls of
  each kind.

The headline covers programs that call no C. The theorems of a function and of a module,
`Millipede.Link.FnBuild.realises` and `Millipede.Link.UnitBuild.realises`, hold for functions that
call C functions that are the program's, `Millipede.Link.ProgramCode.CFn`, and the headline for a
program with C is stated, not proved:

- `Millipede.Link.Headline.CStatement`: for every program whose units call C, with its C units
  linked in the same call of `linkUnits`, every oracle, loader start, table of C addresses `cAddr`
  whose entries `CEntry.ofSig` makes (`CLinked`, `LinkTarget.semanticsC`) and that is apart from
  the Millipede symbols' addresses (`CApart`), the machine's run has the four properties of
  `Headline.Holds`. The trusted assumption is explicit and is not a hypothesis of the theorem but the
  machine model's: a call of a C address is one step that makes one extern call, as
  `Millipede.Link.Pending.CCall.Statement` states and proves, so the C code is assumed to conform to the C
  convention (`DECISIONS.md` 31). `Millipede.Link.Headline.Statement` is the case of no C unit and no call. What
  blocks it: the proof of the reactor and the passes for the machine environment `withC env
  entries`, in place of `loadEnv`, which is `Compose.link_headline`'s `ReactorCode` and `Realises`
  facts over `ProgramCode.env`, whose `noC` field must come from `CApart` and the loaded symbol
  addresses, and `ProgramCode.CFn`'s `made`, `entry` and `stackRoom` fields, which come from
  `CLinked`, from `Steps.cDefined` (each C import of a Millipede unit is defined by a C unit and
  declared by no Millipede unit) and from the declared `stack` of the C function.
- The stack and step bounds of a program with C. A C function that declares its `cost` and
  `stack` with `mp extern c` has a declaration, `Millipede.Driver.cDecl`, among those its module is
  compiled against, so `Millipede.Driver.bounds` bounds its callers by them, and a C function that
  declares less than both leaves its callers unbounded. The declared bounds are trusted, and the
  theorems of a module do not yet discharge the declaration of a C function among its imports as
  they discharge another import's.
- A link that leaves the C symbols unresolved for a loader to supply. `linkUnits` accepts C
  functions as units that declare nothing, linked in the same call (the stand-in for the system
  linker's step, `Tests/CLink.lean`), and `Steps.noC` now says that without C units no unit calls C;
  the object linker has no absolute addresses for C symbols, and without them the linked image
  cannot reach a C function placed elsewhere.
