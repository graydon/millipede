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
  `Millipede.Core.Exp.stepBound` of the body. The machine's steps are no longer blocked by a
  missing proof but by a restatement the build cannot yet carry. The cost infrastructure is for
  denial of service, so the bound need not be tight, only a declared function the build checks,
  linear in what an attacker controls. The proved pieces are these.
  `Millipede.Backend.select_correct_within` proves for every target, from its laws, that selected
  code runs a Lin function in at most `(n + 1) * (2 * length + limit)` machine steps when Lin runs
  it in `n` steps, `length` the instructions of the selected code and `limit` the largest cost of a
  callee, which `Millipede.Backend.SelTarget.SelectCorrectWithin` states. Each target's laws give at
  most two machine steps for a step of the selected code (`Laws.assembledRuns`), and each
  pattern at most as many steps as its code has instructions (`Patterns.bin_runs`), which x86-64,
  AArch64 and RISC-V prove. `Millipede.Lin.Ranked.steps_le`, `Millipede.Lin.Fn.runs_bounded` and
  `Millipede.Lin.tickSpan_ranked` prove that a Lin function whose every cycle charges cost, which
  `Millipede.Lin.tickSpan` checks by ranks, returns in at most `(cost + 1) * span` steps.
  `Millipede.Link.core_realises_within` joins these with `Lower.statement`: the machine code of a
  compiled Core function realises its Core meaning in at most `machineBound (stepBound body) span
  length limit` steps, each callee realising its meaning within a cost. The remaining claim is
  that the build declares `machineBound` as a function of the code: `Driver.bounds` would take
  `((stepBound + 1) * span + 1) * (2 * length)` plus `(stepBound + 1) * span + 1` times the
  declared cost of each callee in its code, in place of `Core.Fn.costBound`, and
  `Driver.checkCodeLength` would require `Lin.tickSpan` to exist. That bounds the calls of a callee
  by the number of ticks and needs no `Exp.callCount`. On `countdown_step` it gives about 2150 instructions
  where the model of one pass gives 2048 and the machine takes 52 for a whole run of the program.
  It is blocked by the word loops of `Lower.wordLoop`, which copy or zero an aggregate of more than
  64 bytes in a Flat loop with no `tick`, so `Lin.tickSpan` fails on a function that names an array
  of 64 words, as `wide` in `Tests/E2EPrograms.lean` does. A tick in each iteration would change
  Flat's cost, which `Lower.Sim.Inv.cost` proves to be one unit for each Core node; the way
  through is a cost model that charges the words of a node, with that proof redone for the word
  loops, or a bound on the iterations of such a loop that the check can read. The step bound is
  checked on `countdown`, `bumper` and `multi` by the runs of the machine model in
  `Millipede/Tests/E2EPrograms.lean`.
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
