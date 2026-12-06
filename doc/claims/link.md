# Open claims of the composition

These claims of `Millipede/Link/` stand between the headline theorem and the claims of the
passes. `Millipede.Link.Compose.x64_headline` proves the headline theorem for x86-64 Linux from
the second.

- `Millipede.Link.Headline.Statement`: for every program whose modules a target compiles one at
  a time with `Millipede.Driver.compileUnit`, as `Millipede.Link.Separate` says, and whose units
  it links with `Millipede.Link.linkUnits`, the machine's run from the loaded executable never
  gets stuck, has the source reactor's trace prefixes and keeps the stack and step bounds. It
  assumes of the source only `Millipede.Link.SourceObligations`: each function of each module
  realises its spec against the specs of the functions its body calls, each an import or an
  earlier function of its module, and `init` and `step` keep an invariant of the root. Of the
  loader it assumes that the stack lies above the first page and below `2^47`.
  `Millipede.Link.SourceObligations.safe` proves from these, by the fold over modules of
  `Millipede.Link.Sources`, that the source reactor never gets stuck. Blocked by the claim below,
  from which `Millipede.Link.Compose.x64_headline` proves it for x86-64 Linux.
- `Millipede.Link.Pending.ReactorCode.Statement`: for every run the headline is about on x86-64
  Linux, the build and the loader place the reactor's code `X64.reactorInstrs` at the entry,
  assembled and patched to reach `init` and `step`, among pieces of code the loaded memory holds,
  and place the code of `init` and `step` where those calls reach it, realising each function's
  Core meaning, as `Millipede.Link.RealisesCore` says, within a stack that fits the stack region
  and the stack bound and within the step bound. `Millipede.Link.reactorSim` proves from it that
  the machine simulates the source reactor. Blocked by four proofs. The first places the bytes:
  the patched bytes of each part lie in the loaded memory where `Millipede.Linker.link_relocation`
  and `Millipede.Loader.load_executableBytes` put them, the image fitting the executable's fields
  as `X64.linkElf` checks. The second composes `Millipede.Link.core_realises` over each module's
  functions with `Millipede.Link.realise_modules`, in the environment `Millipede.Link.canonicalCalls`,
  and fails as the claims stand: `Millipede.Lower.Statement` fixes only the value bytes of a result
  narrower than its words, while `X64.ExitOk` asks the callee's code for the exact words the
  environment gives, so one of the two must change; the writes of the finals are not proved
  either. The third bounds the instructions of a call, which no claim of the passes does. The
  fourth reaches the source meanings through `Millipede.Inline.Statement`, because the code is
  compiled from the module after the inliner. `Millipede/Tests/NonVacuous.lean` checks every
  premise but the realisations of `init` and `step` on `countdown`, `bumper` and `multi`, and the
  premises of `core_realises` at a call of `countdown_step`.
