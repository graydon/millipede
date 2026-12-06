# Open claims of the composition

These claims of `Millipede/Link/` stand between the headline theorem and the claims of the
passes. `Millipede.Link.Compose.x64_headline` proves the headline theorem for x86-64 Linux from
the second.

- `Millipede.Link.Headline.Statement`: for every program whose modules a target compiles one at
  a time with `Millipede.Driver.compileUnit`, as `Millipede.Link.Separate` says, and whose units
  it links with `Millipede.Link.linkUnits`, the machine's run from
  the loaded executable never gets stuck, has the source reactor's trace prefixes and keeps the
  stack and step bounds. It assumes of the source only `Millipede.Link.SourceObligations`: each
  function of each module realises its spec against the specs of the functions its body calls,
  each an import or an earlier function of its module, and `init` and `step` keep an invariant
  of the root.
  `Millipede.Link.SourceObligations.safe` proves from these, by the fold over modules of
  `Millipede.Link.Sources`, that the source reactor never gets stuck. Blocked by the claim below,
  from which `Millipede.Link.Compose.x64_headline` proves it for x86-64 Linux.
- `Millipede.Link.Pending.ReactorSim.Statement`: for every program compiled and linked as above, a
  simulation
  of the source reactor by the machine matches the reactor's start with the machine's, answers
  each reactor step within the step bound, and keeps the stack pointer within the stack bound at
  every matched state and along every answer. Blocked by four proofs. The first shows that
  `Millipede.Link.canonicalCalls` realises each callee's Core meaning, as `Lower.EnvRealises` asks,
  and that the machine code of a callee realises it, as `X64.CalleesRealise` asks; the read-back
  of arguments, `Millipede.Link.decodeArgs_of_represents`, and the regions and worlds are proved,
  and the writes of the finals are not. The second composes `Millipede.Link.core_realises` over
  each module's functions with `Millipede.Link.realise_modules`, one module at a time, each
  against the declarations of the functions it imports and the claim that their code keeps the
  cost and stack those declarations state, placing each function where the linker and loader
  put it. The third runs the reactor's code `X64.reactorInstrs` with
  `Millipede.X64.assembledRuns`. The fourth shows that the machine ends the process at the first
  event that ends it. `Millipede/Tests/E2EPrograms.lean` checks the conclusion on four
  programs, one of them linked from three separately compiled modules, and `Millipede/Tests/NonVacuous.lean` checks that the premises of the composed
  theorems hold together on them, at a call of a function of the program included, and proves the
  source obligations of `bumper`.
