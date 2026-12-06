# Open claims of the composition

These claims of `Millipede/Link/` stand between the headline theorem and the claims of the
passes. `Millipede.Link.Compose.x64_headline` proves the headline theorem for x86-64 Linux from
the second.

- `Millipede.Link.Headline.Statement`: for every program a target builds, the machine's run from
  the loaded executable never gets stuck, has the source reactor's trace prefixes and keeps the
  stack and step bounds. Blocked by the claim below, from which
  `Millipede.Link.Compose.x64_headline` proves it for x86-64 Linux.
- `Millipede.Link.Pending.ReactorSim.Statement`: for every program a target builds, a simulation
  of the source reactor by the machine matches the reactor's start with the machine's, answers
  each reactor step within the step bound, and keeps the stack pointer within the stack bound at
  every matched state and along every answer. Blocked by three proofs. The first composes
  `Millipede.Link.core_realises` over the program's functions with `Millipede.Link.realise_modules`, which
  needs a call environment whose outcomes are determined by the Core results. The second runs
  the reactor's code `X64.reactorInstrs` on the machine with `Millipede.X64.assembledRuns`. The
  third shows that the machine ends the process at the first event that ends it. `Millipede/Tests/E2EPrograms.lean` checks the
  conclusion on two programs, and `Millipede/Tests/NonVacuous.lean` checks that the premises of
  the composed theorems hold together on one.
