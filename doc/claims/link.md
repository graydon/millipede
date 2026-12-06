# Open claims of the composition

These claims of `Millipede/Link/` are the premises of `Millipede.Link.Compose.x64_headline`,
which proves the headline theorem for x86-64 Linux from them. Each will be proved from the claims
of the passes, the linker and the loader, composed function by function and module by module.

- `Millipede.Link.Headline.Statement`: for every program a target builds, the machine's run from
  the loaded executable never gets stuck, has the source reactor's trace prefixes and keeps the
  stack and step bounds. Blocked by the two claims below, from which
  `Millipede.Link.Compose.x64_headline` proves it for x86-64 Linux.
- `Millipede.Link.Pending.ReactorSim.Statement`: for every program a target builds, a simulation
  of the source reactor by the machine matches the reactor's start with the machine's, and
  answers each reactor step within the step bound. Blocked by the proofs of
  `Millipede.Lower.Statement` and `Millipede.X64.Select.Statement`, which the proof composes with
  `Millipede.Link.flat_realises`. `Millipede/Tests/E2EPrograms.lean` checks its conclusion on two
  programs.
- `Millipede.Link.Pending.Stack.Statement`: for every program a target builds with a stack bound,
  the machine has an invariant from its start that keeps the stack pointer within the bound.
  Blocked by a proof that each function's code keeps the stack pointer within its frame, which
  the library does not yet state. `Millipede/Tests/E2EPrograms.lean` checks the bound on two
  programs.
