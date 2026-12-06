# Open claims of the composition

These claims of `Millipede/Link/` are the premises of `Compose.headline`, which proves the
headline theorem from them. Each will be proved from the claims of the passes, the linker and
the loader, composed function by function and module by module.

- `Millipede.Link.Pending.ReactorSim.Statement`: for every program a target builds, a simulation
  of the source reactor by the machine matches their starts and answers each reactor step within
  the step bound. Blocked by `lower` and register allocation, which `build` needs, and by the
  claims of those passes and of selection, which the proof composes.
- `Millipede.Link.Pending.Stack.Statement`: for every program a target builds with a stack bound,
  the machine has an invariant from its start that keeps the stack pointer within the bound.
  Blocked by the claim of the frame model that each function's code stays within its frame.
