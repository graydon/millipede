# Design

This directory holds the agreed design of Millipede, its goals, architecture and the owner's
decisions, one file per topic. Where the code differs from the design in substance, the design
file keeps the signed-off text and says so, and [deviations.md](deviations.md) lists it.

| file | topic |
|---|---|
| [goals.md](goals.md) | what the project is: an experiment, its three hypotheses and how far each got, what it does not claim, non-goals |
| [embedding.md](embedding.md) | deep embedding, terms, `mp def`'s normal form, proofs |
| [language.md](language.md) | types, expressions, statements, loops, functions, errors, programs |
| [memory.md](memory.md) | places, linear values, references, borrowing, slices |
| [arenas.md](arenas.md) | `Slots`, pool and bump arenas, keys, byte buffers |
| [obligations.md](obligations.md) | obligations, overflow, contracts, automation, analyser, loop and root invariants |
| [modules.md](modules.md) | generic definitions, instances, interfaces, implementations, clients |
| [units.md](units.md) | dimensions, units, quantities, conversions |
| [resources.md](resources.md) | cost, stack, footprint, reports |
| [compiler.md](compiler.md) | architecture, IRs, passes, proof method, optimisation |
| [targets.md](targets.md) | ISA, ABI, object-format and loader models |
| [trust.md](trust.md) | the top-level theorem, trusted base, evidence |
| [limits.md](limits.md) | the edges of the theorem: the programs it covers, the slack of its bounds, the reach of the tests |
| [world.md](world.md) | externs, oracle, world model |
| [protocols.md](protocols.md) | typestate, reactor refinement, global types |
| [security.md](security.md) | information flow, format descriptions |
| [repository.md](repository.md) | repository layout and workflow |
| [decisions.md](decisions.md) | the decision log |
| [deviations.md](deviations.md) | where the code differs from the signed-off design (for the owner) |
| [prior-art.md](prior-art.md) | prior art |

Elsewhere: what is next in [../roadmap.md](../roadmap.md); what is built in
[../status.md](../status.md); the surface syntax in [../reference/surface.md](../reference/surface.md).
