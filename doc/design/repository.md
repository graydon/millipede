# Repository

Millipede is one Lean 4 package, built with Lake, which uses Lean's core library and Std and no
other dependency. The toolchain is pinned in `lean-toolchain`. This document maps the directories
and says how to build and test the project. The rules for those who change it are in CLAUDE.md.

## Directories

The library is under `Millipede/`, one directory per part:

| directory | contents |
|---|---|
| `Millipede/Core/` | types, layouts, terms, the value and instrumented semantics, the borrow checker, obligations, cost, stack and footprint, quantities |
| `Millipede/Analysis/` | the verified interval analyser and its soundness |
| `Millipede/Meta/` | the elaborators: `mp def`, `deriving Data`, contracts, `mp program`, interfaces, units, the proof tactics, `#audit` and the `#mp_` commands |
| `Millipede/Lib/` | code written in Millipede with its proofs: pool and bump arenas, the allocator interface, byte buffers, bitmaps, slice helpers, UTF-8 validation, decoding and encoding, units |
| `Millipede/Opt/` | the Core optimisation passes |
| `Millipede/Compile/` | the simulation framework, the Flat, Lin and Asm representations, `lower`, `linearize` and `assemble`, and their proofs |
| `Millipede/RegAlloc/` | the register allocator, its checker and the checker's proof, and the arm64 selector |
| `Millipede/Target/` | ISA and ABI models, targets, the selection proof shared by every instruction set, the budget check; `X64/`, `A64/` and `RV64/` for each target's instruction set, and `RV32/`, `Thumb/`, `X86/` and `M68k/` for the models without a selector |
| `Millipede/Object/` | relocatable objects, images, the linker, and the writers and loader models of each format: `Elf/`, `Pe/`, and `MachO/` with SHA-256, and the writer and reader model of ELF relocatable objects in `ElfRel/` |
| `Millipede/Extern/` | extern events and oracles |
| `Millipede/Top/` | the module compiler's driver and front, the soundness of a module build, the registered example programs, the assumption ledger |

Only `Millipede/Meta/` imports Lean's own library, because only the elaborators need it.

The rest of the repository is laid out as follows.

| path | contents |
|---|---|
| `Mpc.lean` | the compiler backend `mpc`, which compiles build units and module units |
| `attic/` | the whole-program compiler, its proofs, tests and scripts, which nothing builds; attic/README.md says why they are kept |
| `Tests/` | test modules, the differential harnesses in `Tests/Differential/`, and the co-simulation generators |
| `Examples/` | programs of several modules; `Examples/Httpd/` is an HTTP server |
| `scripts/` | the gate and its entry points, with `check/` (script-level tests), `targets/` (per-target checks), `measure/` (benchmarks and hashes) and `agent/` (inspection tools) |
| `doc/` | the design, the reference, the guides, status, roadmap and measurements |
| `scratch/` | experiments, ignored by git |

## Building and testing

`lake build` builds the library, and `lake build Millipede.Foo.Bar` builds one module and what it
imports. The gate is `scripts/check.sh`, which builds the library and the tests, runs the
script-level tests, and runs the audit. It must pass before a change is merged. A quicker loop
while working is `scripts/quick.sh`, which builds the library and a cheap subset of the tests and
prints what it skipped. There is no continuous-integration configuration, so the gate is run by
hand.

The script-level tests are listed in `scripts/check/run-tests.sh`, which builds what every stage needs
with one lake process, writes the images of the format servers and the HTTP server once with
`scripts/check/gen-images.sh`, and then runs the stages concurrently. A script that runs Lean code loads
the precompiled library with `--load-dynlib`, so the library's functions run natively rather than
in the interpreter. The stages include the differential suites for each Linux target, the co-simulations of the instruction-set models, the encoder, ELF
and Mach-O cross-checks, the system-linker runs of relocatable objects, and the end-to-end runs of the compiler driver. scripts/check/audit.sh checks that no
proof uses `sorry` or an unexpected axiom, prints the axioms of the headline theorems, and checks
that every unproved claim is listed in [../open-claims.md](../open-claims.md).

`scripts/agent/leanq` queries Lean's language server from the shell. It shows the goal before and after
a tactic, tries alternative tactics at a line without editing the file, and prints a file's
messages without a full build.

## Compiling a program

`#mp_emit_unit p "dir"` writes the build unit of a program `p` to the directory `dir`, and
`mpc --build` compiles the units of a directory in order and links them into an executable file
with the assumption ledger next to it. The command requires a proof of the program's safety.

```
lake exe mpc --build .lake/test-modbuild -o prog
```

The target is x64 Linux unless `--target` or the environment variable `MP_TARGET` names
`arm64-linux`. `scripts/check/units.sh` builds each registered program as one module and writes
its executable file to `.lake/images`.
