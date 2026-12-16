# Work list

This file is the coordinator's plan and to-do list, kept so that the work can resume after an
interruption. The design of the optimiser is in `OPT_PLAN.md`, the verdicts of finished work are
in `EXTENSIONS_PLAN.md` under "Results for the owner", and the briefs the agents were given are in
`briefs/`.

## State of main

Items 1–9 are complete on `main`. Main holds INT2, PV, PM, SL, SL2, OF, CP, BX, BX2, SR, AutoInline,
LICM, Unroll, RV64 C-ABI, Language Gaps Groups A and B, full Gzip encoder and decoder proofs,
`Millipede/Examples/` grouped into 11 project subdirectories, parallelized `gate.sh` at
3.5–4.5m with `Link.linkUnitsFast`, and zero-warning proof and elaboration speedups across all
compiler and library directories, with 91,078 lines in the library.

## Stopped work, by branch

Each branch below is `worktree-agent-<id>`, holds its agent's last commit, and is not merged.
Resume each from its branch with its brief, then gate and merge.

| id | work | state at its last commit |
|---|---|---|
| none | — | — |

## Queued, in order

1. Finish and merge the stopped work above: done.
2. The optimiser's later passes: done, with LICM and constant-bound loop unrolling merged and
   compressed.
3. Private by default, step 2: done, with `PM` merged.
4. Private by default, step 3: done, with automatic inlining of small private functions merged.
5. Moving `Millipede/Examples/` into directories by project with
   `scripts/examples/move-by-project.sh`: done, with 116 modules moved into 11 project
   subdirectories.
6. The rest of gzip's end-to-end proof: done, with encoder specs, `gzip_encodes`, `Huffman`, and
   `InflateProof` full equivalence proved.
7. The language gaps the idiom cleanup found: done, with Groups A and B merged.
8. The RISC-V C convention: done; `Flat` and `Lin` distinguish C calls, 32-bit scalar C arguments
   and returns are sign-extended on RISC-V, and `test-abi.sh` passes.
9. Before the owner returns: done; `doc/REFERENCE.md`, `doc/PROOFS.md`, `doc/status.md`,
   `EXTENSIONS_PLAN.md` verdicts, worktree cleanup, and the final modularity audit are complete.

## How a merge is done

From the main checkout, `git merge --no-ff --no-commit <branch>`, then the gate: `scripts/gate.sh`
and `lake build MillipedeLib MillipedeMulti`, and `scripts/test-generated.sh --update` with nothing
else building, its removals read. Commit with `--no-gpg-sign` only when every step is green. When
several branches merge at once, merge each into a temporary branch by its own command, gate the
result, and fast-forward main.
