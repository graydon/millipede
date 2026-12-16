# Work list

This file is the coordinator's plan and to-do list, kept so that the work can resume after an
interruption. The design of the optimiser is in `OPT_PLAN.md`, the verdicts of finished work are
in `EXTENSIONS_PLAN.md` under "Results for the owner", and the briefs the agents were given are in
`briefs/`.

## State of main

Items 1–9 are complete on `main`. Main holds INT2, PV, PM, SL, SL2, OF, CP, BX, BX2, SR, AutoInline,
LICM, Unroll, RV64 C-ABI, Language Gaps (Groups A & B), full Gzip encoder & decoder proofs,
`Millipede/Examples/` grouped into 11 project subdirectories, parallelized gate + `Link.linkUnitsFast`
(`gate.sh` ~3.5–4.5m), and zero-warning proof/elaboration speedups across all compiler and library
directories (library 91,078 lines).

## Stopped work, by branch

Each branch below is `worktree-agent-<id>`, holds its agent's last commit, and is not merged.
Resume each from its branch with its brief, then gate and merge.

| id | work | state at its last commit |
|---|---|---|
| (all stopped work merged) | — | — |

## Queued, in order

1. Finish and merge the stopped work above: done.
2. The optimiser's later passes: done (LICM and constant-bound loop unrolling merged and compressed).
3. Private by default, step 2: done (`PM` merged).
4. Private by default, step 3: done (automatic inlining of small private functions merged).
5. Moving `Millipede/Examples/` into directories by project with
   `scripts/examples/move-by-project.sh`: done (116 modules moved into 11 project subdirectories).
6. The rest of gzip's end-to-end proof: done (encoder specs + `gzip_encodes` and decoder
   `Huffman` + `InflateProof` full equivalence proved).
7. The language gaps the idiom cleanup found: done (Groups A & B merged).
8. The RISC-V C convention: done (Flat/Lin distinguish C calls, 32-bit scalar C args/returns sign-extended on RISC-V, `test-abi.sh` verified).
9. Before the owner returns: done (`doc/REFERENCE.md`, `doc/PROOFS.md`, `doc/status.md`,
   `EXTENSIONS_PLAN.md` verdicts, worktree cleanup, and final modularity audit complete).

## How a merge is done

From the main checkout, `git merge --no-ff --no-commit <branch>`, then the gate: `scripts/gate.sh`
and `lake build MillipedeLib MillipedeMulti`, and `scripts/test-generated.sh --update` with nothing
else building, its removals read. Commit with `--no-gpg-sign` only when every step is green. When
several branches merge at once, merge each into a temporary branch by its own command, gate the
result, and fast-forward main.
