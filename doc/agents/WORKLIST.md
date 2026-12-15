# Work list

This file is the coordinator's plan and to-do list as of 2026-12-15, about 01:00 in the owner's
time zone, kept so that the work can resume after an interruption. It names the work running, the
work queued in order, and how each piece is merged. The design of the optimiser is in
`OPT_PLAN.md`, the verdicts of finished work are in `EXTENSIONS_PLAN.md` under "Results for the
owner", and the briefs the agents were given are in `briefs/`.

## State of main

The quota ran out at about 09:40 UTC on 2026-12-15, and every agent stopped. Main holds INT2,
PV (private and public `mp def`, behind `mp.privateByDefault`, off) and SL (slices cut at public
bounds; slices of parameters and local arrays have public lengths), each merged with a green gate.
The owner's TUN test of `wg` passes every case.

## Stopped work, by branch

Each branch below is `worktree-agent-<id>`, holds its agent's last commit, and is not merged.
Resume each from its branch with its brief, then gate and merge.

| id | work | state at its last commit |
|---|---|---|
| a9205308df644825a | OF: the optimiser framework, the dead-store pass in it, proved constant folding | `2df0fa3` is green: folding only what is equal at every width, `runFn_sound` for every `0 < width`. The last commit `0a861a3` starts making `runFn` take the target's width so folding regains comparisons, shifts and signed ops; ungated |
| a92a587d99c394165 | BX: `loadIdx`/`storeIdx`, a proved fusion pass, x86-64 selection and SIB operands | `5550e0d` green before PV and SL merged; crc32 1.28 to 1.05 times gcc -O1 |
| aa2b1b6375ecf3500 | BX2: AArch64 register-offset addressing, a one-instruction indexed store on x86-64 | started, ungated |
| a5108e0733e4016ae | SR: loop strength reduction, `Pad.lean` proved, checker's soundness unfinished, pass not enabled; needs a per-target switch since it conflicts with BX on x86-64 | ungated after its last merge |
| add534f194bd05681 | CP: copy propagation and move coalescing | was running its gate; result unknown |
| ab8f703a574832486 | SL2: public lengths for every slice through the type check's invariant; Hkdf/Blake2s onto slices; remove `refBound_eq_view`'s heartbeat bump | in progress, ungated |
| aa93c1c729f031a62 | PM: private by default everywhere, the lint, delete `mp.privateByDefault` | in progress, ungated |
| a874b3e33bba280c5 | BX's helper: the x86-64 machine model's indexed operands, contained in BX's branch | remove after BX merges |

Merge OF's `2df0fa3`, not its tip, unless the width change is finished. OF's and SR's and BX's
branches all change `Backend.passes`, so they conflict there.

## Queued, in order

1. Finish and merge the stopped work above, one gate per merge.
2. The optimiser's later passes, one agent each, with `briefs/opt-common.md`, once OF is on main:
   - code motion of loop-invariant computations, if time allows;
   - unrolling of small loops with constant bounds, keeping every tick, if time allows.
3. Private by default, step 2, as a quiet merge with no other agent running: remove the blanket
   `@[expose] public section` from every example, mark each module's real exports `public`, and
   add a lint to the gate that refuses a blanket `public section` in a file that declares
   `mp def`s. PV's report says where the lint lives.
4. Private by default, step 3: automatic inlining of small private functions, which DECISIONS
   item 19 now allows.
5. Moving `Millipede/Examples/` into directories by project with
   `scripts/examples/move-by-project.sh`, as the last merge of a quiet period. The script built in
   a clone, and `generated.txt` and the two guard scripts it prints a patch for need finishing by
   hand.
6. The rest of gzip's end-to-end proof: contracts for `storedBlock`, `fixedBlock`'s hash loop and
   `packBlock` against `Spec.Written`, and a theorem over the reactor's emitted buffers. G1's
   report in `EXTENSIONS_PLAN.md` lists what each needs. Then the decoder side: `Huffman.search`
   against canonical decoding and `inflate` against the specification.
7. The language gaps the idiom cleanup found, each small:
   - an enum field in a record lent onward breaks the generated `safe` proofs, and the callee
     agreement splits it once per callee;
   - `for x in s` over a slice is costed at the largest slice;
   - `atomic` fails when a function lends one field of its parameter to an atomic callee;
   - arithmetic on constants is not folded before Core, and a checked operation on a same-module
     constant is refused;
   - a `Nat` constant cannot be converted with `.toUInt64`, and a character literal outside a body
     is a `Char`;
   - `&⟨…⟩` is not a place, and a slice of a reference's array field is refused.
8. The RISC-V C convention: a 32-bit value passed to or returned from C must be sign-extended in
   its register, which Millipede does not do. It needs Flat to tell a C call from a Millipede call
   and `ArgHolds` to state only the low bytes for such calls. See `doc/decisions/backends.md`.
9. Before the owner returns: update `doc/REFERENCE.md`, `doc/PROOFS.md` and `doc/status.md` for
   what merged, add a verdict per piece to `EXTENSIONS_PLAN.md`, remove merged worktrees, and run
   the six-hourly modularity audit.

## How a merge is done

From the main checkout, `git merge --no-ff --no-commit <branch>`, then the gate: build the targets
Millipede, Millipede.Tests, MillipedeLib, Millipede.Examples, Millipede.Tests.Programs and
MillipedeMulti; then `scripts/audit.sh`, `test-meta-audit.sh`, `test-generated.sh --update` with
nothing else building and its removals read, `test-multimodule.sh`, `test-examples.sh`,
`quick.sh`, `test-elab-lib.sh`, `test-modularity.sh` and `loc.sh`. Commit with `--no-gpg-sign`
only when every step is green. When several branches merge at once, merge each into a temporary
branch by its own command, gate the result, and fast-forward main.
