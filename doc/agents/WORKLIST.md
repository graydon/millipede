# Work list

This file is the coordinator's plan and to-do list as of 2026-12-15, about 01:00 in the owner's
time zone, kept so that the work can resume after an interruption. It names the work running, the
work queued in order, and how each piece is merged. The design of the optimiser is in
`OPT_PLAN.md`, the verdicts of finished work are in `EXTENSIONS_PLAN.md` under "Results for the
owner", and the briefs the agents were given are in `briefs/`.

## State of main

Main is at `eb66d6d` plus, uncommitted in the main checkout while its gate ran, the merge of INT2
(branch `worktree-agent-a2866f4c75efa5fac`, last commit `b69860f`). This snapshot branch,
`plan-snapshot`, holds this file, the briefs, and the owner's private-by-default rules in
`DESIGN.md`, `DECISIONS.md` (new item 23, items renumbered so the slice-length rule is 44) and
`STYLE.md` rule 5. Merge it into main once INT2's merge is committed.

The owner's TUN test of `wg` passes every case on main: initiator, responder, and the kernel's
WireGuard, at 56 bytes and at the MTU.

## Running

Each agent works in a worktree under `.claude/worktrees/agent-<id>`, on the branch
`worktree-agent-<id>`, and commits green states as it goes. If an agent is lost, its branch holds
its last green commit, and a new agent can resume from it with the same brief.

| agent | branch id | work | brief |
|---|---|---|---|
| INT2 | a2866f4c75efa5fac | done: `Int32`, signed intervals, all conversions, UdpEcho on `Int64` externs; merging | `briefs/int2-brief.md` |
| OF | a9205308df644825a | the optimiser's framework over Lin, the dead-store pass moved into it, then constant folding and propagation | `OPT_PLAN.md`, `briefs/opt-common.md` |
| BX | a92a587d99c394165 | addressing by base, index and scale: a Lin form fused by a pass, selected on x86-64 and AArch64, expanded on RISC-V | same |
| SL | a9c55699a49653f25 | DECISIONS item 44: a slice's length is public; cutting with a secret bound needs a release; HKDF or BLAKE2s helpers onto slices | `briefs/common-rules.md` |
| PV | af2409dba8d3756c5 | step 1 of private by default: `mp def` honours Lean's visibility, private functions have no visible declaration and no exported symbol, tests that importers cannot see them and are not rebuilt | `briefs/common-rules.md` |

The worktree of `worktree-agent-a874b3e33bba280c5` is not one of these and is to be checked and
removed if its branch is merged.

## Queued, in order

1. Merge INT2, then this snapshot, then OF, BX, SL and PV as each reports, one gate per merge.
2. The optimiser's second wave, once OF's framework is on main, one agent each, with
   `briefs/opt-common.md`:
   - copy propagation and the coalescing of moves, the largest excess in ChaCha20's double round,
     407 instructions against 305 from `gcc -O1`;
   - strength reduction of a loop's index multiply into an add;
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
