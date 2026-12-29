# Work list

This file is the coordinator's live runbook and execution queue. Open compiler, cost,
proof-automation, language, and deferred algebraic crypto items live in `doc/agents/NEXT.md`;
the proof-readability rewrite plan lives in `doc/plans/proof_readability_and_doc_hygiene.md`;
deferred designs live in `doc/plans/simd.md` and `doc/plans/nebula_evaluation.md`; standing
operational rules and feature notes live in `doc/decisions.md` and `doc/decisions/`.

## State of main

At `bb7d2dd5` (`main`, `gate: green` 29/29, `test-rv32` and `test-rv32-exec` green), `scripts/loc.sh`
reports `compiler` at `136,476` LOC (`<= 150,000`, `lean-fmt` formatted), `stdlib` at `40,834` LOC,
`examples` at `60,838` LOC, and `tests` at `17,852` LOC. All six verified targets (`x86_64-linux`,
`aarch64-linux`, `riscv64-linux`, `riscv32-linux`, `arm64-macos`, `x86_64-windows`) have
three-axiom headline and `CHeadline` theorems (`propext`, `Classical.choice`, `Quot.sound`) with
zero open claims.

## Active tracks

- **Track 1.0-TranslateSoundAbstractions (merge gate):** `Translate/Sound.lean` and
  `SoundScalar.lean` proof abstraction and compaction (`<= -500` compiler LOC).
- **Track NEXT-CT-Lower-V2 (`--mem 32G --cpus 48-59`):** Core-to-Flat leakage-trace
  noninterference (`Backend/FlatLeakage.lean`, `Compile/LowerCt*.lean`, `Tests/LowerCt.lean`),
  compacting checkpoint `717599fb` to `<= 3,000` LOC using `LabelTree` and `LowerSim*`
  abstractions.
- **Track Hygiene-Iter13 (`--mem 32G --cpus 24-35`):** Iter 13 cleanups in
  `Lib/Crypto/MlKem{,Spec}.lean`, `MlDsa.decompose_u64`, `scripts/{a64,rv64,x64}` fuzz
  generators, and removal of three dead private theorems.
- **Track 1.0-CodegenAllocAndLoopOpt (`--mem 32G --cpus 12-23`):** Diagnose and close the `~7x`
  `sha256`/`blake2s` runtime gap vs `gcc -O1` in `Backend/Alloc.lean` and `Backend/Pipeline/`.
- **Track 1.0-SshMlKemRefinement (`--mem 32G --cpus 36-47`):** Lift FIPS 203 `MlKemSpec` into SSH
  hybrid KEX (`Examples/Ssh/Crypto.lean` and `Theorems.lean`).
- **Track Readability-W0-Linter:** Land `scripts/lib/lean-readability.py` in diff-only pre-commit
  and audit mode (`doc/plans/proof_readability_and_doc_hygiene.md` §2).
- **Track Readability-W0-Pilot:** Land `BlockRuns` and `SkipIf` in `Backend/SelRuns.lean` and
  migrate `Target/X64/SelOk{Bin,Div}.lean` (`doc/plans/proof_readability_and_doc_hygiene.md` §3).
- **Track Readability-DocHygiene:** Consolidate `doc/agents/` and retire stale plans
  (`doc/plans/proof_readability_and_doc_hygiene.md` §4).

## Live queue

1. **Proof readability Wave 1 (`Backend/` then `Target/{X64,A64,RV,RV32,RV64}/`):** Land shared
   selection bundles in `Backend/` (`SelTarget`, `SelStep`, `SelCall`, `SelMoves`, `Pipeline/*`),
   then port target selection proofs onto `BlockRuns`, `SkipIf`, and `PatSite`.
2. **Proof readability Wave 2 (`Core/` then `Translate/`):** Bundle ambient evaluation contexts
   and soundness outcomes in `Core/` and `Translate/`.
3. **Proof readability Wave 3 (`Compile/`):** Introduce shared state, environment, relational,
   and call-frame bundles across `LowerSim*`, `BorrowSound*`, `TypeSound*`, `LabelSound*`,
   `CtSound*`, `Inline*`, and `CCallProof`.
4. **Proof readability Wave 4 (`Link/`, `Object/`, `Meta/`):** Bundle linking and placement
   premises in `Link/` and clean up wide signatures in `Meta/` and `Object/`.
5. **Proof readability Wave 5 (linter ratchet):** Add each completed directory to the enforced
   directory list in `scripts/lib/lean-readability.py`.
6. **Human-manual refresh pass:** Update `doc/REFERENCE.md`, `doc/PROOFS.md`, and `doc/PHASES.md`
   to the six-target, three-axiom baseline and remove references to deleted examples.
7. **Remaining `Examples/Ssh/` iter 13 hygiene (after `SshMlKemRefinement` lands):** Name
   remaining protocol constants (`0x0D`, `0x1A`, `0x5a`, ASCII) and split long `mp prove` blocks
   in `Examples/Ssh/Transport.lean`.
8. **Deferred:** Nebula (`doc/plans/nebula_evaluation.md`), SIMD (`doc/plans/simd.md`), and
   Theme E algebraic crypto proofs (`doc/agents/NEXT.md`).

## Standing crons

- **Hourly watchdog (`0 * * * *`):** Checks for spinning `lean` processes (`> 45m`), duplicate
  `lake` trees, and RAM headroom (`< 110 GiB`), keeping 3–4 disjoint tracks active below `90 GiB`.
- **6-hour code-hygiene audit (`0 */6 * * *`):** Last run at `a6d1c013` (iter 13, `lean-code.pl`
  0 findings); actionable items live in `Track Hygiene-Iter13` and queue item 7.
- **12-hour modularity audit (`0 */12 * * *`):** Last run at `f68ec89e` (clean across
  `test-modularity.sh`, `test-ref-guard.sh`, `test-scan-seeds.sh`, `test-meta-audit.sh`,
  `precommit-modularity.sh`, and independent diff review).

## Resource cap and merges

The devcontainer runs inside `agents.slice` (`120 GiB` hard cap, `0` swap) on a 72-core / `188 GiB`
host. Heavy builds, tests, and language servers run under `/run/agent-cgroup/agents` (`108 GiB`
pool, `memory.swap.max = 0`, `pids.max = 4096`) via `scripts/agent/cg-run`. Run worker tracks with
`scripts/agent/cg-run --name <track> --mem 32G --cpus <slice> -- ...` on disjoint 10–12 core
slices; `scripts/gate.sh` (`72G`), `scripts/quick.sh` (`32G`), and `scripts/agent/leanq` (`12G`)
wrap themselves automatically. Inspect usage with `scripts/agent/cg-run --status`.

To merge: from a clean merge worktree, run `git merge --no-ff --no-edit --no-gpg-sign <branches>`,
verify `! git grep -nE '^(<<<<<<<|=======|>>>>>>>)' -- . ':!scripts/test-*'`, run
`scripts/gate.sh` and `lake build MillipedeLib MillipedeMulti`, fast-forward `main`, and sync
warm `.lake`.
