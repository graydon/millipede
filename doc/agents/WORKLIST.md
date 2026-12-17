# Work list

This file is the coordinator's plan and to-do list, kept so that the work can resume after an
interruption. The design of the optimiser is in `OPT_PLAN.md` and the verdicts of finished work
are in `EXTENSIONS_PLAN.md` under "Results for the owner".

## State of main

Items 1–9 from the previous worklist are complete on `main`. At `a7b8c809`, Batch 1a of the
comparative 5-target backend parity campaign has also landed (`Linker.linkImports_ok`, `MachO` and
`Pe` loader proofs, `Backend/OsProofs.lean`, multi-format `millipede-link`, `test-a64-exec.sh`,
`test-rv64-exec.sh`, 3-arch `test-select.sh`, 78-case 3-arch `test-abi.sh`, and X64 proof
compression), with `library 91,725 LOC` and `gate: green`.

## Phase 1: Comparative 5-target backend parity (in progress)

- **Ready to merge:** `W1.9` (`310d46d4`, `-1,003` LOC in `LowerSim` and object reader proofs),
  `W2.5a` (`f3f4e377`, A64 zero `bv_decide` axioms), `W2.5b` (`d9ca1746`, RV64 zero `bv_decide`
  axioms).
- **Running:** `W1.3` (`X64.RuntimeCall.Statement` after tightening `RuntimeCall.Entered`), `W2.1`
  (`a64_macos_headline` and `a64_macos_cheadline`), `W2.3` (A64 large-root parity), `W2.4`
  (cross-target E2E and `--seed-bug` parity), `W2.5c`–`W2.5g` (LOC/speed janitors and `gate.sh`
  cycle-time optimizer).
- **Next:** `W2.2` (`x64_windows_headline` immediately after `W1.3` merges), `Tests/Axioms.lean`
  3-axiom parity across all 5 targets, `doc/claims/*` and `doc/status.md` updates, final modularity
  and prose audits, and full `gate.sh` / `audit.sh`.

## Phase 2: Proof-shaped ergonomics & reductive cleanup (queued)

Goal #2 and Goal #1 run in parallel immediately after Phase 1:

### 2A. Frontend-to-headline bridge, proof-shaped types and elaboration speed
- **End-to-end `mp program` bridge:** Emit a kernel-checked `Link.SourceObligations` proof from
  `mp program` instantiating the headline theorem for real binaries (`kv`, `wg`, `gzip`) instead of
  leaving `SourceObligations` as an open hypothesis or proving only normal-form properties.
- **Elaboration speedups:** Profile and drive down the slowest proof modules (`Gzip/Deflate` 174s,
  `Wg/WgConfig` 145s, `Gzip/Inflate` 127s, `Wg/WgHandshake` 97s, `Wg/WgText` 96s, `Kv/KvServer`
  71s -> `< 30s` target).
- **Proof-shaped types & example proof depth:** Close remaining gaps in existing examples
  (`gunzip` full RFC 1952 spec, X25519 ladder, BLAKE2s/HKDF full loops, `kv` EOF coupling, LZ4
  frame spec) and fix ergonomic rough edges (`keeps` loop invariants, `Writer` over struct fields,
  `atomic` + cursors, slicing struct fields, mixed generic+concrete modules, unifying `mp def`
  `cost` with `Core.Decl.sizeCost`).

### 2B. Reductive pruning and consolidation
- **Prune `doc/agents/` (~70% reduction):** Archive or remove finished briefs and completed
  trackers while preserving normative docs (`DESIGN.md`, `DECISIONS.md`, `STYLE.md`,
  `WORKING.md`, `OWNER_NOTES.md`, and live `WORKLIST.md`).
- **Prune overlapping examples and consolidate tests:** Remove redundant toy examples (`Sums/`,
  overlapping `Small/` and `Features/` files) and consolidate the 101 `Millipede/Tests/` files
  into clean domain suites (target ~450–500 total tracked files, library ~80–85 kLOC).
- **Promote reusable primitives to `Millipede/Lib/`:** Move battle-tested crypto (`Crypto/*`),
  buffered I/O, framing, and expanded `Sys` wrappers out of `Examples/` into `Millipede/Lib/`.

## Phase 3: Reusable stdlib, SSH/SFTP and post-quantum crypto (queued)

- **Reusable `Lib/Crypto/`:** Add `SHA-256`/`SHA-512`, `SHA-3`/`SHAKE256`, `Ed25519`,
  `ML-KEM-768` (`mlkem768x25519-sha256` hybrid KEX), and `ML-DSA`, proved in constant-time mode
  against FIPS 203/204 and RFC specs.
- **Reusable `Lib/Io/` & `Lib/Sys/`:** Buffered framing and POSIX surface (`socket`, `poll`,
  PTY/`termios`/`ioctl`, filesystem syscalls for SFTP).
- **Verified `Examples/Ssh/`:** SSH client/server with transport/KEX/userauth/channel state-machine
  conformance, SFTP v3 subsystem, and TTY handling, tested end-to-end against real OpenSSH.

## Phase 4: Targeted toolchain improvements (queued)

- **Scalar codegen:** Close the gap on `aeadSeal` (currently 43 MB/s vs 380 MB/s scalar OpenSSL)
  and `Small/Basic` microbenchmarks (`<= 2x gcc -O1`).
- **Minimal DWARF:** Emit line tables and struct/field/array type entries (`DECISIONS.md` #38).
- **Fixed-size SIMD:** Implement `SIMD_PLAN.md` for ChaCha20/Poly1305/ML-KEM NTT.
- **Deferred:** 32-bit targets (`x86`, `arm32`, `riscv32`) are deferred due to ~15–25 kLOC cost
  against the 100,000-line compiler ceiling (`scripts/loc.sh` tracks `compiler <= 100,000` separately
  from `stdlib` in `Millipede/Lib/`).

## Resource and memory cap

Keep total container RAM strictly below `150 GiB` (leaving headroom for VS Code and the OS):

- Pin every subagent's `lake build` to a disjoint 4–6 core `taskset -c` slice, pass `-M 4096` to
  standalone `lake env lean` calls, and stop `leanq_host.py` / `lean --worker` daemons after checks.
- Cap concurrent Lean-building subagents at 8–10, run merge gates under
  `taskset -c 48-63 env MILLIPEDE_GENERATED_JOBS=8`, and check `free -h` (`< 110 GiB` used) before
  launching another heavy build.

## How a merge is done

From a clean merge worktree, `git merge --no-ff --no-edit --no-gpg-sign <branches>`, verify
`! git grep -nE '^(<<<<<<<|=======|>>>>>>>)' -- . ':!scripts/test-*'`, run `scripts/gate.sh`
and `lake build MillipedeLib MillipedeMulti`, fast-forward `main`, sync warm `.lake`, and refresh
`Millipede/Examples/Small/Basic.setup.json`.
