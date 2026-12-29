# Proof Readability, Gates, Rewrite Plan, and Document Hygiene

This document hands the supervisory agent four linked items: what legible, high-abstraction Lean
proofs look like in Millipede, how to enforce that standard on incoming work, a bottom-up plan
for rewriting existing compiler proofs, and an audit of overgrown or stale files in `doc/` that
add noise to agent context.

## 1. What good proof style looks like

`Millipede/Target/X64/SelOkDiv.lean`'s `div_runs` illustrates why many current proofs remain hard
to read even when they compile cleanly. Two distinct problems compound each other in that proof:

1. **Missing domain abstractions.** The division sequence is a straight-line prefix, a zero test,
   a forward conditional skip over `[divI, mov]`, and a straight-line restore-and-finish tail.
   Because `Backend/SelRuns.lean` provides only straight-line `Straight` runs and raw
   index-to-index `CodeStepsIn`, `div_runs` slices the list four times with `PieceAt.append`,
   computes `pre.length + 1 + 1 + 2` by hand, walks `List.findIdx?_append` to find the label, and
   re-proves `Writes`, `rsp`, and save-slot preservation at each step.
2. **Local presentation faults.** `div_runs` takes 18 binders, leaks an orphaned local name `m3`
   from `wide_start`, passes an unnamed conjunction `kept`, constructs and destructures `BinDone`'s
   7-element existential tuple with `_` wildcards, calls `.step _ _ _ _ _ _`, embeds a 33-line
   universally quantified `have rest` continuation inside the proof body, stuffs multi-line
   `(by ...)` blocks into nested arguments, chains tactics with `;`, and omits branch comments.

The target style addresses both layers together:

- **Named bundles as specification boundaries.** A theorem's premises and conclusions each become
  a named `structure` (data records for inputs, `Prop` structures for preconditions and outcomes),
  with every field on its own line and documented. A reader should be able to tell why a theorem
  ought to hold by reading its input bundle and output bundle before looking at the proof.
- **Short theorem signatures and single-predicate conclusions.** Every theorem takes 2 to 4
  explicit arguments (with minimal implicits) and concludes one named predicate or
  `∃ final, NamedOutcome ...`. Callers unpack only `(state, out)` and read fields by name
  (`out.ran`, `out.bracket`, `out.r11`).
- **Structured combinators over raw index arithmetic.** Control-flow and state-update patterns
  move into reusable target-generic or layer-level abstractions. In `SelRuns.lean`, a
  `BlockRuns` predicate with `ofStraight`, `prependStraight`, `appendStraight`, and a bundled
  `SkipIf` record (`SkipIf.WellFormed`, `run_taken`, `run_fallthrough`) removes all `PieceAt`,
  `labelIndex`, `▸` casts, and PC arithmetic from selection proofs.
- **Invariant methods on bundles.** Because `omega` and `decide` do not always unfold `let`-bound
  record projections, attaching small preservation lemmas as methods on the bundle (such as
  `WideBracket.rsp_eq` and `WideBracket.advance`) absorbs the frame boilerplate once rather than
  repeating it in every proof.
- **Join branches before shared tails.** When two branches share a post-branch tail, merge them
  into a single post-branch outcome (`∃ afterBranch, WideBlockOut ...`) and run the tail once
  linearly afterward instead of defining a CPS-style inline `have rest : ∀ ...`.
- **Stage-named locals and linear narration.** Name intermediate states by stage (`afterPre`,
  `afterTest`, `afterDiv`, `afterBranch`, `final`), lift multi-line proof obligations to flat
  `have` bindings, keep one tactic per line, and open each stage or branch with a one-line comment.

Applied to `div_runs`, introducing `BlockRuns` and `SkipIf` in `Backend/SelRuns.lean`, `PatSite`
and `WideBracket` in `Target/X64/SelOkDiv.lean`, a `DivTask` data record, a `DivSetup`
precondition bundle, and named stage outcomes (`TestZeroOut`, `WideResultOut`, `WideBlockOut`,
`WideFinishOut`) reduces the signature from 18 binders to 4 explicit arguments with zero implicits:

```lean
private theorem div_runs (site : PatSite) (task : DivTask)
    (ready : WideReady site) (setup : DivSetup site task) :
    BinDoneSite site (task.code site) task.value
```

The proof body shrinks from 138 lines of index manipulation to about 35 linear lines covering the
four stages (prefix plus zero test, conditional skip joining both branches, restore plus finish,
and block composition).

## 2. Enforcing the standard on incoming proofs

`doc/agents/STYLE.md` and `doc/agents/style/readable-lean-example.md` already ask for bundles
above 3 to 4 parameters or conjuncts, yet agents routinely ignore that guidance. Four concrete
causes explain the gap: prose has a cold-reader gate while Lean readability has none; tight
per-brief line budgets reward dense `;`-packed proofs over documented records; agents commit as
soon as `lake build` goes green without a presentation pass; and leaf briefs inherit loose-binder
upstream types that agents cannot reshape within their file scope.

Four mechanisms close this gap:

### Mechanical readability lints in the pre-commit hook and audit

Add a lightweight script (`scripts/lib/lean-readability.py`, wired into
`scripts/precommit-modularity.sh` or a sibling pre-commit check and `scripts/audit.sh`) that checks
objective readability symptoms on newly added or modified declarations first, and later per
migrated directory:

| Check | Suggested threshold | Escape hatch |
|---|---|---|
| Binder groups on a `theorem` or `lemma` | `≤ 6` total (`≤ 4` explicit hypotheses) | explicit justification comment on the declaration |
| Proof body length | `≤ 60` lines | explicit justification comment |
| Semicolon-packed tactic lines | `0` lines with `; ` outside comments and strings | none |
| Anonymous multi-conjunct existentials | no `∃ ..., _ ∧ _ ∧ _` (3 or more conjuncts) in theorem statements | named outcome `structure` |
| Positional destructuring and wildcard runs | no `obtain ⟨...⟩` with 4 or more fields; no runs of 4 or more `_` arguments (`.step _ _ _ _ _ _`) | read fields by name; make index args implicit |
| Raw transport casts | flag `▸` in proof bodies | explicit `rw` or typed helper lemma |
| Undocumented structures | every `structure` and field carries a `/-- ... -/` doc comment | none |

### Two-pass proof workflow and cold-reader review

Separate proof discovery from proof presentation in every non-trivial proof brief:

1. **Pass 1 (Prove green).** Focus on closing the mathematical goals and verifying elaboration
   time with `leanq profile`.
2. **Pass 2 (Refactor for a cold reader).** Once the file builds, apply the bundle and abstraction
   checklist: replace wide signatures with input bundles, replace multi-conjunct existentials with
   named outcome records, replace repeated low-level plumbing with algebraic or control-flow
   combinators, and strip `;`-chained tactics and orphaned local names.
3. **Cold-reader check.** Mirror the prose rule for substantive proof merges: a read-only second
   agent reads the diff and checks whether each theorem's purpose and soundness argument are
   legible from its doc comment and input/output bundles alone.

### Staged landings for upstream abstractions

Whenever a cleanup or new feature needs a shared bundle or combinator (such as `BlockRuns`,
`SkipIf`, or `PatSite`), land that upstream interface in its own small prerequisite track before
launching leaf-file tracks. Leaf agents imitate the style of the types they call; once upstream
APIs take and return bundles, downstream proofs adopt the same style with far less friction.

### Line-budget accounting

Exclude documented `structure` declarations and `/-- ... -/` doc comments from negative line-budget
penalties in readability briefs, or track proof tactic lines separately from interface/structure
lines in `scripts/loc.sh`. Well-factored shared abstractions usually reduce total LOC across a
subsystem even when an isolated file temporarily gains structure definitions.

## 3. Bottom-up plan for rewriting existing compiler proofs

A scan of the compiler proof tree (`Millipede/{Core,Translate,Compile,Backend,Object,Link,Target,Meta}`)
shows where the readability debt is concentrated today:

| Directory | Files | Lines | Theorems | `> 60` lines | `7+` binder groups | `4+` consecutive `_` | `; `-chained lines |
|---|---:|---:|---:|---:|---:|---:|---:|
| `Compile` | 87 | 55,268 | 1,853 | 131 | 596 | 159 | 3,975 |
| `Backend` | 56 | 23,516 | 761 | 39 | 256 | 44 | 1,151 |
| `Target` | 126 | 32,051 | 1,087 | 70 | 250 | 79 | 1,586 |
| `Link` | 28 | 11,263 | 365 | 14 | 117 | 19 | 278 |
| `Translate` | 3 | 5,564 | 216 | 8 | 89 | 23 | 240 |
| `Core` | 23 | 9,604 | 277 | 17 | 78 | 16 | 510 |
| `Meta` | 56 | 23,589 | 289 | 0 | 54 | 1 | 232 |
| `Object` | 28 | 12,764 | 382 | 3 | 17 | 4 | 427 |
| **Total** | **407** | **173,599** | **4,930** | **282** | **1,457** | **345** | **9,399** |

Rewrites should proceed bottom-up by abstraction layer so shared bundles land once and downstream
files are never rewritten twice:

1. **Wave 0 — Linter and vertical-slice pilot (`SelRuns` -> `X64/SelOkDiv`).**
   Land `scripts/lib/lean-readability.py` in diff-only mode on changed declarations. In the same
   wave, land `BlockRuns`, `SkipIf`, and implicit index parameters on `CodeStepsIn.step` in
   `Millipede/Backend/SelRuns.lean`, then migrate `Millipede/Target/X64/SelOkBin.lean` (`PatSite`,
   structured `BinDone`) and `Millipede/Target/X64/SelOkDiv.lean` (`DivTask`, `WideBracket`,
   `div_runs`, `bin_div`, `bin_mulhu`). Verify build time, LOC impact, and cold-reader clarity on
   this slice before scaling out.
2. **Wave 1 — Backend and target selection (`Backend/` then `Target/{X64,A64,RV,RV32,RV64}/`).**
   First land shared bundles in `Backend/` (`SelTarget`, `SelStep`, `SelCall`, `SelMoves`,
   `Pipeline/*`), then port all target selection proofs (`X64`, `A64`, `RV`, `RV32`, `RV64`) onto
   `BlockRuns`, `SkipIf`, and `PatSite`. This clears the bulk of the 506 wide-signature theorems
   and 109 long proofs across `Backend/` and `Target/`.
3. **Wave 2 — Core and Translate (`Core/` then `Translate/`).**
   Bundle ambient evaluation contexts and soundness outcomes in `Core/` (78 wide signatures) and
   `Translate/{Sound,SoundScalar,Term}.lean` (89 wide signatures, 23 heavy-underscore proofs).
   Coordinate with `Track 1.0-TranslateSoundAbstractions` if still active so both tracks do not
   reshape `Translate/Sound.lean` in parallel.
4. **Wave 3 — Compile (`Compile/` — largest surface).**
   Work by sub-pipeline, introducing shared state/step input and outcome bundles at the top of each
   cluster before refactoring per-expression cases:
   - `LowerSim*` (store, frame, and step simulation bundles);
   - `BorrowSound*` and `TypeSound*` (environment and preservation bundles);
   - `LabelSound*` and `CtSound*` (relational pair-state and leakage-outcome bundles);
   - `Inline*` and `CCallProof` (call-frame setup and outcome bundles).
5. **Wave 4 — Link, Object, and Meta signatures.**
   Bundle linking and placement premises in `Link/` (117 wide signatures) and clean up remaining
   wide signatures in `Meta/` (54) and `Object/` (17).
6. **Wave 5 — Ratchet directory-wide enforcement.**
   As each directory completes its wave, add it to an enforced list in
   `scripts/lib/lean-readability.py` so the pre-commit hook checks the entire directory rather than
   only changed lines, preventing regressions.

## 4. Audit of `doc/` — overgrown, stale, and conflicting files

`doc/` currently contains 47 files totaling 10,446 lines. Many of these files are completed plans,
pre-rewrite artifacts, or duplicated rule lists that contradict the current repository and pollute
agent context.

### Retire outright

| File | Lines | Reason to retire |
|---|---:|---|
| `doc/plans/abstraction_boundaries.md` | 241 | Marked "pre-implementation", yet nearly all listed gaps (`WireCodec`, `StdioEvent`, `Reactor.prefixInvariant`, `WgModel`/`WgEvent`, `SshServerModel`/`SshEvent`, `Lz4`/`Gzip` models) have already landed on `main`. Tells agents existing abstractions are missing. |
| `doc/plans/theorem_shopping_list.md` | 489 | Surveyed against a pre-pruning tree containing deleted `Examples/Crypto/`, `Examples/{Lru,Kv,Net}/`, and `doc/plans/ssh.md`. Nearly all listed items (`A1`–`A5`, `B1`–`B3`, `C1`–`C5`, `D1`–`D3`, `E5.1`, `F1`, `F4.1`/`F4.2`, `F5`, Section 4 #1–#9) have landed, yet `WORKLIST.md` still instructs subagents to consult it. Extract the handful of still-deferred Theme E algebraic crypto items into a 10-line note in `NEXT.md` if wanted, then delete. |
| `doc/plans/path_to_1_0.md` | 128 | Frozen at commit `8769a73b` (`141,666` LOC). All 6 tracks listed as "running" or "queued" (`1.0-Tactics`, `1.0-Boundaries`, `1.0-MetaProgram`, `1.0-FrameRule`, `1.0-MetaUnify`, `1.0-MetaCheckDedup`) and several "missing" items (`Exp.borrow2`, `Lib/Utf8`, `Lib/Path`, `Windows CHeadline`) have already landed. |
| `doc/agents/README.md` | 19 | Pre-rewrite `# Lifeboat` note framing `doc/agents/` as starting a rewrite in an empty repository. |
| `doc/agents/style/sample-language.md`, `sample-memory.md`, `sample-arenas.md` | 569 | Pre-rewrite prose-cadence samples that contradict current Millipede (for example, `sample-language.md` states there are only three scalar types `UInt64`, `UInt8`, `Bool` and links to nonexistent `memory.md` and `../reference/surface.md`). Agents searching `doc/` pick up stale language rules from them. `STYLE.md` and `doc/REFERENCE.md` already exemplify the prose cadence. |

### Trim or refresh in place

| File | Lines | Concrete defects found |
|---|---:|---|
| `doc/agents/WORKLIST.md` | 379 | Violates `STYLE.md`'s no-history rule: ~150 lines list ~45 already-landed tracks, followed by ~100 lines of a "Queued consolidated roadmap" (Tracks 1D-Followup, 1B, 1C, 2W, 2S) whose items are already listed as landed earlier in the same file. Also cites `theorem_shopping_list.md` and deleted `Millipede/Examples/Small/Basic.setup.json`. Trim to ~80 lines holding only current `main` state, active running tracks, standing crons, cgroup rules, and live queue items. |
| `doc/status.md` | 180 | Reports "five targets" (omitting `riscv32-linux`), omits `x86-64 Windows` `CHeadline`, claims AArch64 and RISC-V 64 rely on `bv_decide` axioms (contradicting `WORKLIST.md`'s 3-axiom headlines across all 6 targets), and lists deleted examples (`kv`, `lruDemo`, `lruServer`, `upper`, `http`, `capUpper`, `lineServer`, `crcRecords`, `Examples/Crypto/Aead.lean`). Refresh to match `main` or shrink to a short status summary. |
| `doc/agents/NEXT.md` | 83 | Retains items that have already landed (`Exp.sound` value-fits invariant, secret local array slice lengths in `LabelCheck`, Core constant-time theorem, cross-module extern event-class check) and references deleted `Examples/Net/Udp.lean`. Prune landed bullets. |
| `doc/plans/nebula_evaluation.md` | 151 | Deferred evaluation referencing deleted `Examples/Crypto/{Aead,X25519,Field25519}.lean` and `theorem_shopping_list.md`. Retire if Nebula is not planned soon; otherwise move to an explicit archive or fix the dead paths. |
| `doc/decisions/examples.md` | 344 | Contains stale claims (such as LZ4 frame format and reactors being "tested rather than proved") and notes on deleted examples. Prune deleted examples and update current ones. |

### Consolidate overlapping agent rules

Operational rules are currently duplicated across `AGENTS.md`, `doc/agents/WORKING.md` (124 lines),
`doc/agents/OWNER_NOTES.md` (91 lines), `doc/agents/STYLE.md` (200 lines), and `doc/decisions.md`
(337 lines) — nearly 800 lines of overlapping instructions with internal drift:

- `WORKING.md` allows `bv_decide` for target encoding lemmas, whereas `OWNER_NOTES.md` forbids
  `bv_decide` outright (and `main` now has 3-axiom headlines across all 6 targets).
- `STYLE.md`'s numbered Lean rules jump `10 -> 12 -> 11 -> 13 -> 14`, and several performance
  anecdotes duplicate `doc/decisions/`.
- `doc/agents/DESIGN.md` (501 lines) is written as a pre-rewrite spec ("as it is to be built",
  describing a compiler to x64 Linux only) that overlaps `doc/agents/DECISIONS.md` and
  `doc/REFERENCE.md`.

Consolidating `doc/agents/` to **four crisp, non-overlapping files** cuts agent startup noise
dramatically:

1. `doc/agents/WORKING.md` — hard rules, gates, agent workflow, and standing owner priorities
   (absorbing `OWNER_NOTES.md`, resolving the `bv_decide` rule cleanly).
2. `doc/agents/STYLE.md` — concise prose and Lean readability rules (plus the checklist from
   `readable-lean-example.md`, keeping `readable-lean-example.md` as a single worked reference).
3. `doc/agents/DECISIONS.md` — owner design decisions (retiring `DESIGN.md` once any unique
   normative sentences are folded into `DECISIONS.md`).
4. `doc/agents/WORKLIST.md` + `doc/agents/NEXT.md` — live runbook (~80 lines) and genuinely open
   backlog (~40 lines).

### Separate human manuals from agent context

`doc/REFERENCE.md` (1,832 lines), `doc/PROOFS.md` (1,457 lines), and `doc/PHASES.md` (750 lines)
account for 4,039 lines of valuable human documentation. Keep them, mark them explicitly in
`doc/README.md` as human-facing manuals that agents need not load unless editing them, and schedule
a single pass to remove references to deleted examples and update them to the current 6-target,
3-axiom state.
