# Proof readability, gates, rewrite plan, and document hygiene

This plan defines four linked workstreams: the target style for legible Lean proofs in Millipede,
the enforcement mechanisms for incoming work, a bottom-up rewrite schedule for existing compiler
proofs, and the remaining human-manual refresh work in `doc/`.

## 1. Target proof style

`Millipede/Target/X64/SelOkDiv.lean`'s `div_runs` illustrates why existing proofs can be hard to
read even when they compile cleanly. Two problems compound each other in that proof.

1. Missing domain abstractions force manual index plumbing. The division sequence is a
   straight-line prefix, a zero test, a forward conditional skip over `[divI, mov]`, and a
   straight-line restore-and-finish tail. Because `Backend/SelRuns.lean` provides only
   straight-line `Straight` runs and raw index-to-index `CodeStepsIn`, `div_runs` slices the list
   four times with `PieceAt.append`, computes `pre.length + 1 + 1 + 2` by hand, walks
   `List.findIdx?_append` to find the label, and re-proves `Writes`, `rsp`, and save-slot
   preservation at each step.
2. Local presentation faults obscure the mathematical structure. `div_runs` takes 18 binders,
   leaks an orphaned local name `m3` from `wide_start`, passes an unnamed conjunction `kept`,
   destructures `BinDone`'s 7-element existential tuple with `_` wildcards, calls
   `.step _ _ _ _ _ _`, embeds a 33-line universally quantified `have rest` continuation inside
   the proof body, packs multi-line `(by ...)` blocks into nested arguments, chains tactics with
   `;`, and omits branch comments.

The target style fixes both layers together through six conventions.

- Named bundles form specification boundaries. Each theorem's premises and conclusions become
  named `structure` types, using data records for inputs and `Prop` structures for preconditions
  and outcomes, with every field on its own line and documented. A reader should see why a
  theorem ought to hold from its input and output bundles before reading the proof.
- Theorem signatures stay short and conclude a single named predicate. Every theorem takes two to
  four explicit arguments with minimal implicits and concludes one named predicate or
  `∃ final, NamedOutcome ...`. Callers unpack only `(state, out)` and read fields by name, such
  as `out.ran`, `out.bracket`, and `out.r11`.
- Structured combinators replace raw index arithmetic. Control-flow and state-update patterns
  move into reusable target-generic or layer-level abstractions. In `SelRuns.lean`, a `BlockRuns`
  predicate with `ofStraight`, `prependStraight`, and `appendStraight`, together with a bundled
  `SkipIf` record providing `WellFormed`, `run_taken`, and `run_fallthrough`, removes `PieceAt`,
  `labelIndex`, `▸` casts, and PC arithmetic from selection proofs.
- Bundle methods carry small frame invariants. Because `omega` and `decide` do not always unfold
  `let`-bound record projections, attaching preservation lemmas as methods on the bundle, such as
  `WideBracket.rsp_eq` and `WideBracket.advance`, absorbs frame boilerplate once instead of
  repeating it in every proof.
- Branches join before shared tails. When two branches share a post-branch tail, merge them into
  one post-branch outcome `∃ afterBranch, WideBlockOut ...` and run the tail once linearly
  afterward instead of defining an inline continuation `have rest : ∀ ...`.
- Stage-named locals and linear narration keep proofs scannable. Name intermediate states by
  stage, such as `afterPre`, `afterTest`, `afterDiv`, `afterBranch`, and `final`. Lift
  multi-line proof obligations to flat `have` bindings, keep one tactic per line, and open each
  stage or branch with a one-line comment.

Applied to `div_runs`, adding `BlockRuns` and `SkipIf` in `Backend/SelRuns.lean`, `PatSite` and
`WideBracket` in `Target/X64/SelOkDiv.lean`, a `DivTask` data record, a `DivSetup` precondition
bundle, and named stage outcomes reduces the signature from 18 binders to 4 explicit arguments
with zero implicits:

```lean
private theorem div_runs (site : PatSite) (task : DivTask)
    (ready : WideReady site) (setup : DivSetup site task) :
    BinDoneSite site (task.code site) task.value
```

The proof body shrinks from 138 lines of index manipulation to about 35 linear lines covering the
four stages: prefix plus zero test, conditional skip joining both branches, restore plus finish,
and block composition.

## 2. Enforcement on incoming proofs

`doc/agents/STYLE.md` and `doc/agents/style/readable-lean-example.md` already ask for bundles
above three or four parameters or conjuncts, yet proofs still drift without mechanical checks.
Four causes drive that drift: prose has a cold-reader gate while Lean readability has none, tight
per-brief line budgets reward dense semicolon-packed proofs over documented records, commits land
as soon as `lake build` turns green without a presentation pass, and leaf briefs inherit
wide-binder upstream types they cannot reshape in scope.

Four mechanisms close this gap.

### Mechanical readability lints

Add `scripts/lib/lean-readability.py`, wired into `scripts/precommit-modularity.sh` or a sibling
pre-commit check and `scripts/audit.sh`, to check objective readability symptoms on added or
modified declarations first and later per migrated directory.

| Check | Suggested threshold | Escape hatch |
|---|---|---|
| Binder groups on a `theorem` or `lemma` | `≤ 6` total, `≤ 4` explicit hypotheses | explicit justification comment on the declaration |
| Proof body length | `≤ 60` lines | explicit justification comment |
| Semicolon-packed tactic lines | `0` lines with `; ` outside comments and strings | none |
| Anonymous multi-conjunct existentials | no `∃ ..., _ ∧ _ ∧ _` with 3 or more conjuncts in theorem statements | named outcome `structure` |
| Positional destructuring and wildcard runs | no `obtain ⟨...⟩` with 4 or more fields; no runs of 4 or more `_` arguments | read fields by name; make index args implicit |
| Raw transport casts | flag `▸` in proof bodies | explicit `rw` or typed helper lemma |
| Undocumented structures | every `structure` and field carries a `/-- ... -/` doc comment | none |

### Two-pass proof workflow and cold-reader review

Every non-trivial proof brief separates proof discovery from proof presentation in three steps.

1. Prove green in pass 1, closing the mathematical goals and checking elaboration time with
   `leanq profile`.
2. Refactor for a cold reader in pass 2, replacing wide signatures with input bundles, replacing
   multi-conjunct existentials with named outcome records, replacing repeated low-level plumbing
   with algebraic or control-flow combinators, and removing semicolon-chained tactics and
   orphaned local names.
3. Run a cold-reader check on substantive proof merges, where a read-only second agent reads the
   diff and checks whether each theorem's purpose and soundness argument are legible from its doc
   comment and input and output bundles alone.

### Staged upstream-first landings

Whenever a cleanup or new feature needs a shared bundle or combinator such as `BlockRuns`,
`SkipIf`, or `PatSite`, land that upstream interface in its own small prerequisite track before
launching leaf-file tracks. Leaf agents imitate the types they call, so downstream proofs adopt
bundles with far less friction once upstream APIs use them.

### Line-budget accounting

Exclude documented `structure` declarations and `/-- ... -/` doc comments from negative
line-budget penalties in readability briefs, or track proof tactic lines separately from
interface and structure lines in `scripts/loc.sh`. Well-factored shared abstractions usually
reduce total LOC across a subsystem even when an isolated file temporarily gains structure
definitions.

## 3. Bottom-up compiler proof rewrite plan

A scan of the compiler proof tree shows where readability debt is concentrated across
`Millipede/{Core,Translate,Compile,Backend,Object,Link,Target,Meta}`.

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

Rewrites proceed bottom-up by abstraction layer so shared bundles land once and downstream files
are never rewritten twice.

1. Wave 0 lands the linter and vertical-slice pilot. Add `scripts/lib/lean-readability.py` in
   diff-only mode on changed declarations. In parallel, land `BlockRuns`, `SkipIf`, and implicit
   index parameters on `CodeStepsIn.step` in `Millipede/Backend/SelRuns.lean`, then migrate
   `Millipede/Target/X64/SelOkBin.lean` and `Millipede/Target/X64/SelOkDiv.lean`. Verify build
   time, LOC impact, and cold-reader clarity on this slice before scaling out.
2. Wave 1 migrates backend and target selection across `Backend/` and
   `Target/{X64,A64,RV,RV32,RV64}/`. Land shared bundles in `Backend/` for `SelTarget`,
   `SelStep`, `SelCall`, `SelMoves`, and `Pipeline/*`, then port all target selection proofs onto
   `BlockRuns`, `SkipIf`, and `PatSite`.
3. Wave 2 migrates `Core/` and `Translate/`. Bundle ambient evaluation contexts and soundness
   outcomes in `Core/` and `Translate/{Sound,SoundScalar,Term}.lean`, coordinating with
   `Track 1.0-TranslateSoundAbstractions` so `Translate/Sound.lean` is not reshaped in parallel.
4. Wave 3 migrates `Compile/` by sub-pipeline, landing shared input and outcome bundles at the
   top of each cluster before refactoring per-expression cases: `LowerSim*` store and step
   simulation bundles, `BorrowSound*` and `TypeSound*` environment and preservation bundles,
   `LabelSound*` and `CtSound*` relational pair-state and leakage-outcome bundles, and `Inline*`
   and `CCallProof` call-frame bundles.
5. Wave 4 bundles linking and placement premises in `Link/` and cleans up remaining wide
   signatures in `Meta/` and `Object/`.
6. Wave 5 ratchets directory-wide enforcement by adding each completed directory to an enforced
   list in `scripts/lib/lean-readability.py` so pre-commit checks guard the whole directory
   against regressions.

## 4. Document hygiene and manual refresh

The agent-facing documentation tree is consolidated to four core files under `doc/agents/`
(`DECISIONS.md`, `STYLE.md`, `WORKING.md`, and `WORKLIST.md`), plus `doc/agents/NEXT.md` and the
single worked Lean reference `doc/agents/style/readable-lean-example.md`. `doc/README.md` marks
`doc/REFERENCE.md`, `doc/PROOFS.md`, and `doc/PHASES.md` as human-facing manuals that agents need
not load unless editing them.

One documentation follow-up pass remains queued: refresh `doc/REFERENCE.md`, `doc/PROOFS.md`, and
`doc/PHASES.md` to match the current six-target, three-axiom baseline, remove references to
removed examples, and replace remaining links to retired agent documents.
