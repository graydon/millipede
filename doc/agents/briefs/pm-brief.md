You are PM, doing step 2 of private by default for Millipede, a verified compiler embedded in Lean 4. You are working in a git worktree of /workspaces/millipede.

## Read first

- `doc/agents/DESIGN.md`, "Modules and declarations": a module hides what it does not export.
- `doc/agents/DECISIONS.md`, items 19 and 23: no blanket public.
- `doc/agents/STYLE.md`, Lean rule 5.
- REFERENCE, "Public and private functions".
- `doc/decisions/elaborator.md`, "Private functions".

The owner said: "public-by-default is a bad mechanism for a module system! They're supposed to do information hiding."

## What step 1 (PV) built

PV's work is on main:
- `private`/`public mp def`;
- private functions get private names and no published interface entry;
- `mp emit` makes their symbols local;
- `mp build` refuses a unit that imports a private symbol.

The option `mp.privateByDefault` defaults to false, because about 100 files with `mp def` (the examples, `Lib/*`, tests, MultiA) use no `public section`. Under Lean's rule their functions would all become private.

## Task

1. **Turn private by default on everywhere, then delete the option.**
   - A plain `mp def` in a `module` file follows Lean's `Visibility.isInferredPublic`.
   - For each module, mark `public` exactly the functions, types, constants and theorems that another module, a program (`mp program`'s units, `mp build`), a C harness (`scripts/examples/*.c` call symbols by name) or a test uses. Everything else stays private.
   - Find the users with grep across `Millipede/`, `scripts/` and the `units [...]` lists.
   - Pure Lean model and spec definitions that importers' proofs unfold need `public`, and `@[expose]` where they are unfolded.
2. **Remove every blanket `@[expose] public section` / `public section`** from files that declare `mp def`s. The compiler's own Lean modules, outside `Examples`, `Lib` and `Tests`, may keep theirs for now, as STYLE rule 5 allows.
3. **The lint, two layers:**
   - In `scripts/lib/lean-code.pl`, which `test-modularity.sh` runs on every file and the pre-commit hook runs on changed files: refuse a `public section` in a file that declares an `mp def`. Add a seeded case in `scripts/lib/scan-seeds.sh`.
   - In `mp def` itself: refuse a plain `mp def` inside a `public section`, telling the user to write `public mp def`. No edit to a source file can get around this.

   These files are guarded: edit them with the Edit tool, not sed or heredocs.
4. **Measure.** Count the public declarations before and after, both overall and per example group (`Millipede/Examples/README.md` has the groups). Report both counts: they are the size of the interfaces. Check the rebuild claim on one real pair, for example a WgText helper's contract edit not rebuilding WgConfig.
5. **Update `Millipede/Examples/README.md`** if it describes interfaces, plus REFERENCE and `elaborator.md`. Do not edit `doc/agents/*`.
6. **Run the gate:**
   - build all six targets: Millipede, Millipede.Tests, MillipedeLib, Millipede.Examples, Millipede.Tests.Programs and MillipedeMulti;
   - `audit.sh`, `test-meta-audit.sh`;
   - `test-generated.sh --update`, run alone, then read the diff: private names change, public statements do not;
   - `test-multimodule.sh`, `test-examples.sh`, `quick.sh`, `test-elab-lib.sh`, `test-modularity.sh`.

## Coordination

- SL may still be changing `Examples/Crypto/Hkdf.lean` and `Blake2s.lean`. Do those two last, after `git log main --oneline | grep "Merge SL"` shows SL merged, or leave them for a follow-up commit.
- The optimiser agents (OF, BX, CP, SR) work in `Backend/` and do not touch examples.
- This change touches nearly every example, so commit in groups (one commit per example group), merge main between groups, and keep each commit green.

## Rules

Commit with `--no-gpg-sign`. Never skip hooks. No sorry, axiom, native_decide or bv_decide.

## Deadline and report

The deadline is about 3 hours. Report in a few plain lines: the counts before and after, what turned out false, and what remains.
