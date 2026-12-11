# A plan for the elaborator's metaprogramming

This plan responds to the owner's concern that `Millipede/Meta/` takes syntax trees apart by hand
and splices new ones, where it could hand that work to Lean's elaborator and metaprogramming
library. It records a survey of the 29 files, made on 2026-12-08 at commit 420c710, and a plan in
four phases. None of it is begun.

## What the survey found

The problem is real but concentrated. Four files hold nearly all of it: `Translate.lean`,
`Command.lean`, `Check.lean` and `Program.lean`. Together they are 4,950 of the 9,600 lines in
`Meta/`.

Most of the rest is either ordinary Lean that only happens to sit in `Meta/`, or small and
idiomatic. `Linear`, `Loop`, `Place`, `Registry`, `SliceOps`, `Quantity`, `Trace`, `Effect`,
`Data` and `Units` contain no syntax quotations and build no terms by hand. `Foreign`, `Module`,
`Ops` and `ProofTactics` declare syntax and small elaborators the usual way.

Nothing found is a soundness problem. The kernel checks every proof these files produce, and
`checkSealed` checks what each proof may unfold. The cost is brittleness:
- errors appear far from their cause;
- ordinary Lean code is refused;
- a change to one definition means hand-editing many constructions of it.

Five habits account for most of it.

1. **Kernel terms built by hand** (`Translate.lean`). The file holds about 225 raw applications,
   such as `mkApp4 (tc ``Typed.Atom.lit) g.scope (toExpr s) nE fits`.
   - Implicit arguments are passed by position.
   - Universe levels are written as constants, as in `.const ``LT.lt [0]`.
   - Unification is written by hand (`unify`) in place of `isDefEq`.

   A wrong argument shows up only as a kernel error on the finished proof. A change to any
   `Typed.*` signature means finding every application of it by hand.

2. **Proofs and statements produced as source text** (`Command.lean`). The file holds about 212
   syntax quotations, 76 of them tactic syntax. Statements, definitions and tactic scripts are
   assembled as syntax and then elaborated. A proof that is structural, rather than one that
   needs `vcgen` and `grind`, would be simpler and faster as a term.

3. **Commands read by position.** `Command.lean` and `Program.lean` read their command syntax as
   `stx[6]`, `stx[7]` and so on, 31 times in all, with a few more in `Accessor` and `Unit`.
   Adding an optional clause to `mp def` silently shifts every index. This has already broken
   once, when the capabilities `effects` clause moved place aliases.

4. **Types read from their spelling** (`Check.lean`, `Generic.lean`, `Slice.lean`). `checkType`
   recognises types by matching their syntax rather than elaborating them. One comment reads
   "`&Cap c` is `&(Cap c)`, though Lean reads it as `&Cap` applied to `c`". Built-in names are
   compared by spelling, for example:
   - `` f.getId == `min ``;
   - `` `Q.conv || `Millipede.Q.conv ``;
   - `` `Nat ``;
   - `` `Cursor ``.

   These comparisons break under `open … renaming`, an alias, an abbreviation, or a user's own
   `min` in scope. `resolveFn?` asks Lean first, but falls back to a home-made walk of the
   namespace prefixes.

5. **No macro expansion.** Nothing in `Meta/` expands macros before walking a body. A user's
   macro inside an `mp def` is refused, not understood. Some of the refusal is deliberate, since
   `Foreign.lean` refuses foreign syntax. But a notation that unfolds to supported syntax should
   be accepted.

Two things look hand-built but are deliberate, and the plan keeps them:
- A checker of its own for statements and places. Lean's `do` elaboration erases places,
  `&mut`, borrows, linearity, and the difference between wrapping and checked arithmetic, and
  reading its output back would tie the compiler to the internals of Lean's `do` elaborator.
- `checkSealed`. Lean's module system hides bodies only across modules, while `checkSealed` also
  works within one.

## What Lean offers in their place

- **Qq** (`leanprover-community/quote4`) gives typed term quotations, as in
  `q(Typed.Exp.letIn $g $a $b)`, and is checked when the metaprogram compiles. It produces the
  same raw terms, so it costs nothing at run time. It is an added dependency.
- **`mkAppM` and `mkAppOptM`** infer implicit arguments. They are slower than raw applications.
- **Proof by reflection.** The translation becomes an ordinary Lean function from the IR to the
  typed term, and one `rfl` or `decide` closes the proof. The metaprogram then only turns the IR
  into a term with `toExpr`, which `Ir.lean` already derives for Core.
- **Elaborating types and resolving names with Lean**: `elabType`, `resolveGlobalConstNoOverload`,
  and `realizeGlobalConstNoOverload` without a fallback. Built-in names are then compared as
  resolved constants, as in `` n == ``Millipede.Q.conv ``.
- **Named syntax patterns**: one quotation pattern over the whole command
  (`` `(mp def $[inline]? $id $bs* : $ty $[requires $r]? … := $body) ``), or a
  `declare_syntax_cat` with `elab_rules`.
- **`liftMacroM (expandMacros stx)`** before the walk.

## The plan

Every phase is a refactor that keeps every generated theorem's statement unchanged. Phase 0
builds the check for that. Each phase is one agent with a line budget, and the gate runs green
after each step.

**Phase 0: a regression net. About 100 lines, mostly in a script.**
- Write a script that prints, for every `mp def` and `mp prove` in Examples, Lib and Tests, the
  statement of each generated constant: `spec`, `safe`, `Contract`, `denote_eq`, the normal form,
  `core` and the cost. The script compares the output with a stored copy.
- Every later phase must leave that output unchanged, except where a change is intended,
  explained in the commit and reviewed.
- Add a test of the elaboration time of a large module, so that no phase makes it slower without
  being noticed.

**Phase 1: commands and names. About −100 to +50 lines.**
- Replace every positional `stx[n]` read in `Command`, `Program`, `Accessor` and `Unit` with
  named quotation patterns over the whole command.
- Resolve every built-in name through Lean (`min`, `replace`, `Q.conv`, `Cap.narrow`, `Cursor`,
  `Nat`, `Slice`, `Window`, …) and compare constants, not spellings.
- Drop the fallback in `resolveFn?`, and add a test with `open … renaming` and a shadowing local
  `min`.

**Phase 2: types in `Check`. Likely a net cut.**
- `checkType` elaborates the type with Lean and reads the elaborated term. This covers scalars,
  `Arr`, references, slices, structures, enums, `Q u`, `Cap c`, indices and generic parameters.
- Keep the statement and place checker as it is.

**Phase 3: terms in `Translate`. The largest phase. Spike first.**
- Spike both routes on two constructs, `letIn` and `join`, timed on a 160-statement body and a
  module of 40 `if`s:
  - (a) `mkAppM`, a mechanical conversion of the `mkApp` sites;
  - (b) reflection, a Lean function `Typed.ofIr` with the soundness proof unchanged and the
    metaprogram reduced to `toExpr`.
- Choose by time and by lines.
- (a) is lower risk.
- (b) removes most of `Translate.lean`'s term building and makes the translation itself ordinary
  Lean. Its risk is the kernel's reduction time on large bodies, because the typed term is
  dependent and `ofIr` returns an `Option` of a sigma type.
- In either case, replace the hand-written `unify` with `isDefEq`.

**Phase 4: statements and proofs in `Command`.**
- Build statements (`Pre`, `Post`, `Contract`, `SafeGoal`, `Agrees`) as terms, with
  `mkForallFVars` and `mkAppM`, not as syntax.
- Keep generated tactic scripts only where automation must search, that is `spec` and `safe`
  through `vcgen` and `grind`.
- Build every structural proof directly as a term. `denote_eq` already is; check `pre_of_isSome`,
  the bridges, the cost and `recordContract`.
- Split `Command.lean`, now 1,935 lines, along the way, into the command, statements, proofs and
  `checkSealed`.

## Decisions

The three questions the plan left open are settled as follows.

1. Qq is not added. The project uses Lean's core library and Std alone (DECISIONS.md, 38), and the
   modularity guard refuses a `require` in the lakefile, so phase 3 chooses between reflection and
   `mkAppM`, and phase 4 builds statements with `mkForallFVars` and `mkAppM`.
2. Macros inside an `mp def` stay refused. Only Lean and `Millipede.Meta` may declare a macro or a
   notation, because the scanners refuse one in any other file and `refuseForeignSyntax` refuses
   every `mp` command while one is in force, so there is no user macro to expand. Expanding Lean's
   own macros before the walk would erase the syntax the checker reads, such as `a[i]` and
   `a + b`, so phase 2 keeps only its work on types.
3. The order is 0, 1, 2, 3, 4, because phase 1 is small and stops a known kind of breakage, and
   phase 3 is the largest and needs the spike's result.

## Estimate

- Phases 0–2 are small to medium.
- Phase 3 depends on the spike:
  - route (a) is perhaps 1–2k lines changed, about line-neutral;
  - route (b) might remove more than 1k lines.
- Phase 4 is medium.

None of these figures has been measured. Phase 0 and the spike come first so that the rest is
planned from numbers.
