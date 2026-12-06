# Decision log

This file records the decisions made while building Millipede that the owner did not make
themselves, each with its reason, so that the owner can review and reverse them. The owner's own
decisions are in `doc/agents/DECISIONS.md`. Every entry follows the design criteria: keep it simple,
do what a C compiler would do, and preserve modularity.

## Modularity

- A module compiles to a `CompiledUnit`, which holds its object and its interface, the
  declarations of its exports (`Core.Decl`: symbol, signature, cost and stack bounds, inline body).
  The compile of another module and the linker read only units. A C compiler's object file and
  header play the same parts.
- `f.core` and every proof are private, and no command defines a constant holding a module's bodies. The normal form is
  noncomputable. Equation lemmas and lemmas that proofs make on demand are private copies, and
  every generated declaration records the three standard axioms. So a body edit leaves a
  module's public `.olean` unchanged and rebuilds no importer.
- Programs written in Millipede (the arena library and the examples) are not precompiled. Lake
  rebuilds every importer of a precompiled module when one of its bodies changes, and their normal
  forms cannot run anyway. The compiler library stays precompiled, as the owner asked.
- Commits are guarded by a scan of added lines (`scripts/precommit-modularity.sh`, run by the
  pre-commit and pre-merge-commit hooks), a guard on commands that would skip it
  (`scripts/lib/commit-guard.sh`), and an auditor agent on each commit and merge. An independent
  audit runs every hour.

- The guard that matters is a git `reference-transaction` hook. It runs for every update of a
  branch, however the update is made, and no option skips it. A list of forbidden commands can
  never be complete; it only adds depth. Write and Edit of `.git/` are refused, and edits of the
  guard files pass an auditor that rejects any weakening. `scripts/test-ref-guard.sh` tries each
  route the audits found, in a throwaway clone.
- Whether a function's `spec`, `safe` or `contract` theorem is proved is part of its public
  interface, because callers cite those theorems. A body edit that changes a proof's outcome
  therefore rebuilds importers. This is accepted: it is a change of what the module promises, not
  a leak of its body.

- A proof that `mp def` or `mp prove` accepts may cite another Millipede function only through
  that function's contract theorems as `mp` recorded them (name and statement checked), or through
  a statement that holds by definition with every other body sealed. This holds whether the cited
  constant is local or imported and whatever its name, so facts derived from a body never reach
  another function's proof. Once a function's own proofs are done, its body is sealed from later
  proofs of its module, as from importers (DECISIONS 17).
- Each function's cost model comes from the types that function names, its inline callees
  included, so an edit of one body never changes another function's declaration. The inliner is
  handed only bodies marked `inline`.
- `mp` commands run only in modules without `import all`. Linking reads objects in a separate
  link-only file.

- The guards defend against drift by cooperative agents, not against a saboteur. A shell with write
  access can always defeat checks that run from the same working tree, for example by gutting the
  scanner through a glob spelling the command guard does not recognise. Against that the defence is
  detection: the hourly audit compares the guard files with hashes pinned outside the repository,
  and every change to a guard file must come with a reason in this log. Meta code is refused
  outside `Millipede/Meta/`, because it is the only way an ordinary module could write the
  elaborator's registries or hide a term from the proof checks.
- Agents never push or bundle; the owner publishes.
- The git hooks run from the primary checkout's working tree (`core.hooksPath`). Running them from
  a pinned copy outside every working tree would be stronger, but changing the setting is refused
  to agents by design, so it waits for the owner. Meanwhile, the primary checkout must stay on a
  branch (the command guard refuses bisect and detached checkouts there), and `check-hooks` compares
  the hooks with the hashes pinned outside the repository.
- Every command hook blocks when it fails, so a crash in a guard never lets a command through.
- Residual risks recorded by the fourth audit: the elaborator trusts constants of modules named
  under `Init`, `Std` and `Lean` (exploitable only by shadowing the toolchain's own packages), and
  `Millipede/Meta/`, where the sealing rules live, is covered by the seeded tests of
  `scripts/test-multimodule.sh` rather than by the edit auditor or the hash pin.
- The elaborator's registries keep an imported entry only when it comes from the module that owns
  it: a unit from the module of that name, a declaration or contract record from the module that
  defines the function's `f.sig`. A function's declaration is read only from its own module's
  unit. So no module can forge another's interface, bounds or contract.
- An imported definition is judged by its visible value as well as its type, with two exceptions:
  `g.Agrees` and `g.coreSpec` as `mp def g` made them in `g`'s own module, which `mp def` records
  in the owned contract registry and which have the types `FnMeaning → Prop` and `Core.Spec`. A
  definition of either name that `mp` did not make is judged like any other. `g.Agrees` says what
  it means for a meaning to agree with `g`, and `g.coreSpec`'s postcondition says that a call
  gives what the normal form `g` gives; both name `g` but nothing of its body. Every caller's
  `denote_eq` takes `g.Agrees`, and every caller's `safe` and `contract` read `g.coreSpec`, so a
  call to an import is proved exactly as a call within the module (DECISIONS 17).
  `scripts/test-multimodule.sh` checks both sides: the cross-module caller is proved, and a
  definition whose value carries a fact about a body is refused.
- A value that must be known before the program runs, such as an array's length, a constant used
  as a literal, the bound of `min` or a written cost, is evaluated with every definition unfolded,
  which sees through the seal on a body. `reduceStatic` therefore refuses a value whose constants
  reach a function's normal form or Core term, through the values of the definitions they use,
  because the declaration that holds the value would otherwise depend on that body. This is
  conservative: a value that only mentions a function, as a proof inside it might, is refused too.
- A command that `mp` generates is checked as it is made, and the `mp` command that generated it
  fails when it logs an error or leaves its constant undeclared. A failed `mp def`, `mp prove` or
  `mp program` then restores the environment, so it records no function, contract or program, and
  `mp program` and `mp unit` make their constants before they record anything. The names that Lean
  reserves for the equation lemmas of each name `mp` makes, `eq_def`, `eq_unfold` and `eq_1`, are
  refused up front as well, because a theorem declared under one of them makes Lean refuse the
  definition. A C compiler likewise writes no object for a unit with an error.
- Agent worktrees are removed once merged, so no old tree is left to merge from.
- A structure or inductive whose fields mention another Millipede function counts as a statement
  about that function, so a proof cannot reach a body's consequence through a projection. This is
  conservative: such a type is refused even where it is only used as a type.
- A syntax extension is meta code. A module-local `macro_rules` could rewrite a declaration that
  `mp def` generates, such as `g.Agrees`, before it is elaborated, so the statement `mp` records
  would not be the one it built. Outside `Millipede/Meta/`, the scanners therefore refuse
  notations, `infix`/`prefix`/`postfix`, syntax categories, macro attributes, command and term
  quotations, and every `syntax`, `macro` and `macro_rules` that is not a one-line tactic form.
  Tactic macros are kept because a tactic only builds a proof, which the kernel and `checkSealed`
  judge.

- Modularity was declared closed when an independent closure audit found no whole-program route
  within the threat model above, after eight audits whose findings were each fixed with a test
  that goes red without the fix. The hourly audit keeps checking, and any finding stops other work.

## Semantics and proofs

- An extern call's event holds word arguments and slice lengths, never addresses. Buffers travel
  as the bytes read and written. Addresses depend on where the stack sits, and traces must not.
- A function's data block is a memory region that exists from entry to return, as CompCert does.
  Its starting bytes are whatever the stack held. Selection's statement chooses Lin's bytes there
  to equal the machine's, rather than zeroing the block, because a C compiler does not zero frames.
- After a call, caller-saved locations hold values that may differ at every call (`junk`, indexed
  by a call counter), as on the machine.
- No byte of the machine is ever undefined in a compiled program, because selected code pushes
  only defined registers. Selection's invariant states this globally.
- A narrow argument is masked at the callee's entry and a narrow C result after the call, as gcc
  does. A lowered function returns a narrow result zero-extended into its words, a convention of
  Millipede's own on top of C's, so its result words are compared with Core exactly and the
  canonical call environment gives the same words. A C function's result word is compared on its
  value bytes only, and lowered code reads no more of any result than those bytes.
- A loop's counter, a parameter and the payload a `match` binds are variables that no term
  writes, as the checks ensure, so `lower` marks them not writable and the simulation's record of
  what a term leaves alone keeps their slots, which is how a loop's counter survives its body.
- `Lower.Realises` speaks only of argument words below `2 ^ bits`, because a Flat callee sees its
  words as machine words, and two calls whose words differ by `2 ^ bits` reach it as one call
  that could not write both targets.
- A hidden result pointer always points at a fresh buffer that is copied into the destination
  after the call. A C compiler does the same when the destination may alias an argument.
- The borrow checker refuses: assignment of a reference; a reference that outlives its variable;
  an assignment nested in a value; reading a reference twice out of a pair. These close the holes
  that broke the inliner's and lowering's statements.

- The normal form of a loop is `Loop.run range limit init body`, which mirrors the Core loop step
  for step over the variables the loop assigns, so one simulation lemma proved by induction covers
  every loop. The normal form tests the loop's static bound as the Core term does, because without
  the test a loop over more counter values than its bound returns in the normal form while the
  Core term is stuck, and `denote_eq` would be false. A loop without `return` returns `Empty`.
- `mp def` reports an error when it cannot prove `f.denote_eq`, since the symbolic evaluation
  covers every function of the examples and the library. Each proof that `mp def` or `mp prove`
  attempts has its own bound on heartbeats, `mp.proofHeartbeats`, and running out leaves the
  theorem unproved with a message rather than failing the command.
- A function's `safe` and `contract` hold for every environment that meets its callees' specs,
  while `denote_eq` takes each callee's agreement with its normal form, so the specs say enough to
  give the agreement. The postcondition of `g.coreSpec`, for a function with a normal form, says
  that the result is the normal form's wherever it gives one. The normal form of a function with a
  `requires` clause tests the precondition first, so `g.pre_of_isSome` says that a result of `g`
  means the precondition held, and a caller whose normal form gave a result called `g` only where
  `g`'s spec applies. A precondition that is not decidable is tested classically.
- `mp def` proves `f.safe` from `f.denote_eq` and either `f.spec` or a triple that says only that
  the normal form gives a result, which `vcgen` proves with the invariant `True` for each loop. An
  unproved `f.safe` is an error once `f.spec` is proved, and before that it waits for `mp prove`,
  which reports an error when it proves `f.spec` and `f.safe` still fails. A function without a
  normal form keeps the warning, because its safety rests on the interval analysis alone.

## Bounds

- Cost and stack bounds are loose linear bounds in symbolic inputs and part of the declaration, as
  the owner set out. Cost is rounded up to a power of two. Stack is exact for now.
- A loop bounded by a slice's run-time length still lacks a symbolic limit. `Exp.loop` takes a
  number, and such loops use a large constant. Deferred until the stages that use the limit are
  stable.
