# Decision log

This file records the decisions made while building Millipede that the owner did not make
themselves, each with its reason, so that the owner can review and reverse them. The owner's own
decisions are in `doc/agents/DECISIONS.md`. Every entry follows the design criteria: keep it simple,
do what a C compiler would do, and preserve modularity.

## Modularity

- The owner judged on 2026-12-07 that the guarding had become too paranoid, and asked for it to
  be dialled back while keeping guards and audits. The independent audit now runs every six hours
  instead of hourly, and only over substantive merges. Real whole-program code, premises or body
  leaks are still fixed at once; routes that need deliberate sabotage, or that only respell code
  past a scanner, are logged as residual risks rather than starting new rounds of hardening. The
  hand-written lexer of the scanners, `scripts/lib/lean-code.pl`, is not extended further: the
  Lean-level code audit and `mp`'s own refusal of foreign syntax, which read Lean's own parser and
  environment, carry the guarantee, and the scanners are an early warning at commit time.
- Following that judgement, the guards were cut back to the checks that catch whole-program code
  an agent writes without meaning to evade anything. What stays is the shared list of
  whole-program patterns, the refusal of `import all` and of meta code, macros and syntax outside
  `Millipede/Meta/` in their plain spellings, the `module` header of each library file, the
  refusal of `skipKernelTC`, the simple lakefile patterns, the three git hooks, the multi-module
  tests, the Lean-level code audit, `mp`'s refusal of foreign syntax and `checkGenerated`, the
  audit of forbidden tactics, and `check-hooks` with the pin. Each removal below defends only
  against a change built to slip past a scanner, which the commit auditor, the code audit and
  `mp`'s own checks still meet, and where an entry below describes one of these refusals, this
  entry replaces it. The removals are these:
  - the hand-written lexer, so `scripts/lib/lean-code.pl` now only blanks comments and reads each
    line, and code hidden behind a comment marker inside a string passes it;
  - the refusals of unusual paths (odd characters, newlines, quoted names), symbolic links,
    submodules, `.gitattributes` and `.gitmodules`, and Lean files outside `Millipede/` and
    `scripts/`, while every diff is still read with `--text --no-textconv --no-ext-diff`;
  - the parser of the lakefile's tables, `scripts/lib/lakefile-roots.pl`, and the pattern for
    inline tables;
  - the list of the elaborator's files, `scripts/lib/meta-files.txt`, which cost an edit by the
    lead for every new file of the elaborator, so every file under `Millipede/Meta/` is again the
    elaborator's, and the content rules of `Millipede/Meta/ProofTactics.lean`;
  - the respellings of meta code (escaped names, `meta` or an attribute split across lines,
    `autoParam`, names that build syntax by hand, the elaborator's state under its short names,
    `getThe`, the elaborator's rarer internal names) with their lists of exempt files, and the line
    patterns for input and output, all of which the code audit refuses in the library by what they
    mean;
  - most seeds of `scripts/lib/scan-seeds.sh` and of the code audit's seeded run, keeping one seed
    per remaining check;
  - the command guard's refusals of git configuration in the environment, aliases, `--git-dir`,
    `git stash create`, commands that make commits without pre-commit (the reference-transaction
    hook scans those), spellings of a commit that hide it from the auditor, and moves of the
    primary checkout made from elsewhere, while a command that names a guard file is now refused
    only for a file command such as `rm`, `cp` or `sed -i`, or a redirection into a guard path, so
    a read with `perl` or `python3`, or a redirection elsewhere, passes;
  - the route matrix of `scripts/test-ref-guard.sh`, which now checks a plain commit, a commit that
    skips the hooks and a clean commit, in a clone that has `main`, so the hook reads only the
    commit's own change;
  - the identification of live agent work trees in `scripts/lib/forbidden.py`, which now skips
    `.claude/` whole.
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
- The audit of the extensions round found one whole-program read and fixed it. `mp program` took
  the contracts of every imported extern into `p.Assumed` and the ledger. It now takes only those
  of the externs whose effect classes `init` and `step` declare. That audit recorded these residual
  risks:
  - Two sibling modules may declare one C symbol with different bounds or effect classes, since
    each module checks agreement only within its own imports. The link's ledger then lists both.
    This is a missing check, not a read beyond a module's imports.
  - `keeps` and the relation checks find a function's published relation by the name `f.keeps`
    rather than through an entry keyed by its owner. A module other than the owner could define
    that name only by sabotage, and the statement is still type-checked.
  - The link compiles a generic instance from the private generic body of the unit that owns it,
    as `DESIGN.md` allows. It is the one place where the link reads a body rather than an object.
  - The audit after the fourth and fifth phases found no read beyond a module's imports. Relation
    proofs now also cite a callee's `f.spec` and `f.pre_of_isSome` found by name, which widens
    the risk above to those names. Only sabotage could forge them, and their statements are
    type-checked.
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
  `scripts/test-multimodule.sh` checks both sides for each of the two: the cross-module caller's
  `denote_eq`, `safe` and `contract` are proved, and a hand-written `Agrees` or `coreSpec` of the
  exempt type whose value carries a fact about a body is refused.
- A value that must be known before the program runs, such as an array's length, a constant used
  as a literal, the bound of `min` or a written cost, is evaluated with every definition unfolded,
  which sees through the seal on a body. `reduceStatic` therefore refuses a value whose constants
  reach a function's normal form or Core term, through the values of the definitions they use,
  because the declaration that holds the value would otherwise depend on that body. This is
  conservative: a value that only mentions a function, as a proof inside it might, is refused too.
- No tactic block is part of `mp def`, `mp extern` or `mp program`: `by`, `show … by`, `‹t›` and
  `by_elab` are refused anywhere in the command. The hourly audit showed that a tactic block in a
  parameter's type, an array's length, a cost or a contract runs while the declaration is
  elaborated, unfolds an earlier function's body (`with_unfolding_all decide`), and leaves only the
  numeral it chose, so the declaration depended on that body while the term left named no function
  and `reduceStatic` saw nothing. The terms of these commands are also elaborated with every
  function's normal form and Core term sealed, by a predicate on unfolding that holds at every
  transparency (`withSealedBodies`). The seal alone does not suffice, which is why the refusal
  stays: it stops `with_unfolding_all decide` and `rfl`, but `decide +kernel` reduces in the kernel,
  which no predicate of the elaborator reaches. Elaborating in the public view instead would seal
  the module's own bodies too, but would refuse the private definitions that sizes and costs may
  name. Lean's own term elaborators still run fixed tactics, such as the bound proof of `a[i]`,
  which only prove a side condition and choose no value.
- A type's linearity and layout are its own module's. A type is linear when the module that
  defines it declares `T.instLinear` (`deriving Linear` makes it), read by name and module rather
  than by instance search, so an orphan instance in another module neither makes a plain type
  linear nor, erased with `attribute [-instance]`, makes a linear one plain. The `Data` instance
  that instance search finds for a type must be declared in the type's module, or the type is
  refused where it is used, so a higher-priority orphan cannot change the layout that importers'
  statements read. `deriving Data` and `deriving Linear` are refused outside the type's module, the
  scanners refuse `[-instance]` outside `Millipede/Meta/`, and the code audit refuses an instance
  of `Linear` or `Data` declared outside its type's module. The instances and rewrite rules that
  `deriving` makes are named from the root (`T.instData`, not `N.N.T.instData` inside `namespace
  N`), as `T.instLinear` must be for the name to be read.
- A type's indices are reduced in the public view, as every module sees them, so the module that
  defines a function and its importers compute the same index: a unit defined by a `def` whose
  value is not exposed stays its name in both, and an index naming a constant private to its
  module is refused. A unit whose value is not exposed then has no scale anywhere, so `Q.conv` from
  it is refused in its own module too; a unit is declared with `abbrev`. Array lengths, costs and
  constants used as literals are numbers, compared as numbers, and are still evaluated in the
  module's private view, where they may name its private definitions.
- The constants that hold a function's bodies are named after the module that defines it, so a
  check run in a file that sees an imported module's private part finds them.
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
- The audit's scan of forbidden tactics skips an agent's live work tree, which is a checkout of
  another branch audited on that branch, so one agent's unfinished proof does not turn the gate
  of the primary checkout red. It skips only a work tree directly in `.claude/worktrees` that git
  registers and does not mark prunable, whose `.git` file and registration name each other, and
  under which the checkout tracks no file; seeded cases show that a work tree in the sources, one
  whose `.git` file is gone, and a made-up `.git` file are all still scanned.
- Elaborator code run in place is meta code too. The hourly audit showed that an `#eval` whose
  do-block Lean infers as a command, or a `by_elab` term, could elaborate a notation from a string
  or call `importModules` with `importAll` and read another module's private bodies, while naming
  none of the refused types. Outside `Millipede/Meta/` the scanners now refuse `#eval`, `by_elab`,
  `elabCommand`, `runParserCategory`, `importAll`, the `Lean.Elab` namespaces and the unsafe IO
  escapes, and loading modules at run time (`importModules`, `readModuleData`) is refused in
  every Lean file but the elaborator and the audit's own reader of claims,
  `scripts/lib/Statements.lean`. The two negative tests in `Examples/MultiImporter.lean` that
  used `#eval` now use a definition and an `example`.
- The scanners read every file they are meant to. The hourly audit showed that a path with a
  non-ASCII character or whitespace was quoted or split and so skipped, that a symbolic link
  replaced by a file escaped the per-file checks of a commit, and that `runFrontend` and other
  spellings loaded modules unseen. Tracked paths are now plain (letters, digits and `_./+-`),
  tracked symbolic links are refused, the per-file checks cover added, copied, modified, renamed
  and retyped files, and the run-time loading patterns cover the `Elab` namespace, the frontend
  and every prefix of `importModules` and `readModuleData`.
- A syntax extension is meta code. A module-local `macro_rules` could rewrite a declaration that
  `mp def` generates, such as `g.Agrees`, before it is elaborated, so the statement `mp` records
  would not be the one it built. Outside `Millipede/Meta/`, the scanners therefore refuse
  notations, `infix`/`prefix`/`postfix`, syntax categories, macro attributes, command and term
  quotations, and every `syntax`, `macro` and `macro_rules` that is not a one-line tactic form.
  Tactic macros were kept because a tactic only builds a proof, which the kernel and `checkSealed`
  judge; the next entry ends that.
- No syntax of any kind outside `Millipede/Meta/`, tactic macros included. The hourly audit
  found that the scanners read only a line's start (`open X in notation`, `/-- d -/ syntax`, a
  `macro_rules` whose first alternative is a tactic and a later one rewrites `mp def` all passed),
  that the code audit allowed macro and parser registrations and could not see `Lean.Macro` or
  `Lean.Syntax`, which `Init` declares, and that a one-line tactic macro runs arbitrary elaborator
  code: it can build a `by_elab` term by hand and read another module's private part while
  leaving no constant behind. So:
  - the proofs' three tactic macros (`grows`, `sites_within`, `core_eval`) moved to
    `Millipede/Meta/ProofTactics.lean`, which imports nothing; its quotations are unhygienic and
    only name lemmas, resolved where the tactic is used;
  - both scanners remove a file's comments (`scripts/lib/lean-code.pl`, by a lexer that reads
    strings as Lean does and by the plain removal, a line refused when it matches in either) and
    refuse every syntax-declaring command, every syntax quotation and the names that build syntax
    or an `autoParam` by hand anywhere in the code of a file outside `Millipede/Meta/`. The lexer
    refuses the strings it could misread: raw strings, and a `{…}` part holding a quote, a brace,
    a prime, a comment marker, a backslash or a line break, since Lean may read it as an
    interpolated term holding a string of its own; the library's five such strings are built with
    `++` instead. The old line-start patterns stay as a second reading of raw lines;
  - the code audit no longer allows `Lean.Elab.macroAttribute`, `Lean.Parser.parserExtension`,
    `declMetaExt` or `metaExt` (the `meta` marks, which only macros wrote outside the elaborator)
    in a module outside `Millipede/Meta/`; the allow-list applies only to those modules, since the
    audit exempts the elaborator's. It also refuses a constant whose type or definition mentions a
    constant under `Lean` that `Init` or `Std` declares, outside `Lean.Grind`, `Lean.RArray` and
    `Lean.Order` (the logic `grind` and `vcgen` leave in definitions), and even there one whose
    type mentions the rest of `Lean`; or any constant of Lean's own whose type does, such as
    `autoParam`. A macro, a syntax declaration and notation are definitions of such types, so a
    `local` one, which leaves no extension entry, is refused too, as is a binder's `:= by`
    default, whose tactic is stored as a `Lean.Syntax` (the one such binder in the library,
    `SpotsApart.frame`'s, is now an explicit argument);
  - `mp def` checks that `g.Agrees` and `g.coreSpec`, the statements `checkSealed` lets a
    caller's proof read, are exactly what the term elaborator makes of the values `mp` built
    (`checkGenerated`). A command macro does not reach that term, but a term macro does, and
    changes both alike (corrected below: this check alone does not stop a macro that slips past
    every scanner; `mp` now also refuses to run while one is in force).
  Each form is seeded: the probes' forms in `scripts/lib/scan-seeds.sh` and as modules of the
  seeded code audit, each refused for its reason and missed by the guards before this change, and
  a module whose macro adds a fact to `g.Agrees`, which must fail to compile with `mp`'s refusal.
- The lexer of the scanners reads a prime as Lean does. It took a prime after `!` or `?` for part
  of an identifier, as it would be after a letter, so in `!'"'` it opened a string at the
  literal's quote that closed at the next real `"--"`, and the rest of that line passed as a
  comment while Lean read it as code: a `local macro` passed both scanners and only the code audit
  caught it. A prime now starts a character literal at the start of any token but an identifier,
  as Lean's `tokenFn` decides, and identifiers and numbers are read with Lean's own classes of
  characters (a letter-like `℘` continues an identifier; `2x` is a number and an identifier). The
  scanners also refuse a character literal of a quote, a prime, a brace, `-` or a line break
  outside `Millipede/Meta/`, which a misread start would turn into the start or end of a string,
  an interpolated part or a comment; `'/'`, which the HTTP example uses, stays readable, since a
  `/` makes a comment marker only beside a `-` and the literal's primes stand on both sides. The
  probe and the letter-like form are seeded in `scripts/lib/scan-seeds.sh`.
- `mp` refuses to run while a syntax extension it does not admit is in force. `checkGenerated`
  elaborates the value `mp` built with the term elaborator, which expands term macros as the
  generated command does, so a term `macro_rules` on `(($a).isSome = true)` changed `g.Agrees` on
  both sides and was not refused, and `g.SafeGoal`, `g.Contract`, `g.DenoteEq` and `g.specs` were
  not checked at all. Now every `mp` command that declares or records anything (`mp def`,
  `mp prove`, `mp extern`, `mp unit`, `mp program`) first refuses, in `requireModule`
  (`Millipede/Meta/Foreign.lean`), when the tables of macros, of term, command, tactic and `do`
  element elaborators or of parsers hold an entry declared outside Lean (`Init`, `Std`, `Lean`,
  `Lake`) and `Millipede.Meta`, an entry any other module adds, global or scoped, any entry the
  current file adds, global, scoped or local, or a binding of a key that neither Lean builds in
  nor an admitted module makes; and while an option under `debug` is set. This reads what is in
  force, not how it was spelled, so it holds even where the scanners are wrong. What the imports
  hold is read once per file. `checkGenerated` now also checks `g.specs`, `g.SafeGoal`,
  `g.Contract`, `g.DenoteEq`, `g.CostLe` and a program's `Invariant`, `InitEstablishes` and
  `StepPreserves`; it remains the check that stops a macro of an admitted module from changing a
  declaration through the command alone. The trust left is in the files of the elaborator, which
  the next entry pins. Seeded in the code audit's seeded run (`scripts/lib/meta-audit.sh`): the
  term macro in the module, `local`, and imported from another module, the declaration macro in
  the module, the `debug` option, each refused at `mp def`, and the declaration macro from a
  module `mp` admits, refused by `checkGenerated`.
- `deriving Data` is held to the same. It generates the `Data` instance, its rewrite rules, and
  for a structure with ghost data the checked constructor `T.mk?`, whose tests of the
  propositions a changed definition could drop, and a `grind` tag of each ghost field; the
  hourly audit found none of them checked. It now refuses to run while a syntax extension `mp`
  does not admit is in force, checks `T.mk?` with `checkGenerated` (in the scope of `Classical`
  that its command opens), and checks that each tag added only E-matching theorems of its field
  and no declaration. Seeded in the code audit's seeded run: a macro that changes `T.mk?` in the
  module, refused at `deriving Data`, and from a module `mp` admits, refused by the check of
  `T.mk?`, and a macro from such a module that turns a tag into another command, refused by the
  check of tags.
- `Millipede/Meta/` is exempt from the scanners' refusals of meta code and syntax and from the code
  audit, so which files are there is pinned: `scripts/lib/meta-files.txt`, a guard file, lists
  them, and both scanners refuse any other file under `Millipede/Meta/` (the pre-commit scan reads
  the list as the change records it), as the code audit audits one like any module of the
  library. A new or renamed file of the elaborator is added to the list by the lead, in an
  audited edit; an agent that needs one asks. `Millipede/Meta/ProofTactics.lean`, the proofs'
  shared tactics, is an ordinary edit path, so both scanners hold it to tactic macros that only
  rewrite tactics: no import, only its header, section and namespace, `set_option hygiene false
  in`, `syntax … : tactic` and `macro`/`macro_rules` whose right-hand sides are tactic quotations,
  with no `do`, `$(…)`, `open`, declaration, quotation of another category, name under `Lean` (but
  the simp-lemma parser its `syntax` names) or name through which a tactic runs elaborator code.
  And an option under `debug`, such as `debug.skipKernelTC`, which lets a declaration skip the
  kernel, is refused in every Lean file, the elaborator's included, but for the one exact line of
  `Millipede/Meta/Foreign.lean` with which `mp` reads the options in force to refuse to run while
  one is set. Each is seeded in `scripts/lib/scan-seeds.sh`.
- Every file of the library starts with the `module` header, a file of the library outside the
  object writer and the two mains (and the elaborator's trace and registry) may not mention `IO`
  at all, and the lakefile may not give a library or executable as an inline table or dotted key,
  which the check of roots does not read.
- Meta code is also audited from what the build made, not only from the source's spelling. The
  hourly audit kept finding spellings the line scanners missed: a simplification procedure that
  runs elaborator code inside `simp` (one replaced the environment, another ran a child `lean`
  that read another module's private part), `public` and `private initialize`, `attribute [init
  …]`, an attribute or `meta` split across lines, and `@[ extern`. The scanners now refuse those
  spellings too, but the defence that does not depend on spelling is `scripts/test-meta-audit.sh`:
  `scripts/lib/Statements.lean --audit-code` imports every module of the library outside
  `Millipede/Meta/` with its private part and refuses a constant whose type or definition
  mentions the elaborator (any constant of a module of `Lean` or `Lake`), input and output outside
  the executables' entry points, an `unsafe` constant, a load-time, foreign or exported
  implementation, a direct import of Lean, and any write to an environment extension not listed
  in `scripts/lib/code-audit-extensions.txt`, which is how a registered simplification procedure
  or any other registry write is found whatever it is called. Its seeded run compiles one module
  per refusal and a clean module outside the repository. The reader lives in `Statements.lean`
  because that is the one Lean file outside the elaborator allowed to load modules, and the hooks
  that check an agent's commits run the main checkout's scanners, which would refuse a new one.
- The scanners read what git hides or splits. A path holding a newline was split into two
  plain-looking names by `-z | tr`, so names are now read NUL-separated and whole; a
  `.gitattributes` with `-diff` made `git diff` print "Binary files differ", so every diff the
  scanners read is `--text --no-textconv --no-ext-diff` and `.gitattributes` and `.gitmodules`
  are refused, as are submodules; `:!doc/agents/*` also left out Lean files there, so only the
  documents are left out and a Lean file outside `Millipede/` and `scripts/` is refused. Input and
  output on files and processes is refused outside the object writer, the two executables' mains
  and the scripts' mains, and the lakefile may build only modules under `Millipede`, with no
  dependency, source directory, glob, extra arguments, plugin or shared library. The statement
  about every symbol's realisation is refused under any binder name. `scripts/test-scan-seeds.sh`
  plants each of these in a clone and checks that the full scan and the pre-commit scan, on the
  index and on a range of commits, refuse each one.
- Millipede's own `Core.State` shares the short name of the elaborator's, so the refusal of
  `Core.State` applies to every file but the five proof files that use Millipede's, and in those
  the elaborator's state is still refused as soon as the file mentions `Lean` or imports the
  elaborator; `getThe` is refused everywhere but in a simp lemma list of
  `Compile/LowerSimAlloc.lean`. A new file that uses Millipede's `Core.State` is added to
  `core_state_exempt` by an audited edit.

- Modularity was declared closed when an independent closure audit found no whole-program route
  within the threat model above, after eight audits whose findings were each fixed with a test
  that goes red without the fix. The hourly audit keeps checking, and any finding stops other work.

- The theorem of one function assumes of the program only that the symbols the function calls
  realise their declarations, and concludes the same of its own symbol: its code, its stack, no C
  entry at its address, representable results and calls that only append events
  (`ProgramCode.Realises`). The theorem of one module assumes only facts about its own symbols and
  the declarations it is compiled against, so an earlier module's conclusions discharge an
  importer's premises. The build is split the same way: `unitBuilt` is about one module's
  compile, and `programBuilt` only about how the link and the loader place each module and the
  reactor. The shared modularity patterns refuse the earlier
  whole-program premise about every symbol by name, and `Millipede/Tests/LinkScope.lean` pins the
  statements of the two theorems.
- Performance only; the rules above are unchanged. `checkSealed` walked the whole closure of
  imported constants again for every proof, about 2.3 s each. It now keeps, for one file only, the
  imported constants that a successful check passed and those found to mention no function. The
  cache lives in a non-persistent environment extension, so it is never exported and goes back
  with the environment when a command fails. It holds no constant of the current module, no
  private constant and no `Agrees` or `coreSpec` exemption. It is keyed on the imported Millipede
  functions that `mentionedFn` looks for, which are fixed for a file. `mentionedFn` records that a
  constant mentions nothing only once its search is complete, so a verdict does not depend on the
  order of the walk. `usedConstants` is plain `getUsedConstants`, which already names the
  structure of a projection. BoxC and BoxS in `scripts/test-multimodule.sh` check projections,
  BoxS within one module after earlier proofs have passed.

## Linking and the checks of the compile

- `linkUnits` refuses a symbol that two units declare, as `ld` refuses a symbol defined twice. The
  linker resolves a symbol to its first definition, while the source meanings take the last
  function of a name, and the refusal makes the two agree.
- A unit lists the C functions its module calls. `linkUnits` refuses one that a unit declares,
  because a call of C would reach Millipede's code with the wrong meaning, and one that no object
  defines. The compile refuses an object that defines, as a global symbol, anything its unit does
  not declare, so the linker tells Millipede's code from C's by the declarations alone. The unit
  registry keeps the list beside the object, out of the public part of a module, so a body edit
  that adds a call of C rebuilds no importer.
- The compile runs the type checker, the borrow checker and the check of call signatures again
  on each function after the inliner, and checks each body an imported declaration publishes
  before substituting it, because `lower` assumes the checks of the code it lowers. A C compiler
  checks the code it inlines in the same way.
- Each toolchain says by a Boolean check, `Toolchain.syscallAgrees`, whether its model of a system
  call agrees with Core's view of a call at a signature, and the compile refuses a system call
  that fails it. For Linux, `Driver.linuxAgrees_sound` proves that the check implies
  `Lower.SyscallAgrees`: `read` and `write` take their one slice as the second and third of three
  words, and every other call passes no slice.
- The theorem covers programs of concrete modules, which define no generic function and call no
  instance, because the units of instances are compiled apart from the modules, by
  `Driver.withInstances`, and `Separate` does not list them.

## Semantics and proofs

- The inliner's substitute copies in and out as a call does: it binds each reference argument and
  a copy of the value it points at, runs the body on parameters that borrow the copies, and
  assigns each exclusive copy back through its reference in parameter order. So the substitute
  keeps a call's meaning even when two arguments name one place, and whether a substitute is
  right depends only on the callee. A C compiler would pass the pointer through, which needs the
  borrow checker's guarantee about every caller. A function with a slice parameter or a
  reference to a linear value is not inlined, because Core cannot copy its target.
- The inliner's statement assumes that a function's arguments hold no reference, and that the
  functions it calls give back none when passed none. Core's evaluator follows a slice held in a
  variable of an array type when the body indexes it, so a value of a type without references
  that held one would make a substitute, which runs the callee's body higher in the store, read
  another cell than the call does. The link derives the first from the arguments' encodings, as a
  C compiler relies on the types of the values it is passed.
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
- A destination that stands for a place, which only an assignment gives, has a type that holds no
  reference, and when it is nowhere it is a whole variable of `Unit`. Without the first, a term
  could write a reference into an older cell and break the rule that references point down, and
  without the second, a term could change a place in Core that its code never writes.
- The lowering proof finds the home of a path only when each index of the path is below its
  array's length, so a cell that holds its value has a part at every path that has a home. Without
  the check, a destination could stand for an element past the end of an array, which Core cannot
  write, and a term with such a destination could not finish as its statement says.
- A fresh destination's bytes need lie in the data block and apart from the cells only when there
  are some. A value of a type of no bytes may get the address just past the data block, which
  wraps to 0 when the block ends at the top of the address space, and an empty span holds no
  byte that another cell could share.
- A function's entry is stuck only when a region of the caller's memory shares an address with
  its data block, `enterFrame`. An empty block or region shares none. `Lower.Statement` failed
  for a function with an empty data block placed inside a caller's region, and for any block
  over an empty region, because the free stack says nothing of an address no byte occupies.
- The memory a reference, a slice or the hidden result pointer passes to a call ends below
  `2 ^ bits`, `Lower.callView`, and so does the data block, `Lower.Premises`, as every address of
  the machine does. `Lower.Statement` failed for a reference whose target straddled `2 ^ 64`,
  because the lowered code's address arithmetic wraps there and Core's does not.
- `Lower.Premises` assumes that the functions a body calls give back no reference when passed
  none, as their declarations make sure. The borrow checker's guarantee rests on it, and a
  callee's realisation alone does not give it, since it says nothing of a call whose arguments
  match no signature.

- The normal form of a loop is `Loop.run range limit init body`, which mirrors the Core loop step
  for step over the variables the loop assigns, so one simulation lemma proved by induction covers
  every loop. The normal form tests the loop's static bound as the Core term does, because without
  the test a loop over more counter values than its bound returns in the normal form while the
  Core term is stuck, and `denote_eq` would be false. A loop without `return` returns `Empty`.
- `mp def` refuses a body that no typed term covers, so every function with a normal form has
  `f.denote_eq`, from `Typed.Exp.agrees`. Each proof that `mp def` or `mp prove`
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
  normal form keeps the warning when its safety is not proved.
- A function that calls an extern and is not generic has a normal form, and gets the contract
  `ensures True` when it states no trace contract. `mp def` proves its `safe` from `f.spec` and
  `f.denote_eq`, as it does a function without effects. An evaluation of the Core term for every
  oracle grows with the paths through the body, and with an extern call in each of 5 `if`s in
  sequence it runs out of heartbeats, where the module whose function proves its specification,
  `f.denote_eq` and `f.safe` takes 6.8 s.

- `f.denote_eq` follows from one theorem proved once, a verified translation, rather than from a
  symbolic evaluation of each function's Core term next to a normal form written in `do`
  notation, `mp_eval`, which the tables below time. The evaluation does not scale to the
  thousands of lines a module should hold. Synthetic modules of functions over two words, written by
  `scripts/bench/gen.py` and timed by `scripts/bench/elaborate.sh` with the plugin loaded as
  `lake build` elaborates a module, give these costs for one `mp def`:

  | body | `mp def` | `denote_eq` tactic | `denote_eq` kernel check in `checkSealed` |
  |---|---|---|---|
  | 5 wrapping statements | 6.2 s | 1.0 s | 3.2 s |
  | 10 wrapping statements | 7.7 s | 1.7 s | 3.7 s |
  | 20 wrapping statements | 10 s | fails: the last step cannot close the encodings | |
  | 1 `if` with assignments | 4.8 s | 0.8 s | 2.2 s |
  | 2 sequential `if`s | 7.3 s | 3.0 s | 2.2 s |
  | 5 sequential `if`s | 69 s | out of heartbeats | |
  | loop of 8 iterations, 3 statements | 66 s | out of heartbeats | |

  The evaluation splits each `if` into both paths for the rest of the body, so its cost doubles
  with every `if` in sequence, and its proofs are large enough that the kernel's check costs more
  than the tactic. A module of 100 lines, eight functions of which two loop, took 145 s, and the
  two loops failed; at that rate a module of 1,000 lines takes about 25 minutes. Beside `denote_eq`, the
  kernel's check of `f.safe`, which reduces the interval analysis with `decide`, costs 1 to 3 s,
  and `f.cost_le` 0.5 s.
- The translation follows the design's own account of the normal form, which is derived by
  partially evaluating a denotation. A typed term of the body, an inductive in Lean outside the
  elaborator, gets two meanings: its erasure, which is the Core term `f.core`, and a typed
  denotation into Lean values in the `Option` monad, whose partial evaluation is the normal form
  `f`. One theorem, proved once by induction on typed terms, says that where the denotation gives a
  result, the Core meaning of the erasure gives its encoding, for every environment in which each
  callee agrees with its own normal form. A call is a node that names the callee's normal form as
  a constant and reads it only through the callee's recorded `g.Agrees`, so the theorem's premises
  are the function's own callees' agreements, as `f.DenoteEq` has them now. `f.denote_eq` is that
  theorem at the function's typed term, with `f.core` equal to the erasure and `f` equal to the
  denotation by `rfl`, which the kernel checks by unfolding the definitions of the translation
  alone. The statements of `f.DenoteEq`, `f.Agrees`, `f.coreSpec` and everything that reads them
  keep their meaning, and `checkSealed` judges the new proofs as it judges the old.
- The denotation is written in continuation-passing style, and a statement after an `if` runs
  once, on the state the `if` leaves, through a bind. Monad laws hold only up to propositional
  equality, so a denotation written directly gives left-nested binds that no `rfl` equates with the
  right-nested normal form, and a continuation copied into both branches doubles the normal form
  with each `if`. The normal form therefore changes shape: after an `if` that assigns, the
  assigned variables are bound once from the `if`'s result, which `vcgen` reads as it reads a
  `do` block. A prototype, `scripts/bench/proto.py`, writes a denotation of straight-line code
  and `if`s over words with normal forms in that shape, and its modules check the equation of
  each `f` with the denotation by a kernel `rfl` in these times per function:

  | body | straight-line | with an `if` every fourth statement |
  |---|---|---|
  | 10 statements | 0.03 s | 0.1 s |
  | 40 statements | 0.15 s | 0.3 s |
  | 160 statements | 0.7 s | 1.3 s |
  | 640 statements | 3.6 s | 9 s |

  The elaborator's own `rfl` timed out on the version with `if`s, because its unifier unfolds
  decidability instances where the kernel does not, so the translation assigns `Eq.refl` and
  leaves the check to the kernel, as `checkSealed` and the declaration do in any case. The theorem
  itself was not built in the prototype, so these times leave out its instantiation, which is one
  application and two such checks.
- The expected gain is that `denote_eq` costs about as much as elaborating the normal form, under
  a second for a function of 40 lines with `if`s and linear in its length, against 4 to 70 s for
  `mp_eval` and failure past about 15 statements or 5 `if`s. Loops reuse `Loop.run` and
  `Loop.eval_agrees`, and effectful calls reuse `Effect.call` and `Effect.call_some`, as nodes of
  the typed term. The risks are these: the values of user structures, enums, arrays, references,
  ghost data, type indices and generic parameters need nodes that carry the Lean projection or
  constructor and the lemma relating it to its Core value, which `deriving Data` would generate;
  the typed denotation computes Lean types from type codes, which `simp` must never be asked to see
  through, so no proof about a program unfolds it; the changed shape of the normal form may break
  the hand proofs of `mp prove` in the examples; and `f.safe` and `f.cost_le` keep their own
  kernel costs of 1 to 3 s a function, which `decide` on the interval analysis causes and which a
  reflective check of the same analysis would cut.
- The translation covers straight-line code over scalars, `()`, arrays of these, structures
  of these with or without ghost data, refinements, at any indices, and enums and `Result`s, with
  reads and assignments of fields and elements and `replace`;
  `if`; `match`; loops over a range with `break`, `continue` and `return`; parameters of such values
  passed by shared or exclusive reference; and calls of functions and externs that take such
  values by value or by reference.
  `Millipede/Translate/Term.lean` defines the typed term, its erasure and its denotation, and
  `Millipede/Translate/Sound.lean` proves `Typed.Exp.agrees` once. `Millipede/Meta/Translate.lean`
  writes a body's typed term and partially evaluates its denotation with `dsimp`. Typed terms also
  cover slices, cursors and the bodies of generic functions, and `mp def` refuses a body that no
  typed term covers.
- An `if` copies what follows it into both branches when nothing follows it in its block or when
  one branch always leaves the block by `return`, `break` or `continue`, since what follows then
  appears once in the normal form. Any other `if` joins: its branches give back the variables they
  assign as a tuple, and the kernel checks `Exp.ok`, that the join names every variable of the
  scope that a branch assigns. A join whose branch may `return` gives back either the value
  returned or the branch's own, with the variables, and what follows tells them apart with
  `Loop.afterIf`, which `vcgen` unfolds; a join without one keeps the shape above. A join inside
  a loop whose branch may `break` or `continue` gives back a `Loop.Leave`, a `return`, `break` or
  `continue`, or the branch's own value, which `Loop.afterLeave` tells apart, and a join whose
  branches may only return keeps `Loop.afterIf`, so the normal forms with it are unchanged. In a
  loop without `return`, `Loop.afterLeave`'s `return` is `throw ()`, which `vcgen` reads, as it
  reads a failed check, where it could not read `none`. A loop of 8 iterations with a joined
  branch that breaks and continues takes 7.2 s, against 11.8 s with `mp_eval`.
- A `match` is a chain of typed terms, one per constructor in the order of their tags, rather
  than a typed term with a list of arms, so that the typed term stays one inductive type and
  `Exp.sound` stays one induction. Each link erases to the Core `match` with dummy arms before its
  tag, and `Exp.ok` checks that the next link matches the same variable at the next tag. The
  link's `Ctor` record, elaborated by `Meta/Translate.lean` for each constructor, holds a Lean
  `match` with an arm for every constructor, and `Ctor.split` says that it takes the link's arm
  exactly when Core does. The denotation runs the rest of the chain on the value rebuilt from the
  other arm, so the inner `match`es reduce and the normal form is one Lean `match`. A `match` joins
  as an `if` does, by the one node `Exp.join` around either, and the hand proof of `Pool8.alloc`
  differs from one about the normal form of `mp_eval` only where that names a value that the
  typed term does not.
- A `requires` clause and an accessor's precondition are a guard, which erases to what it guards,
  since Core runs no code for them, and whose denotation is `if pre then … else throw ()`, as the
  normal form in `do` notation tests a `requires` clause. The test is decided by the instance of
  the predicate's definition unfolded, or classically where there is none, wrapped in `id` at the
  predicate's own type, because the partial evaluation unfolds the instance and `split` matches
  the instance's type against the test.
- A typed term goes on through four continuations, for a `return`, a `break`, a `continue` and
  the end of the term, and each takes the store where the term leaves. A loop carries the
  variables of the scope that its body assigns, as a tuple in the order they are declared, and
  its denotation is `Loop.run` over that tuple, whose iterations end in the steps that the
  continuations of the body give. So the loop case of `Typed.Exp.sound` is `Loop.eval_agrees`
  once, and the kernel checks with `Exp.ok` that the carried variables name every variable of the
  scope that the body assigns. A loop without `return` returns `Empty`, and after a loop with one
  the normal form tests whether it returned with `Loop.after`, which `vcgen` unfolds. The hand
  proof of `isqrt` in `Examples/Basic` holds of either normal form.
- A place is a variable, a field of a place or an element of an array place. A field is a node
  that carries the structure's projection and its update by the constructor, with the evidence
  that Core selects and replaces the field's encoding, and a structure or array built from atoms
  carries the constructor, curried, with the evidence that its encoding is the aggregate of its
  parts'. The evidence holds by evaluation of the instance that `deriving Data` writes, so
  `Eq.refl` is its proof, and the translation checks its type before the kernel does. An element
  is read with `Op.idx` and replaced with `Op.set`, as in the normal form in `do` notation, and an
  assignment to a field rebuilds the variable's value with the constructor.
- A reference parameter is two cells, as Core lays them out: its own cell, whose code `Code.ref`
  has the one Lean value `()` and the Core value of a reference to the target cell, and the
  target cell, below the parameters' cells, which holds the value. A place through the reference
  is `Place.deref`, which names both cells, and the kernel checks by evaluation that the target is
  at the level the reference names. So the store of the denotation holds the target's value as it
  holds any variable's, and a read or an assignment through the reference reads or assigns the
  target cell, as the normal form in `do` notation reads and updates the value. The normal form
  takes the targets' values and gives back the result and the final values of the exclusive
  references, read from the target cells.
- A call passes each argument by value as an atom, or by reference as a place, which Core borrows
  in a `let` next to the call. The typed term covers a call whose places passed by reference have
  atoms for indices, and when there are several, places without elements. `genArgs` binds the
  temporaries of the computed arguments first, left to right, and then the borrows, so no
  argument is computed while a borrow before it is live, and the call's erasure is the `let`s of
  the borrows around the call. An argument computed after a borrow in the source, as in
  `peek (&b) (b.len - 1)`, is therefore computed before it. Core resolves each place after the borrows before it push their cells, and writes the
  final values back in order to the paths it borrowed. A place without elements resolves to the
  same path whatever cells lie above the store, `Place.resolve_static`, so the denotation, which
  writes the places one after another, agrees with Core with no fact of disjointness: two places
  that overlap are written in the same order by both. Places with elements would resolve their
  indices after a callee's write to an earlier place, so `Exp.ok` allows them only alone, and
  `swap (&mut p.cur) (&mut p.max)` in `Tests/Meta` is covered. The denotation passes the places'
  values and writes the final values that the callee gives back to the places passed by exclusive
  reference, and `Exp.keeps` and the joins count the roots of those places as assigned.
- A constructor of several fields carries their values as a store, `Code.fields`, so its fields
  are the variables of that store and a `match` arm binds them as a tuple. A structure with ghost
  data is built by its checked constructor and a field that a proposition mentions is updated by
  it, both `Op.ghost`, so `Shape` and `Field` take their continuation and may fail, and their
  evidence is proved by a tactic that peels one `Op.ghost` for each proposition. A field that no
  proposition mentions is updated by the constructor with the proofs kept, and a refinement is a
  structure of one field. `dsimp` does not enter proofs, so a kept proof would project the
  structure from the store, and the partial evaluation then evaluates the structure under each
  projection that still names a typed term, which leaves the normal forms without one unchanged. A function with ghost data in its signature took 10.8 s in
  `elaborate.sh` for `Tests/GhostA`, against 11.5 s before, when it fell back.
- The normal form that a typed term defines has opaque reducibility hints. The kernel then
  compares a call by its arguments before it unfolds the callee. With the hints a definition
  usually has, it unfolded the callee's normal form first, and a function of five calls of
  10-statement functions took four minutes and failed `checkSealed`.
- The times of `elaborate.sh` for the synthetic modules of `gen.py`, one function over two words
  unless the row says otherwise, and for two modules of the repository, with the translation and
  with `mp_eval`, are these. A module pays about 3 s of them once, for the first
  `checkSealed` of each kind of theorem, which follows the imported proofs it uses.

  | module | translation | `mp_eval` |
  |---|---|---|
  | 10 statements | 5.8 s | 7.3 s |
  | 10 statements, 2 `if`s | 5.5 s | 7.5 s |
  | 20 statements, 5 `if`s | 9.8 s | 60 s, `denote_eq` not proved |
  | 40 statements | 7.8 s | over 400 s |
  | 40 statements, 10 `if`s | 5.8 s | not measured |
  | 160 statements | 20 s | 21 s, `denote_eq` not proved |
  | four functions with calls | 11 s | 18 s |
  | 40 statements, 2 loops of 8 iterations | 9.3 s | 240 s, `denote_eq` not proved |
  | 40 assignments of fields and elements of a nested structure and an array | 15 s | 660 s, `denote_eq` not proved |
  | effects: no `if`, one extern call | 6.4 s | 5.7 s |
  | effects: 2 `if`s in sequence, each calling an extern | 6.5 s | not measured |
  | effects: 5 `if`s in sequence, each calling an extern | 6.8 s | 72 s, `denote_eq` and `safe` not proved |
  | effects: 10 `if`s in sequence, each calling an extern | 7.6 s | 173 s, `denote_eq`, `f.spec` and `safe` not proved |
  | effects: 20 `if`s in sequence, each calling an extern | 9.8 s | not measured |
  | effects: 40 `if`s in sequence, each calling an extern | 16 s | not measured |
  | effects: 5 `if`s, `ensures events.length ≤ 6` | 31 s, `f.spec` not proved | 85 s, `denote_eq` and `safe` not proved |
  | `Examples/Basic`, whose 5 functions all fall back | 28 s | 29 s |
  | `Tests/Meta` | 32 s | 31 s |
  | `Examples/Http`, whose `respond` and `httpStep` take the root by reference | 19.5 s | 56 s |
  | `Tests/MetaIndices`, whose 18 functions over types with indices have typed terms | 26 s | 25 s |
  | `Examples/Basic`, after typed terms cover `match` and `Result` | 17.6 s | 30.2 s |
  | `Tests/MetaJoin`, with a joined `match` | 15.8 s | `twelve.denote_eq` runs out of heartbeats after 126 s |
  | `Tests/GhostA`, after typed terms cover ghost data and refinements | 11.4 s | 11.6 s |
  | `Tests/Ghost`, likewise | 15.4 s | 16.2 s |
  | `Lib/Bump`, whose 5 functions over a structure with ghost data have typed terms | 11.6 s | 11.2 s |
  | `Tests/Meta`, after typed terms cover `swap (&mut p.cur) (&mut p.max)` | 20.6 s | 30.3 s |
  | `Tests/MetaIndices`, likewise | 26.4 s | 25.9 s, two `#guard_msgs` of normal forms differ |
  | `Tests/MetaSlice`, after typed terms cover slices | 33.6 s | 32.1 s, `writeWhileLent.denote_eq` not proved |
  | `Tests/MetaSlice`, after typed terms cover cursors | 28.1 s | 30.6 s, likewise |
  | `Examples/CursorA`, whose 4 functions take a cursor | 21.0 s | 50.8 s |
  | `Tests/Ghost`, after typed terms cover an argument computed after a borrow | 14.4 s | 14.3 s |
  | `Tests/MetaGeneric`, whose 2 callers of an instance have typed terms | 12.7 s | 9.6 s |
  | `Examples/GenericC`, whose `genStep` calls 3 instances | 9.4 s | 9.1 s |
  | `Examples/GenericA`, after typed terms cover generic bodies | 9.4 s | 7.8 s |
  | `Tests/MetaGeneric`, likewise | 12.5 s | 9.8 s |

  For a function of 10 statements after the first of its module, the typed term and its partial
  evaluation take 0.14 s and `denote_eq` 0.3 s, of which the kernel's two checks are most; at 40
  statements they take 0.6 s and 0.9 s. The specification fails on both normal forms for a
  function with two loops in sequence, so the row with loops proves `denote_eq` and not the
  specification.

  The rows of effects declare one extern and one function that calls it; the function alone
  costs about 5 s whatever its body, on either path. The hypotheses of each goal of `f.spec`
  name every join before it, and the world after the `n`-th join appends `n` lists. `simp`
  rewrites neither the facts about joins, which `grind` reads as they are, nor the appends from
  the inside out, which takes `n²` rewrites in each of `n` goals: with both, 20 `if`s took 20 s
  and 40 took 40 s.
- `mp def` proves `f.spec` of a function without effects by handing `vcgen` the rule
  `Spec.bind_ite`, which verifies the statements after an `if` once, under the hypothesis
  `x = some r` that names the result `r` of the `if` `x`, rather than once in each branch. It is
  the translation's join in the form of a triple, and it loses nothing, because the `wp` of an
  `Option` program is a test of its result. Without the rule, `vcgen` copies the rest of the body
  into both branches of every `if`, so the conditions double with each `if` in sequence and
  `grind` runs out of heartbeats on them. `grind` reads the hypothesis with
  `Option.bind_eq_some_iff`, the definitions of the checked operations the body uses, and, for
  each callee `g`, the fact that a result of `g` meets `g.Post`, which `Triple.post_of_eq_some`
  derives from `g.spec` and `g.pre_of_isSome`, so a proof still sees a callee only through its
  contract. The times of `elaborate.sh` for one function over two words of `gen.py`, before and
  after the rule, and the time of the tactic of `f.spec` within them, are these:

  | body | before | after | `f.spec`, after |
  |---|---|---|---|
  | 2 `if`s in sequence | 5.8 s | 5.3 s | 0.17 s |
  | 5 `if`s | 9.7 s, of which `f.spec` 3.4 s | 5.5 s | 0.22 s |
  | 10 `if`s | over 900 s, stopped | 5.8 s | 0.35 s |
  | 20 `if`s | not measured | 6.9 s | 0.48 s |
  | 40 statements without `if`s | 7.6 s, of which `f.spec` 1.2 s | 7.6 s | 1.2 s |

  The examples, the libraries and the tests prove the same theorems as before, in the same time,
  and `Tests/MetaJoin` proves a function of twelve `if`s and one that calls a function in a branch.
  `grind` leaves its proofs in place, because an auxiliary theorem of its proof would state the
  hypothesis, which names the callee, and `checkSealed` refuses a statement about another function.
- A function with effects gets the same rule, and each triple of a call of the world in
  `effectHyps` gives `grind` the fact that the call's result meets its postcondition where its
  precondition holds. A join whose branches call the world gives back the world first, and what
  follows it is `Effect.bindJoin` of the world `w` before it. `vcgen` reads that with
  `Guard.bindJoin_world_tracks`: the branches give back `w` followed by some events, and what follows
  is verified once, from `w ++ events`. So the goals after the join hold the world as appends,
  which `simp` regroups as it does after a call, and not as a component of the join's result,
  for which `grind` would have to find the events itself. The rule keeps only that the branches
  append events, as a loop's invariant does, so a contract that counts the events of joined
  branches, such as `events.length ≤ 6` after 5 `if`s that each may call an extern, is not
  proved. The hypothesis that the arguments are admitted is simplified before `vcgen`, and
  after it only the goals are, so that the calls in the hypotheses of `Spec.bind_ite` keep the
  arguments that the facts of `effectHyps` name. `subst_vars` runs after the hypotheses are
  simplified: before, it took time that doubled with each `if`.
- A specification that does not hold fails at the first condition `grind` cannot prove, which the
  message shows, because the tactic of `f.spec` runs without error recovery and so stops there.
  `f.safe` of a function without an `ensures` clause is not tried from the triple that the
  normal form gives a result, which is then `f.spec` itself. A function of words whose checked
  addition can overflow takes 4.6 s with 5 `if`s and 5.0 s with 10, against 28 s and 83 s
  before, when `grind` tried every condition until `mp.proofHeartbeats` ran out, for `f.spec`
  and again for the triple.

## Effects and traces

- `Millipede/Meta/Effect.lean` and `Millipede/Meta/Trace.lean` are listed in
  `scripts/lib/meta-files.txt`. They are the elaborator's part for trace contracts: the effectful
  normal form's calls and triples, and the temporal library that contracts use. The lead decided
  this, and the hourly audit reviews them.

- An effectful function has a normal form `f ctx world xs`. Its first argument is the context of a
  Core run, `ctx`, and its result has the world after the call as its last component. It makes
  each call of an extern or of an effectful function with `Effect.call`. That is Core's own
  `Ctx.call`, and it reads what the call gives back as Lean values by choice. So the normal form
  calls the meaning the environment gives the callee's symbol. It never calls the callee's normal
  form, and its proofs read the callee only through `g.coreSpec`. Giving the normal form the
  oracle alone would not work, because an environment that meets the callees' specs need not agree
  with their normal forms under the same oracle.
- The Core contract of an effectful function is `Effect.spec`. It quantifies over every tuple of
  Lean arguments whose encodings are the arguments, so a caller needs no injectivity of encodings
  for arguments. For results it needs injectivity (`Effect.Exact`). The automation proves this
  from `Data.Inj`, which scalars, `Unit`, arrays, pairs, results and every structure and enum that
  `deriving Data` covers have.
- The `ensures` clause of an effectful function may name `trace`, the world before the call,
  `events`, the events the call appends, and `width`, the width of a word. An extern call's event
  holds words, and on a 32-bit target a 64-bit argument takes two of them, so a contract about
  an event's words must say which width it means.
- An effectful call is a statement of its own (`let x := g …`), because the normal form updates the
  world after each call. A call nested in an expression is refused with a message. Every program in
  the repository already writes its calls this way.
- The specification of an effectful function, `f.spec`, assumes that the arguments fit the
  signature at the run's width, as every call's arguments do. A caller proves this of the arguments
  of each effectful call, from its own. A `usize` that a root holds is below the word's size only
  because the root's own encoding is admitted.
- An extern call is read in a caller's proof as one event of that extern's name. The answer's
  word gives a result of a word or a byte. `Effect.extern_triple` and `Effect.triple_weaken`
  derive this once per extern, by evaluating Core's extern call at each width. So the goals of
  the caller's proof never hold the bytes of an extern call.
- A loop of an effectful normal form carries the world, last among its variables in `do`
  notation and first in a typed term's normal form, which writes the state of a join or a loop
  that calls the world as `Typed.Carried`. The loop's simulation (`Loop.Frame.worldOf`) reads the
  Core state's world from the carried state.
- An effectful function that is not generic has a normal form, with `ensures True` when it
  states no trace contract. Typed terms cover every function of `Examples/Http.lean`, and the
  module takes 19.5 s, against 56 s with `mp_eval`, of which the `denote_eq` of `respond` alone
  takes 52 s. A caller with a trace contract reads an effectful
  callee only through the callee's `Effect.spec`. So a callee that such a caller needs states
  its own trace contract, even if that contract is only `ensures True`.

## Ghost data

- Ghost data, a structure field whose type is a proposition or the proposition of a refinement
  type, is erased by the elaborator, where DESIGN.md has `lower` erase it. `MTy.struct` lists the
  data fields only, so Core, `lower`, the backend and the correctness theorem never see a
  proposition, and a structure lays out as it would without its ghost fields, as a C structure
  with the same members does.
- A refinement type is an `abbrev` of a Lean `Subtype` and lays out as a structure of one field,
  its value, so it is passed as its value is when that is a word, and `p.val` reads the field.
- The obligation of building a value with ghost data lives in the normal form alone, where the
  checked constructor returns `none` when a proposition fails, and the Core term builds the value
  with no test, as a plain partial operation compiles to the plain instruction. A function that
  builds a bad value may therefore have `f.safe` proved, since its Core term is safe, while
  `f.spec` stays unproved, and no caller's proof can use it, because every proof about a caller
  is about normal forms and a callee's `coreSpec` takes only Lean values of its parameter types.
- Assigning a field that no proposition mentions keeps the proofs, and assigning one that a
  proposition mentions builds the value again through its checked constructor. Checking every
  update would add an obligation that the old value's invariant always discharges.
- `deriving Data` tags each ghost field that mentions a data field `@[grind! .]`, so `grind`
  adds the invariant of a value whenever a goal mentions one of its fields, from any module that
  imports the type, as Lean tags `Subtype.property`. A tag for which `grind` finds no pattern is
  dropped silently, and a proof then names the field itself.
- The proof that a call's arguments fit the callee's Core types unfolds the fields of a structure
  and the elements of an array, and bounds each size with the callee's precondition and the
  invariants of the values passed, by `grind`. Without that, every call that passed a structure
  or a size left `safe` unproved. A size passed with no bound still does, because a Lean size is
  a natural number with no upper bound.
- The `?` form of a construction, a run-time test of a decidable proposition returning a
  `Result`, is not built, because a body writes the test as an `if` whose condition discharges
  the obligation. Validated decoding is not built, and it would read its bytes from a cursor.

- `lower` runs an assignment's right side into a temporary of the place's type, then resolves
  the place and copies the temporary to it, as a C compiler evaluates `a[i] = f()` into a
  temporary first. Core resolves the place after the right side, so the Flat code resolves it at
  the same point and `Lower.Sim.assign_sim` needs no proof that the right side leaves the
  place's index variables and references alone. The cost is one more copy of the value.

## Slices and cursors

- A slice's normal form is a `Slice T`, its list of elements with the ghost bound
  `len ≤ sizeMax`, because Core's semantics passes a slice to a call as the array of its elements,
  so the normal form needs no addresses. The bound is part of the type, so a loop
  over a slice parameter and the arithmetic on its length need no `requires`; every slice is cut
  from an array whose size the program knows, and `Op.sliceArr` tests that size.
- An exclusive slice parameter `s` is an `Arr T s.len` in the body, and its final value has that
  type, so the caller knows the callee gives back as many elements as it lent. The caller writes
  them back with `Op.splice`, whose test of the length the type discharges, as Core's write-back
  of a slice tests it.
- An exclusive slice is not bound by `let`, so a body writes through an exclusive slice only by
  passing it to a call, which writes the callee's final elements back into the array.
- A typed term holds a slice as a `Span`, the positions of its elements in its array, and reads an
  element in the array when the read runs, as Core does, so the normal form agrees with Core even
  for a body that writes the array while a slice of it is live, which the borrow checker refuses.
  A slice parameter's elements are an array in a cell below the parameters', as a reference's
  target is. A callee with an exclusive slice parameter is seen through `Fun.via`, which passes the
  elements at the callee's own types and converts the final value back, so the caller's
  `denote_eq` reads the callee only through its `Agrees`.
- A cursor is a shared slice and a window, two `let` variables in Core and in the normal form, and
  a cursor parameter is the two parameters `c_data : &[T]` and `c : &mut Window`. Core's checks
  refuse an assignment of a slice, so a cursor does not narrow by reassigning a slice. A window is a
  structure of two sizes, so narrowing is an assignment of a value without a reference, and every
  slice a cursor makes is a slice of `c_data`, whose borrow the borrow checker already tracks. The
  calling convention is a pointer, a length and a pointer to the window, which C calls directly.
- A window's type `Window lo₀ hi₀` holds its bounds as ghost data, so a loop that narrows a cursor
  needs no invariant for them. A function that takes a cursor starts from `Window.start c` and
  gives back a `Window c.lo c.hi`, so its declaration states that the window only narrows, by its
  type rather than by an `ensures` that each such function would prove with a loop invariant.
- The window is passed whole, with the positions into the whole slice, rather than a slice of the
  window and positions relative to it, so a call passes the caller's variables as they are and
  the write-back is the callee's final window at the caller's type.
- `c[i]` reads element `i` of the slice of the window, so Core tests `i < c.len` as well as the
  bounds of the window, and the normal form's facts about an index into a slice of a slice are
  stated with `getElem?`, which `simp` reads as an index into the list the slice was cut from.
- A loop `for x in s` over a slice is the loop over an array's elements, bounded by `s.len` at run
  time and by `sizeMax` as its static bound, so its declared cost is a multiple of `sizeMax`.
- A typed term holds a cursor's window in a cell of code `Code.window lo₀ hi₀`: a cursor
  parameter's window enters as `Window.start c`, of the bounds `c.lo` and `c.hi`, and a local
  cursor's lies inside the array its slice views. A call lends the window through `Fun.via`,
  which recasts it to the callee's bounds and the final window back to the caller's with
  `Window.recastK`, a test of the bounds that the normal form's `safe` proves.
- A function that calls an extern takes no exclusive slice or cursor, because the normal form of an
  effectful function's contract puts its results in a tuple whose types cannot name a parameter.

## Bounds

- Cost and stack bounds are loose linear bounds in symbolic inputs and part of the declaration, as
  the owner set out. Cost is rounded up to a power of two. Stack is exact for now.
- A loop bounded by a slice's run-time length still lacks a symbolic limit. `Exp.loop` takes a
  number, and such loops use a large constant. Deferred until the stages that use the limit are
  stable.

## Generic functions

- A function is generic over the section variables its signature names, each declared
  `variable {T : Type}` or `variable {n : Nat}`. Its body is checked once, with each variable as a
  parameter, and its specification is proved once for every value of them, as an ordinary Lean
  statement over implicit variables. A caller's proof cites that specification, which Lean
  instantiates.
- Core's types are not extended. A generic body names type parameter `k` as a row of unit cells
  and size parameter `k` as a number, each at least `2^64`, which no program's sizes reach, and an
  instance replaces them (`Core.Fn.inst`). This keeps every pass and proof over Core as it was,
  since they only ever see instances.
- The declaration of a generic function holds its parameters, its signature and its bounds, and
  not its body. The unit of its module holds the body beside its object, which only a file that
  links sees, and the driver compiles each instance there at the link. An edit of a generic body
  that keeps the declaration therefore rebuilds no importer, unlike an `inline` body. Publishing
  the body in the declaration would make it a second way for a caller's compile to read a body,
  which DECISIONS 16 allows only for `inline`.
- A module's unit lists the instances its functions call. `Driver.withInstances` collects the
  lists of a program's units, removes duplicates, and compiles each instance once from the body
  its owner unit holds, against the owner's declarations and those its module was compiled
  against, which the unit records, as the owner's own compile is. So an instance compiles alike
  whatever other modules the program links and in whatever order. The
  instance's unit goes right after its owner, so it precedes every caller in link order, as the
  linker requires. Its symbol is the generic function's followed by `$` and a key for each
  argument, so duplicates coincide.
- The bounds of a generic function are linear in named quantities: each size parameter, the words
  of each type parameter, and their products, so a loop over `n` of a body that copies a `T` costs
  `n*T.words`. They are computed from the body by the symbolic form of the cost bound, with a
  node's cost taken as linear in the words of the widest type, which holds of x86-64's model. The
  compile of each instance checks its own cost and stack against the declaration at its
  arguments, and the generic declaration's signature against the body's, and refuses it
  otherwise, so the bounds and the signature a caller relies on are checked facts, which
  `Driver.compileInstance_ok` reads back. Checking each instance is cheaper to prove than a
  theorem that the symbolic bound bounds every instance, and costs one comparison per instance.
  Like a module's unit, an instance's unit lists the C functions its compiled body calls and its
  object defines only the instance, so the linker refuses a C call that a Millipede symbol would
  answer.
- `Link.unitBuilt` is about concrete modules only, because a call of an instance has a
  declaration that the module's imports do not hold, so a module that calls one has no
  `UnitBuild`. Bringing generic modules and instance units under the headline is the next
  step of their composition.
- A type parameter stands for a type that is not linear and is passed by value, so the
  convention of a parameter of that type is the same at every instance. A generic function is not
  marked `inline`, and it may call another generic function, at its own parameters too.
- The Core statements of a generic function, `f.coreSpec`, `f.Agrees`, `f.DenoteEq`,
  `f.SafeGoal` and `f.Contract`, hold for every Lean type `T` with an instance of `Data T` and
  every number `n`, and are about the Core term of the instance at `Data.ty T` and `n`. They
  assume what every instance's arguments fit: `Data.ty T` is not passed by reference, every Lean
  value of `T` is a value of `Data.ty T`, and `n` is below `2^32`, as every size of a normal form
  is. So one proof covers every instance, as for the
  specification. The typed term of a generic body takes the types and sizes, each type's `Data`
  and what they fit as parameters, and its normal form takes the types and sizes alone.
- A caller's statements cite a generic callee's statements at the arguments of the instance it
  calls, named after the callee's section variables, under the instance's symbol, so a call of an
  instance is proved exactly as a call of any other function. A caller's typed term calls the
  instance as a callee of its own: the parameters at the instance's arguments, the normal form
  and the `Agrees` applied to them, and the instance's symbol. A generic function's own body has
  a typed term that takes the types, each with its `Data`, the sizes and what an instance's
  arguments fit as parameters. A size stands for its placeholder in numerals, lengths and loop
  bounds, and its bound `n < 2^32` is the evidence of its numerals. The normal form binds the types
  and the sizes as the section variables are bound, and `denote_eq` is `Typed.Exp.agrees` at the
  instance's Core term, which the kernel instantiates with the parameters. `scripts/test-multimodule.sh`
  checks that the Core theorems of the generic functions of `Millipede/Examples/GenericA.lean`
  and of their caller `genInit` are proved.

## Type indices, linearity and units

- An argument of a user type, as in `Door .opened` or `Q ms`, is a type index. The elaborator
  reduces it with every exposed definition unfolded, in the public view, through `reduceIndex`, and
  two types are equal when their indices reduce to the same term. A field's type may not depend
  on an index, so every index has one Core type and `deriving Data` gives one instance for all of
  them. A parameter that a field's type names is a type or size parameter and not an index. An
  index that names a variable is refused, because a function generic over an index would need unit polymorphism,
  which DECISIONS 6 leaves out.
- A type is declared linear by `deriving Linear, Data` in its own module, an instance
  `T.instLinear` of the class `Linear` that the `Data` instance made after it reads. `Linear` must come first, because Lean runs the handlers
  in the order written and the `Data` instance cannot be changed once made; the handler refuses
  the other order with a message. An attribute would have needed a registry outside the list of
  extensions the code audit allows.
- Core has no form that takes a structure apart, so reading a field of a variable whose structure
  is declared linear, or reading a linear field, takes the variable apart in both the elaborator's
  check and `Borrow.linExp`: the variable is used up, each linear field may be read once, and each
  must have been read when the variable's scope ends. `let ⟨a, b⟩ := x` reads every field, binding
  one written `_` to a hidden variable. A field of a linear value is read without using the value
  up only through a reference.
- `let x := replace p e` is the Core term `let x := p; p := e`, which `Borrow.linExp` recognises
  by its shape, so a linear part of a variable or a reference keeps a value. Its indices must be
  variables or numerals, so the translation binds no temporary around the statement.
- The elaborator checks linearity on the typed body as well as the compile checking it on Core,
  so that a refusal names the variable as the source writes it. The two follow the same rules.
- Quantities are the library type `Q u` over `Measure D`, whose Core type is the structure of one
  `UInt64` rather than a bare word, so units use the one mechanism of indices and a derived
  layout. A quantity is one word, passed and returned in one register.
- `Q.conv q` converts to the unit its context expects, multiplying by the exact factor from a
  coarse unit to a fine one, with the usual obligation, or dividing from a fine unit to a coarse
  one, which rounds down. Units of different dimensions, or whose scales do not divide one
  another, are refused, so `KiB` and `kB` do not convert.
- A constructor of several fields has the structure of its fields as its Core payload, and a
  pattern binds each field, which the Core term reads out of the payload.
- A multiplication by a large numeral makes the kernel's check of `mp def`'s proofs slow: `t *
  1000000` with a precondition takes about 40 seconds where `t * 1000` takes under one. The cause
  is not found; the tests use factors of a thousand.

## Effect sets and capabilities

- `Millipede/Meta/Cap.lean` and `Millipede/Meta/Capability.lean` are the elaborator's part for
  effect sets and capability tokens, listed in `scripts/lib/meta-files.txt`.
- A class is a dotted name, and a class covers each class whose name it begins, so `stdio`
  covers `stdio.out`. The index of `Cap c` is a string, `Cap "stdio.out"`, because a string
  literal reduces to itself and a `Name` literal does not reduce to a form the elaborator can
  read reliably.
- An extern that declares no classes has the class of its own name and needs no capability, so
  the programs written before tokens keep working. Only an extern that declares its classes is
  gated.
- A function holds the capabilities it takes as parameters, `Cap c` or `&Cap c`. Tokens are not
  kept in structures, arrays, pairs or enums, or behind `&mut`, and `mp program` grants `init`
  and `step` the tokens they take. Because tokens are erased, a token parameter does not change
  the reactor's signature, so `step` can hold a token that `init` does not.
- Tokens are erased on the typed body, after the linearity check and before the Core term and
  the normal form are built, so the linearity of tokens is checked as for any declared linear
  type and nothing after the elaborator sees a token. A declaration publishes its token
  parameters and token result in `FnDecl.caps` for callers' checks only.
- A function's published effect set is its declared one when it reaches the world, or else the
  union of its callees'. A function that reaches no extern has the empty set whatever it
  declares, because the empty set is what keeps it a pure function with a normal form.
- `Core.Exp.eval_world` is now the instance of `Core.Exp.eval_keeps`, which holds for any
  reflexive and transitive relation of worlds that each call keeps, and
  `Core.Fn.meaning_appendsOnly` is the meaning of an effect set. No theorem per function states
  its effect set yet, because a class names externs across modules, and a statement local to one
  module would need a classification of extern names that its callees' statements share.
- The set of classes a program grants is not written to the ledger yet, because `mp build` does
  not write the ledger.

## Place aliases

- An accessor is written as an `mp def inline` whose result type is a reference, which the
  doc's sketch uses, rather than a command of its own. A second command elaborator for the
  `mp def` syntax, in `Millipede/Meta/Accessor.lean`, takes exactly these and leaves every other
  `mp def` to `elabMpDef`, so `Command.lean` is unchanged. `inline` is required, because the
  accessor's place crosses the module boundary as an inline body does (DECISIONS 16), and
  `effects`, `ensures` and `cost` are refused, because an accessor has no call.
- An accessor is an `inline` function whose published inline body is its place. Its declaration
  record, the `FnDecl` that `declExt` publishes and the module defining `f.sig` owns, holds the
  typed place over the parameters in `accessor?`, rather than a `Core.Place`, because the caller's
  check needs the types of its parts, and no other channel carries it. As with every inline
  function, an edit of an accessor rebuilds its importers, and a caller's proofs see its place as
  they see any inline body substituted at a call. A use substitutes the arguments into the place,
  so an index of the place is a value parameter or a numeral, and a value parameter appears at
  most once, which evaluates each argument once at the use.
- An accessor's precondition is a `require` statement of the typed body, the one new form of
  `St`, which the checker puts before the statement that uses the accessor. The normal form tests
  it with `Op.ghost`, classically, and the Core term leaves it out, so `denote_eq` is unchanged and
  the caller's `spec`, and through it `safe`, carries the obligation. It is an obligation of the
  whole statement, which is conservative for a use inside a branch of an `if` expression. `f.Pre`
  is reducible, so `grind` unfolds it at the caller without the caller listing it.
- The element of a loop over an array names `a[i]` and is read again at each use, as a C pointer
  to the element would be, so the body may name `a` too and sees its own writes through the
  element. The indices of `a` must be numerals or variables bound by `let`, so the element is one
  element throughout an iteration, and the body may not bind the name of `a`'s root again,
  because the normal form names variables by their names. A loop over `a` or `&a` refuses writes
  through the element only. The counter is a hidden variable `__mp_elem<n>`. The loop is the range
  loop of DECISIONS 10 in another spelling, so every loop stays bounded.

## Targets

- The compiler stays under 100,000 lines of code (`scripts/loc.sh`, which counts code as `tokei`
  does, leaving out blanks, comments, the examples and the tests), proofs included, as WORKING.md requires; the
  owner raised it from 50,000 to 75,000 and then to 100,000 and set this way of counting. Proofs
  are factored and lean on automation, and state only the facts a theorem needs: many near-copies
  of lemmas were the failure of the previous implementation. Work that grows the library comes
  with its shrinking: what the targets share goes into the backend layer, and parallel proofs
  written by different agents are merged.
- On a 32-bit target a 64-bit value is passed in two words, as C does, so an extern taking a
  `UInt64` by value is callable at every word width.
- A scalar takes as many words as its bytes fill, which is one or two because no scalar is wider
  than eight bytes and no word narrower than four. Core's event records a two-word scalar as its
  low word and then its high word (`Core.scalarWords`), and the word convention gives it the class
  `ParamClass.wide`, which `callView` reads the same way, so Core, the convention and the
  canonical call environment agree at every width. `lower` refuses the class, because it lowers
  only for 64-bit words, where no scalar is wider than a word; the class makes the convention
  right before a 32-bit target is built, and leaves every 64-bit object as it was.
- The backend's generic layer lives in `Millipede/Backend/` and a target supplies the rest. The
  layer holds the toolchain and target records (`Backend/Toolchain.lean`), the branch pass and
  register allocation over any register file described by a `RegConv` (`Backend.run conv`), the
  frame layout (`Backend.Frame R`), the assembled function (`Backend.AsmOut`) and its placement in
  an object (`Backend.emitModule`). A target gives its registers and convention, its selector,
  encoder and decoder, and its machine, system-call and cost models, as a C compiler's backend
  does.
- The frame layout is shared because x86-64 and AArch64 both keep a 16-byte record of the
  caller's frame pointer and the return address at the top of the frame, with the callee-saved
  registers below it and everything else addressed from the stack pointer. A target whose frame
  differs gives its own layout.
- An object format (`ObjectFormat`, `Object/Format.lean`) is the writer and reader of relocatable
  files, the linker, the writer of executables and the loader model of the system that runs them,
  and `ObjectFormat.Verified` is what each format proves: reading back an object's file gives the
  object in the writer's form, the loader starts a linked image's executable in the state
  `Loader.Loaded.ofImage`, and every state the loader gives places the stack as
  `Loader.StackPlaced` says. ELF is the instance `ObjectFormat.elf`, proved by
  `ObjectFormat.elf_verified`. What the formats share lives outside the instances: little-endian
  fields and string tables with the lemmas that read them back (`Object/Bytes.lean`), the
  placement of an image's segments at file offsets congruent to their addresses
  (`Object/Image.lean`), the linker with its relocation kinds and their fields, and the state a
  loader gives (`Object/Loader.lean`).
- An operating system (`Os`, `Backend/Os.lean`) is what the compiler knows of the system: how a
  system call is made, the entry symbol, and the functions every executable imports from the
  system's libraries. The calls a program may make, their buffers and the calls that end the
  process are the same on every system, by their x86-64 Linux numbers, so a trace means the same
  everywhere. Linux (`Os.linux`) takes every call at the trap instruction. A system with a table
  of service functions has each system call turned into a call of its function by
  `Backend.callServices` before register allocation, so the selector compiles it as any other
  call, and one whose table lacks a number refuses the call. The system's loader model, which
  gives the state the process starts in, belongs to the object format, and the stack it gives is
  `ObjectFormat.stackResidue` above a multiple of 16, which is 8 on x86-64 Windows, which calls the
  entry, and 0 elsewhere.
- An executable that imports functions from shared libraries is linked by `Linker.linkImports`,
  which puts before the program's objects an object of thunks, one per import, each defining the
  import's symbol and jumping through a word of its `.data` section, which the system's loader
  fills with the function's address. The thunks use the relocation kinds every machine has, so
  the linker's proofs cover them. The image lists each import's thunk and word, the loader model
  takes the word's bytes from the background, and the machine model treats a call that reaches a
  thunk as the call of the function it names, which puts the thunk's code and the system's loader
  in the trusted base.
- An object and an image name their machine (`Obj.Machine`), as an ELF file does. The writer puts
  it in the file header and picks the relocation type numbers by it, the reader reads it back, the
  linker refuses an object for another machine than the one it links for, and the loader model
  takes the machine it loads for. The linker's relocation kinds are shared, with `call26` added
  for the AArch64 `bl` and `jal` for the RISC-V `jal ra`, whose fields are the whole instruction
  word, so the linker writes the word rather than merging bits into it.
- Core and every level down to Lin name a system call by its x86-64 Linux number, so a trace
  means the same on every target. The AArch64 selector puts the AArch64 number in `x8`, and the
  AArch64 model records the event under the x86-64 number. A target with other numbers translates
  them the same way. AArch64 and RISC-V Linux share the kernel's generic table, so both use
  `Backend.genericNumber` and the one system-call model `Backend.SyscallAbi.perform`.
- AArch64 Linux (`A64.linuxToolchain`) is the second target. The selector keeps `x16` and `x17`,
  the registers AAPCS64 leaves to code between a call and its callee, as its scratch registers,
  and uses `x30` as a third inside one pattern, since every frame record saves it. `x18`, the
  platform register, is never allocated. A system call keeps in a save slot each register it
  overwrites that is live after it, as on x86-64. Saving every such register without consulting
  liveness gets stuck: the model is stuck on a store of an undefined register, and the convention
  leaves the argument registers undefined at entry and after a call.
- On AArch64 every word of a frame is addressed from `sp` with the scaled 12-bit offset of `ldr`
  and `str`, so a frame larger than 32760 bytes is refused, and `sp` moves in steps of 4080
  bytes, the largest multiple of 16 that `add` and `sub` take. A function longer than the reach
  of `b.cond`, one MiB, is refused by the assembler.
- The AArch64 reactor sets every register to zero before anything reads it, and the AArch64 model
  starts with every register but `sp` undefined and is stuck on a read of an undefined register,
  as the x86-64 model is.
- AArch64 passes the hidden result pointer of a result wider than two words as the first argument
  word in `x0`, as `lower` lays the words out for every target, where AAPCS64 passes it in `x8`.
  Calls between Millipede functions agree, and no AArch64 program calls C yet, since the AArch64
  model has no entries of C functions. This deviation from the C convention is a defect to fix
  before AArch64 calls C.
- AArch64 executables align their segments to 4 KiB pages, as x86-64's do, which a kernel with
  64 KiB pages refuses.
- The pieces of a target that more than one instruction set shares live in `Millipede/Backend/`:
  the form table of a 32-bit encoding and the lemma that finds a word's form
  (`Backend.FormTable.find?_eq`, `Backend/Encoding.lean`), the frame of a target whose save slots
  serve only system calls (`Backend.Frame.layout`), the system-call model, and the bytes of a
  function patched as the linker patches them (`Backend.patchedBytes`). AArch64 and RISC-V use
  them all; x86-64 uses the frame and keeps its own patching of a 32-bit relative field.
- Selection is written once, `Backend.SelKit.select`, and every target gives it a `SelKit`: its
  moves, its frame convention, the code of a binary operation, an address, a load, a store, a
  conditional jump, the setup of a system call, the head of the prologue and the epilogue. The
  moves, calls, system calls, returns, labels and the liveness that says which borrowed registers
  to give back are shared. x86-64 selects through it with the bytes its own selector gave.
- What selection is to achieve is stated once, `Backend.SelTarget.SelectCorrect`, over a target's
  machine model, kit and assembler. A call leaves its return address on the stack, `retBytes`
  bytes of it, or in a link register, and the code of a function sits at an address aligned as the
  machine fetches, which AArch64 and RISC-V need. What a target proves of its model and pieces is
  `SelTarget.Laws` and `SelTarget.Patterns`, and `Backend.select_correct` proves the rest once.
- Selection refuses a function whose frame and parameter words reach `2^63` bytes. Beyond that the
  caller's stack words of the parameters wrap around memory onto the callee's spill slots, which
  the moves of the parameters would write before they read them.
  `Millipede.Tests.RV64` checks the refusal.
- An AArch64 load or store whose address is not in a register brings it into `x16` and builds an
  offset that the scaled field cannot hold in `x17`, then adds the two. Building the offset in
  `x16` overwrote the address. `Millipede.Tests.A64Syscall` runs such a load on the model.
- RISC-V 64 Linux (`RV64.linuxToolchain`, `riscv64-linux`) is the third target: RV64IM without
  compressed instructions, the LP64 integer convention and ELF objects for `EM_RISCV` whose
  `e_flags` are 0, the soft-float ABI. The selector keeps `t5` and `t6` as its scratch registers
  and `t4` for the address of a frame word beyond the signed 12-bit offset of a load or store and
  for moving `sp` by more than 2047 bytes, so no frame is refused for its size. `s0` points at the
  top of the frame record, the caller's `sp` at the call, as the RISC-V frame-pointer chain has
  it, while the record itself sits where `Backend.Frame` puts it on every target. `gp` and `tp`
  are never allocated.
- A RISC-V call is `jal ra` with an `R_RISCV_JAL` relocation, which reaches 1 MiB either way, and
  the linker refuses a call beyond it. The pair `auipc` and `jalr` of `R_RISCV_CALL_PLT` reaches
  further, but it is two instructions under one relocation, and a single `jal` runs as AArch64's
  `bl` does.
- A RISC-V conditional branch reaches 4 KiB. A function shorter than that has single branches,
  and in a longer one every conditional branch is the inverted branch over a `j` to the label, so
  the choice depends only on the function's length and the assembler stays one pass.
- RISC-V `divu` gives all ones and `remu` the dividend for a zero divisor, where Lin gives 0, so
  their patterns multiply the result by `sltu t6, zero, divisor`. A constant takes one `addi`
  when it fits 12 bits, `lui` and `addi` when it fits 32, and otherwise its 11-bit digits shifted
  in with `slli` and `addi`, at most eleven instructions.
- The RISC-V model reads `zero` as 0 and drops writes to it, is stuck on a read of an undefined
  register and on a program counter that is not a multiple of four, and does not check the
  alignment of `sp`, which Linux on RISC-V does not fault on. The RISC-V reactor sets every
  register but `zero` and `sp` to zero first, as the AArch64 one does. The hidden result pointer
  goes in `a0` as the first argument word, which is where the RISC-V convention passes it too.
- `lower` refuses an enum constructor whose tag does not fit in a word, as it refuses a system
  call number that does not, because an enum's encoding holds its tag in one word and Core gives
  no encoding to a larger one, so `Lower.Sim.ctor_sim` would not hold of it otherwise.
- `Lower.Sim.Callees`, what a run's environment does for a term's calls, includes that Flat's
  oracle is Core's, which `Lower.Premises.sameOracle` gives for the whole run, because without it
  a system call's events differ between the two and its simulation, `Lower.Sim.syscall_perform`,
  could not hold.
- `Lower.SyscallAgrees`, the premise that a target's model of a system call agrees with Core's
  view of it, says that the model gives the call no buffer in `SyscallBuffers.outputs`, which only
  a call of C uses. A model that gave one would have its address word dropped from the event and
  its writability checked, so the event and the stuck cases would differ from Core's, and the
  simulation of a system call would fail. `SyscallSpec.linux` gives none. The slices it compares
  are `Lower.sliceSlots`, which the Linux check `SyscallSpec.linuxAgrees` also reads.
- arm64 macOS (`A64.macosToolchain`, `arm64-macos`) reuses the AArch64 backend and reactor with
  Mach-O files (`ObjectFormat.macho`, proved by `ObjectFormat.macho_verified`). macOS has no
  stable system-call interface, so `Os.macos` makes each system call through libSystem as a C
  compiler's output does: `_read`, `_write`, `__exit` for Linux's `exit` and `_exit` for
  `exit_group`, the symbols of C's `read`, `write`, `_exit` and `exit`. Every executable imports
  the four from `/usr/lib/libSystem.B.dylib`, and dyld calls the reactor through `LC_MAIN`.
- A Mach-O executable maps the 4 GiB below its header as `__PAGEZERO`, holds each segment of the
  image in a segment command of its own on 16 KiB pages, the code's segment `__TEXT` also mapping
  the header from the file's start, and places the image's thunks in the section `__stubs` and
  their words in `__got`. The indirect symbol table names the function of each stub and word, and
  bind opcodes of `LC_DYLD_INFO_ONLY` ask dyld to write each word; a position independent image has
  only relative relocations, so nothing is rebased. The loader model maps each segment with
  sections over the span of its sections, finds the imports from the stubs and the indirect
  symbol table, and takes the words of `__got` from the background. `A64.macosStep` is the trusted
  model of libSystem's entry points: at a stub's entry it makes the function's system call with
  the arguments in `x0` to `x5`, leaves `x1` to `x18`, `x30` and the flags undefined as a C
  function may, and returns to `x30`.
- The Mach-O writer spells the names of segments, sections and paths as bytes, since proofs
  cannot compute the bytes of a string, and the reader names each section by its kind, as the
  linker places sections by kind. Mach-O keeps no symbol sizes and keeps the addend of
  `ARM64_RELOC_UNSIGNED` in the word it patches, so `MachO.WellFormed` asks that an `abs64`'s word
  hold its addend and that a `call26` have none; `pc32` has no single arm64 relocation.
- arm64 macOS kills an executable without a code signature, and the writer gives none, so an
  executable must be signed (`codesign -s -`) before it runs; `ld64.lld` signs what it links. No
  macOS machine runs the tests: `scripts/test-macho.sh` checks the files with the LLVM tools and
  links the objects with `ld64.lld`.
- A call of a libSystem function counts as a call of C in `Driver.bounds`, so a program built for
  arm64 macOS that makes a system call has no stack or step bound. Declaring the service functions
  with bounds would give them back.
- x86-64 Windows (`X64.windowsToolchain`, `x86_64-windows`) reuses the x86-64 backend with COFF
  objects and PE32+ executables (`ObjectFormat.pe`, proved by `ObjectFormat.pe_verified`).
  Windows offers file input and output through kernel32 with handles and the Win64 convention, so
  every program links a runtime of three functions, `__mp_read`, `__mp_write` and `__mp_exit`,
  which take System V arguments, find the stream's handle with `GetStdHandle(-10 - fd)` and call
  `ReadFile`, `WriteFile` or `ExitProcess`. `Os.windows` makes Linux's `read`, `write` and `exit`
  through them and refuses `exit_group`. Every executable imports the four functions from
  `KERNEL32.dll`, and Windows calls the entry, so the reactor starts with `sub rsp, 8`.
- Calls between Millipede's functions keep the System V convention on Windows, against the rule
  that every call uses the target's C convention, so only the runtime makes Win64 calls. Calling
  C on Windows needs the Win64 convention in selection, which the work on conventions is to give.
- A PE executable is marked `DYNAMIC_BASE` and `HIGH_ENTROPY_VA` and has no base relocations,
  since an image Millipede links is position independent and holds no absolute address, so
  Windows may map it at any base without patching it. The loader model takes the base as the load
  bias, a multiple of 64 KiB, and wine runs the executables at their preferred base.
- A PE executable reserves and commits the same 1 MiB of stack, so the whole stack is mapped from
  the start and a frame needs no stack probes. The loader model refuses a configuration whose
  stack is larger than the executable commits.
- Each import of a PE executable has an import descriptor of its own, which Windows allows, so
  that every descriptor and lookup table has the same size, and the imports are not grouped by
  library. A function's name is preceded by a zero hint. The import address table is the run of
  the image's words of its imports, which the linker leaves zero, since Windows names each
  function from the lookup table before it writes the word.
- Windows knows nothing of the thunks through which a program calls an imported function, so the
  loader model takes the thunk of the import whose word is `n` bytes into the import address table
  to be the code `n` bytes into the first section, as Millipede's linker places them, which puts
  that placement in the trusted model. The loader model maps every section but the one that holds
  the import directory, which only the loader reads.
- `X64.windowsStep` is the trusted model of kernel32's entry points. `GetStdHandle` gives the
  handle of a standard stream, which `LoadConfig.stdHandles` gives and the loader copies into the
  state, so a theorem holds for every choice of handles, and the loader refuses handles that are
  not three distinct ones. `ReadFile` and `WriteFile` make Linux's `read` and `write` on the
  stream whose handle they take, with the event a Linux trace records, and store a 32-bit count,
  and `ExitProcess` makes `exit`. A call leaves `rcx`, `rdx` and `r8` to `r11`, the flags and the
  32 bytes of shadow space undefined. The count of a read or write takes 32 bits, so a run matches
  its source only while every read and write asks for fewer than `2^32` bytes, which is a world
  assumption of every program built for Windows.
- The runtime's functions are trusted code until `X64.RuntimeCall.Statement` is proved. A call of
  the runtime counts as a call of C in `Driver.bounds`, as a call of libSystem does on macOS.
  `scripts/test-pe.sh` runs the executables Millipede and `lld-link` give under wine.
- A reference bound with `let r := &mut p` (or `&p`, or with `let mut`) is a place alias, as an
  accessor is, and is not a variable. `checkBlock` in `Check.lean` (`refAlias?`) binds `r` as a
  `VarInfo` whose `alias?` is the borrowed place and emits no statement, so `r` as an argument is
  `&mut p`, and `r := v` and `r.f := v` write `p`, in the Core term and the normal form alike.
  Refused: a write through a shared alias, a place with an index that is a variable assigned in
  the function, and `r` returned, since it is typed as the value of `p`. Reassigning `r` to
  another reference is a type error for the same reason. A use of `p` while `r` is live acts on the same place, with no borrow conflict
  reported between them. `Millipede/Tests/MetaRefLet.lean` proves the cases.

## Targets of the surface build

`mp unit` compiles a module once per target that `set_option mp.targets "…"` lists, x86-64 Linux
alone by default, and publishes one unit per target, keyed by module and target name. An importer
compiles against the declarations of the same target's unit, because costs and stack bounds differ
by target. `mp build p "path" target "T"` links the units of target `T` with `T`'s toolchain, and
refuses a module whose unit lacks `T`, so a unit is never linked with another target's. The
default path is unchanged: its unit is keyed by the module's name alone, and `M.interface` is the
first listed target's. Compiling once per target at `mp unit`, not at the link, keeps the link a
reading of published units, as the modularity rule requires, and costs nothing for a module that
lists one target. `scripts/test-examples.sh` builds `generic` for the four other targets, runs the
Linux ones under qemu against the x86-64 run, and checks the Mach-O and PE files with `file`.

## The build of one module

`Link.unitBuilt` proves that the compile of a module gives its functions built as the theorem of
one module takes them, and it replaced the claim `Link.Pending.UnitBuilt.Statement`. Its setting,
`Link.UnitSetting`, assumes two facts the claim did not: the module's functions have distinct
names, and its unit calls no C. Both are what the link gives, by `StepsLinked.distinct` and
`Steps.noC`. Without the first, `Driver.compiledFn` finds a second function of the same name at
the first one's term. Without the second, a call of C adds the stack the placement gives the C
symbol to what the code needs, while the declaration leaves it out.

Three checks of the compile carry facts that would otherwise need a proof about every case of
`lower`, and each costs one pass over a list. `Driver.checkCodeCalls` refuses code that calls a
function its Core term does not call, other than the functions through which a system takes
system calls. `Driver.checkPublishedCalls` refuses a body an import publishes that calls a
function no import declares; the inliner can leave a call of such a body in place, and the
function's theorem still assumes the body's callees realise their declarations.
`Driver.checkDataAlign` refuses a data block whose alignment does not divide 16, which the frame
gives it. No example is refused by them.

`Inline.Premises` asks of each `inline` function a body calls that it passes the checks with the
signatures of its own calls, rather than with those of the function it is inlined into, because a
body an import publishes is checked against the signatures of its own module.
`Inline.statement_of_call` is unchanged, since `Inline.Call.Statement` holds for every list of
signatures.

## The inliner's proof

`Inline.Call.Statement` asks of the inlined function, as of its callees, that it give back no
reference when passed none. Its substitute runs the body higher in the store, so a result or final
value that held a reference into the callee's frame would come back moved. `Inline.Premises`
already asks this of every symbol the function inlined into calls, so `Inline.statement` assumes
nothing new. To make the proof follow the substitute's bindings by type alone, `Inline.bindCopies`
and `Inline.writeBacks` take the reference parameters' types, and `Inline.refArgs` pairs types
with any list; the substitutes are unchanged.

## Where the link and the loader place code

`Link.programBuilt` proves that the link and the loader give every run what `Link.ProgramBuilt`
lists, and it replaced the claim `Link.Pending.Built.Statement`, which `PassClaims` no longer
holds. Its premises are the headline's assumptions of the run and the program's compiles, and it
follows each function of a unit's object, which `Backend.placeObject_fn` describes, through the
link and the loader to its symbol's address, so no premise of it is about Core terms.

The program's code is every part of each segment of code the image holds, rather than one piece
per symbol, so that `CodeIn` follows from the loader's mappings alone and each function's bytes
are one of the parts. A part that no function begins also lies in executable memory that nothing
writes, so the list claims nothing false.

`ProgramBuilt` asks that the stacks of `init` and `step` fit the loader's stack region
unconditionally, but the headline assumes this only of a stack bound, which `linkUnits` gives only
when both declarations bound their stacks. A declaration is unbounded when its function reaches a
call of C, and a program the headline covers calls no C, by `Steps.noC`, but proving that its
declarations are then bounded would mean following `Driver.bounds` through every compile.
`linkUnits` instead refuses `init` and `step` without bounded stacks when no unit calls C and the
system takes no service calls, as on Linux, where a program makes its system calls itself. No
example is refused, and `Tests/LinkChecks.lean` checks the message. A program that calls C, such
as `multi` of `scripts/test-multimodule.sh`, is still linked without a stack bound, and so is
every program on macOS and Windows, whose system library makes a program that makes a system call
unbounded; no headline covers these.

## Checked functions give values of their types

`TypeSound.fn_fits` and `TypeSound.fn_refFree` prove what the claim `Link.Pending.Typed.Statement`
said, and it is gone from `PassClaims`. The claim spoke of representable results, which are about
the words and spans of a call, so a callee's fact could not be used inside a Core run. A symbol now
publishes `TypeSound.MeaningFits` instead: passed values that fit its parameters, it gives back a
result and final values that fit their types, where a value fits a type when it encodes at it.
`MeaningFits.representable` turns this into the representable results the canonical environment
asks, because a call that represents its arguments passes values that fit and an encoding has its
type's size. Each function's proof takes only its own checks and these facts of its callees.

Two checks were added where they were cheaper than a proof: `Check.typeOf` refuses the length of an
array and an enum constructor's tag when they do not fit a word, since such a value does not encode.
No example is refused.

A `borrow2` of places that hold references is accepted by the checks but its value cannot be kept
by a `let`, so the typing invariant asks a term's value to be of its type only when the type passes
`Check.localTyOk`, which is all a `let` or a function's result needs.

## The headline for programs that call C (N2)

`Headline.CStatement` is proved for x86-64 by `Compose.x64_cheadline`. One proof serves both
headlines: `Compose.link_run` gives the four properties for one run, `HeadlineRun`, which carries
its C units and the entries its machine holds, from `HeadlineRun.CLinked`, what the chain needs of
that machine. `Headline.Statement` is the run with no C, whose `CLinked` comes from the target's
`Facts`, and `Headline.CStatement` the run with the table's entries, whose `CLinked` comes from the
table's hypotheses and `LinkTarget.CFacts`. `CLinked` is per run rather than a second set of
target-wide facts so that AArch64 and RISC-V, which have no proof of their call of C yet, keep
their headline without one.

The statement as first written was false, and was fixed rather than proved under weaker terms:

- It took any table of addresses. It now takes the build's, `Build.cAddress`, and `Tests/CLink.lean`
  shows a table one byte off giving a different trace.
- It asked only that the stack region hold the stack bound, and a program that calls C has none, so
  a tiny stack region met it. Both headlines now ask that the stack region hold
  `Build.codeStack`, the reactor's frame and the larger declared stack of `init` and `step`, which
  is the stack bound whenever there is one. A C function is charged `Driver.cStack`, the return
  address, since the model's call of it is one step.
- It allowed two entries at one address, two symbols or one symbol at two signatures, which a
  lookup by address cannot tell apart. `cEntries` now refuses such a table.

`CAssumptions` also asks that the C units declare no Millipede function, which the stand-in for the
system linker meets. `linkUnits` still refuses `init` and `step` without bounded stacks when no unit
calls C. The proof no longer needs that refusal, but it keeps a stack bound for every program
without C, so the headline's stack property is not vacuous for them.

C functions at given addresses. `Linker.LinkOptions.cSymbols` replaces `externs`, a list of names
that nothing filled. It gives each C function that no object defines with its address, and the
resolution starts from these as exports. An import of one then resolves to its address, an object
that defines one is refused as a second definition, and `resolve_find` holds unchanged.
`linkUnits` takes the list, defaulting to none. It accepts a C import that an object defines or that
is given an address, and it refuses a symbol a unit declares at the address of a C function a unit
calls. `Build.cAddress_apart` proves from that check what the hypothesis `CApart` assumed, so the
hypothesis is gone from `Headline.CStatement`. The address is in the image's addresses, and the
load bias moves it with the image, as when the system linker places C code in the same image.

`cUnits` stays in the statement. `mp build … c [objects]` links C objects as units, and
`scripts/test-examples.sh` builds three examples so. Dropping `cUnits` would leave those programs
outside the theorem, which would weaken it. The statement takes both: C objects and C functions at
addresses.

## Event budgets

- A budget counts the events of one class, and an event is of class `c` when its extern lists
  `c`. The classes an extern lists are those it declares and each class they begin with, so a
  budget of `stdio` counts the events of `stdio.out` and `stdio.in`, as a token of `stdio` covers
  both. An extern that declares no class lists only its own name, so a namespace is never a
  class.
- The budgets live in `FnDecl.budgets?`, which only the elaborator reads. The link needs no field
  of `Core.Decl`, because the bound per reactor step is the larger of the budgets of `init` and
  `step` and `Link.Headline.events_within` takes the budgets of every symbol as a function. The
  compile reads nothing of them, since an event is the same in Core and on the machine.
- A function publishes its declared budget for each class it declares and its inferred budget for
  every other class with an event, and a class it does not name has none. So a caller that reads
  a callee's budgets by lookup reads zero exactly where the callee has no event, and
  `Events.Scope.weight_of_not_mem` proves that a class neither the externs nor the callees name
  weighs nothing.
- A generic function that reaches the world publishes no budget, and its callers publish none and
  refuse an `events` clause, because the body of its instance is not checked against a budget yet.
- The program-level theorem assumes `Link.Checked`, that each function of each module passes its
  check against one classification of externs and one budget per symbol, as the headline theorem
  assumes `SourceObligations` of each function. `mp def` proves each function's check as
  `f.events_le`. The elaborator does not yet refuse two declarations of one extern with different
  classes, which would leave no single classification, so such a program is outside the theorem.
- `Exp.iterate_le` bounds what a loop adds to any measure of a state, and the step bound and the
  event bound both instantiate it.

## One spelling of each machine fact

Each target states its facts about the machine once, in the generic spelling of
`Backend.SelTarget` and `LinkTarget`, and keeps no twin in its own spelling.

- `Backend.SelTarget.OneStep` speaks only of plain instructions, which every machine runs in one
  step. RISC-V takes a long branch in two steps, so it could not give the old statement of every
  step of `stepCode`. Now all three targets give `OneStep` and get `RunsIn.machine_le` from it.
- The x86-64 reactor is proved over `ReactorCode`, like AArch64's and RISC-V's. Its prologue runs
  through `RunsIn`, and its calls through `ReactorCode.call_enters`. `ReactorCode.stackFits` takes
  the fact that the frame holds the root, so each target proves only that fact.
- `X64.select_correct` is `Backend.select_correct` for `X64.target`, with no x86-64 spelling of
  the statement between. The linker's proofs already read the generic one. The tests check the
  generic premises.
## Labels and constant time

Labels follow the index-and-erase pattern of units and capabilities. `Labeled ℓ T` of
`Millipede/Meta/Labeled.lean` is an abbreviation of `T`, so `mtyOfExpr` erases it and the type
checker never compares labels. A label needs an order rather than equality, and putting it in
`MTy` would have made every comparison of types decide flows. `checkLabels` of
`Millipede/Meta/Label.lean` reads the labels from the binders' syntax, walks the typed body once
after the linearity check, and publishes the labels of the parameters and the result in
`FnDecl.labels`. An importer's calls are checked against that side table, and nothing after the
check sees a label.

A lattice is a Lean type with an instance of `LabelLattice`, which gives a decidable order, a join,
the least label, whether the labels are of integrity, and the class of capability a release needs.
The labels of one function come from one lattice, and a function with labels from two is refused.
The library gives `Secrecy`, with `Secret` and `Public`, and `Trust` for integrity.

A label written on a parameter, the result or a `let` is fixed. The label of any other variable is
inferred as the join of everything assigned to it under the program counter of the assignment, so
`let mut acc := 0` takes a secret label when a secret is folded into it. A label on a type
ascription is refused, because an ascription is not a binder and its label would be lost. A loop's
body is walked again until no label changes, at most 64 times.

A `return`, `break` or `continue` under a secret program counter raises the label of everything
after it, since whether the later code runs shows the condition. A call of a function that reaches
the world is refused under a secret program counter, since the event of the call shows that it was
made. A reference parameter has the label of its target, and a slice's length is public, because
the language has no way to write a label on it.

`declassify` lowers a secrecy label to the least label and `endorse` lowers an integrity label.
Each refuses the other kind of lattice. When the lattice names a class of capability, the release
takes a token of that class first, which `labelCall?` checks as a borrow. Both are kept as calls of
their constants until the check, which reads and removes them.

Label polymorphism came later and is described in "Labels II" at the end of this file.

Constant-time mode is an option, `set_option mp.constantTime true`, and it is recorded in
`FnDecl.labels`. It refuses a secret branch condition, loop bound, `match` scrutinee, array index,
slice bound and operand of `&&` or `||`. It also refuses a secret operand of an operation in
`ctVariableLatency`, and a secret argument of a function that was not checked in the mode. An
extern's labels are trusted, as its contract is. The list of variable-latency operations belongs
to the target, `Toolchain.variableLatency`, but the elaborator does not know the target, so it
refuses the union of the targets' lists. A test checks that every target's list is in it.

Noninterference is proved over Core for the label check that "Labels II" describes. The
constant-time half has no statement. `Tests/MetaLabels.lean` instead runs Core's semantics on
pairs of secrets and compares step counts, and the machine model is not run.

## Calls of C through a hidden result pointer on the fixed-width targets

AAPCS64 passes the hidden result pointer in `x8` and the RISC-V convention passes it as the first
word, and neither gives it back, where Millipede's word convention passes it first and gives it
back. A target's kit names, in `hidden`, the registers such a C function takes its words from, and
selection moves the words there and calls. The pattern copies no result, and it refuses a
destination live after the call, which holds for every call `lower` makes, since the caller reads
the result from its own frame. The pointer need not be kept across the call for that reason.

Selection cannot tell such a call from Lin, and on AArch64 the two conventions place the words in
different registers, so each Lin function lists, in `cHidden`, the C functions it calls at such a
signature. `lower` fills the list from the `extern c` calls of the body, and Linearize and the
backend keep it. The list is per function and not per call, because one symbol has one signature.

Selection's proof then needs the list to match the machine: a listed symbol is at an entry whose
result goes through a hidden pointer, and an unlisted symbol is not. This is the field `hiddenAt` of
`CalleesRealise` and `CalleesWithin`, which take the list as a parameter. `FnBuild.calleesWithin`
proves it from the C functions the body calls and from the functions it calls realising their
declarations, since a symbol a body calls as a function could otherwise be such a C entry. For that
reason `FnBuild.coreWithin`, which replaced the claim `Pending.Cost.Statement`, takes the latter
as a premise.

A call of an imported function at such a signature keeps the word convention, because the callee
is taken to be Millipede code. x86-64 needs no change, because the SysV convention passes the
pointer first and returns it in `rax`, as the word convention does.
## Relation-preserving places

A guard belongs to a type, not to a field. `mp guard` declares an instance of `Guarded T` of
`Millipede/Meta/Guard.lean`, a reflexive and transitive relation, and the elaborator finds it by
instance search, as it finds `Data`. A structure is guarded field by field: a guarded field by its
own relation and a field listed after `frozen` by equality. An array of a guarded type relates its
elements one by one. A field's guard is therefore the guard of the field's type, and two fields of
one type cannot carry two relations. This keeps the guard out of `MTy`, which every comparison of
types reads, and it costs nothing in the examples, where each guarded field has a type of its own.

The checks apply only to lent places, those a function reaches through an `&mut` parameter. A
function's own locals are built freely, because a value reaches a lent place only through a write
that `guardedAssign?` or `scanGuarded` of `Millipede/Meta/Relation.lean` sees, and those refuse a
write inside a type with operations and a whole write of a place that holds guarded data. A lent
place that holds guarded data is lent on only to an operation of its guard, to a function that
publishes `keeps` for it, or to one that writes a frozen field.

`f.keeps` is proved, not assumed. It is stated of the normal form, so it needs no change to Core
or to the compile, and `checkSealed` accepts it as a contract statement. Its proof is one run of
`vcgen` over a partial-correctness triple, whose exception postcondition is `True`, so it needs no
precondition and no callee's contract beyond the callee's own `keeps`. Every loop takes the
invariant `Tracks.holds`, which a class computes from the carried state's type, and every `if`
followed by more statements is read with `Guard.bind_ite_tracks`, which carries the same
proposition across the join. The proof is therefore linear in the number of `if`s in sequence, as
the proof of `f.spec` is. `Spec.bind_ite`, which `f.spec` uses, left the facts about a join's
result to `grind`, which hit its limit on the server's step. `Tracks` relates every carried value
of a lent place's type to that place, so a function that carries a local of the same type as a
lent place through a loop or a join has an unprovable invariant and publishes no `keeps`. A
function that reaches the world or is generic publishes none either, since neither has a normal
form of the shape the proof reads, and a caller that lends a guarded place to one is refused.

An enum's transition relation is checked by the normal form. The assignment `p := e` to a place
of such an enum becomes `let old := p; let new := e; require Step old new; p := new`, so the
obligation is one of `f.spec`, and `grind` decides it in the arm of a `match` that fixed the old
value. A write-once cell is an enum whose first constructor has no payload, and `mp guard T once`
declares the transition relation `T.Fill` from that constructor to any value. There is no generic
`Once T`, because a guard is an instance per type and a generic Millipede structure would need one
instance per instantiation.

A frozen field may be written by any function, and the write is published as
`FnDecl.writesFrozen`, which a caller inherits from a callee as it inherits an effect. `mp program`
refuses a `step` that writes a frozen field, and when the root is guarded it publishes
`p.StepKeeps` and proves it as `p.step_keeps` from `step.keeps`. `Steps.recall` carries a
predicate that the relation keeps from one step to every later one.

Permutation-only slices are not built. A slice's final value is typed by the parameter's own
value, which the guard's instance search does not reach, so `&perm` would need its own path through
the checks of slices. Sticky failure belongs to the write cursors, and its flag could be a guard
with operations, as `Budget` is.

A call that lends an element of an array and another place at once is not covered by a typed term
yet, so `serverStep` charges the work budget before it lends the connection. The admission of a
callee's arguments now splits a structure's fields of an enum type, as it split an argument of an
enum type, which `handle` needed.
## Failure atomicity (F6)

`mp def atomic f …` marks a function whose `err` leaves each exclusive parameter as it was. The
word follows `def` and `inline`, so it reads as a property of the definition, as `inline` does.
`FnDecl.atomic` publishes the mark, so a caller in another module reads it from the registry.

The check in `Meta/Atomic.lean` is a dataflow pass over the typed body. Its state is the latest
write that may have happened and the pending results of atomic calls, which become writes on their
`ok` path. At a loop's head it iterates to a fixpoint, since a write in one iteration precedes an
`err` in the next. The check is a filter and a source of hints, and the proof is the evidence: it
refuses with the write and the `err` it names, and it gives `vcgen` one invariant per loop, which
says that the carried exclusive parameters are unchanged while no write has happened. A wrong
check therefore leaves `f.atomic` unproved rather than proving something false, and the seeded bug
of `Tests/MetaAtomic.lean` shows it.

The clause `∀ e, result = err e → p' = p ∧ …` is conjoined into `f.Post`, so a caller's `vcgen`
sees it with no new lemma. It is also stated alone as `f.atomic`, proved first, and `f.spec` is
proved from the `ensures` clause and `f.atomic` by `Atomic.post_and`, so neither the automation nor
the user proves the clause twice. `f.atomic` is a contract theorem that `contractStatement`
regenerates, so the checks of sealed theorems accept it. `Atomic.keeps` turns the clause into the
step that an invariant needs, given the `ok` path alone, as `SessionServer.handle_keeps` uses it.

An atomic function returns a `Result`, has an exclusive parameter, is neither generic nor
effectful, and takes no exclusive slice or cursor. A slice's final value is not of its parameter's
type, and the other cases would need their own invariants; each is refused with its reason. There
is no `mp prove` for `f.atomic`: when the automation fails, the theorem is unproved and `mp prove`
proves the whole postcondition.

`Proofs.loopWorlds` counted only the last loop of a block, because a `return` in a `match` arm left
the fold's step. It now counts every loop, so functions with a loop followed by another loop or an
`if` with a loop prove automatically. It still skips loops inside a `match` arm, which the atomic
check's hints include.
## Extern contracts, trace invariants and monitors

- An extern's contract is an assumption about the world, and the proofs never take it as a fact
  about every oracle. The theorems of the compiler hold for every oracle, so `mp extern ... ensures
  Q` defines `f.Assumption`, the predicate that an event of `f` answers as `Q` says
  (`Effect.Answers`), and the extern's triple gives `Q` of a result only where the call's event
  meets it. A caller states the assumption over its own events, as `Trace.Always f.Assumption
  events → ...`. The trace corollary assumes that the oracle meets every assumption of the program
  (`Link.OracleMeets`), and the ledger lists each contract, as DECISIONS 37 asks of every assumption
  stronger than the weakest model of the world. A contract stated unconditionally in a function's
  postcondition would make every theorem about the program false of some oracle.
- A contract reads the result as a number, and the result of an extern with a contract is a word, a
  byte or `Unit`, which read the same at every width. A `usize` result would need the contract to
  say which width it means, as the contract of an event's words does, and no example needs it.
- `p.Assumed` is the conjunction of the assumptions of every extern with a contract that the
  program's module sees, not only of those its functions call. An extra assumption is about the
  events of an extern the program never calls, so it only strengthens the hypothesis on the oracle,
  and gathering the externs a program reaches would need a walk over its units.
- `mp build` writes the ledger beside the executable, at `path.ledger`, from `Build.ledger`, which
  `Tests/E2EMain.lean` uses as well. Before this round only the end-to-end test wrote a ledger. The
  ledger it writes names no theorem, since `mp build` checks no proof of the headline.
- The trace invariant of `mp program` is stated over the Lean root and the trace, and its
  obligations, `p.TraceObligations`, over the contracts `init.Post` and `step.Post`, so the program
  proves it as ordinary Lean with no Core term in sight. `Link.TraceObligations.ofReactor` reads it
  over Core values. Both `init` and `step` must be effectful, since a pure function has no trace
  contract; a reactor that makes no extern call has the empty trace and needs no invariant over it.
  The clause `trace T` comes before `invariant I`, so that a program without it is written as
  before.
- A protocol is a deterministic `Trace.Monitor` whose acceptance is closed under prefixes, which
  replaces session types: a program is one participant, and its side of a protocol is the sequence
  of its events. The monitor's state is a function of the root, `Monitor.Conforms m view`, rather
  than a field of it, so it costs nothing at run time without ghost data, whose fields are only
  propositions today. A protocol whose state the root does not determine would keep it in a field.
- The automation of `mp def` does not compute a monitor over the events of a body: `grind` reaches
  its limits on the instances a run over five or six events needs. So the line server's contracts
  state the shape of each step's events, their names, number and the answer of the read, which the
  automation proves, and `lineServer_traceObligations` runs the monitor over those shapes with
  `simp`. The automation now also gives `grind` the postcondition of an extern with a contract.
- The past-time operators `Previously`, `Since` and `Historically` are in `Meta/Trace.lean` with
  their rules for one more event. They cost about 40 lines, and a monitor states the same protocols
  more directly, so the line server uses a monitor.

## Declared costs from the code

- The loops that copy or zero an aggregate wider than 64 bytes charge one unit of cost for each
  word, so every cycle of a function's code charges cost and `Lin.tickSpan` exists for every
  function `lower` accepts. The compile refuses a function without it.
- `Lower.statement` bounds a run's cost by `Lower.tickBound`, `(work + 1) * (stepBound + 2)`, with
  `work` the words of all the function's copy and zero loops, `Flat.Fn.work`. The sum over the
  whole function is cruder than the most a node copies, but it needs no argument about which
  types a node copies, because the lowering counts it.
- A function's declared cost is `costFactor * 2 * length` and what its callees may cost, with
  `costFactor` one more than the Lin steps `tickBound` units of cost allow. The section on
  additive declared costs says how the callees are counted.
- `checkCodeLength` keeps its check against the cost model, because a generic declaration
  estimates the length of its instances' code by that model.
- `Link.Pending.Cost.Statement` and `PassClaims` are gone rather than kept as proved statements.
  The claim assumed of the callees only that each realises its declaration or is a C function,
  while the proof needs what `FnBuild.realises` already has, that the functions its body calls
  realise their declarations, so `FnBuild.coreWithin` takes those hypotheses and concludes what the
  claim did.
## Layout descriptions (F3)

Byte-order fields, bitfields, flag sets and tables computed from a specification are built, each
as `PROOF_SHAPED_TYPES.md` describes it, with the departures below.

- A byte-order field is a structure `Bytes2 order`, `Bytes4 order` or `Bytes8 order` of `Arr UInt8
  w`, whose order is a type index, and `BE2` to `LE8` abbreviate the six types. `Lib/Bytes.lean`
  defines them with `decodeBE`, `encodeBE` and their little-endian forms, and proves the round
  trip `decodeBE_encodeBE` once for every width.
- A field is read with `BE2.get x` and made with `BE2.of v`, rather than `x.get` and `x.set v`. The
  language has no dot-call, and a field is a value of two to eight bytes, so a write replaces the
  whole field, as `h.totalLen := BE2.of v`, and needs no old value. `of` requires `v < 2^16` or `v <
  2^32`, and the field of eight bytes requires nothing. The getters of two and four bytes also
  ensure that the result is below `2^16` or `2^32`, which a caller that adds fields needs and would
  otherwise prove from `decodeBE_lt`.
- The three commands are `mp bitfield`, `mp flags` and `mp table`, with the prefix of every
  command of the language.
- A bitfield is a `UInt8` or a `UInt64`, since the language has no words of 16 or 32 bits, and its
  fields cover the word exactly, from the most significant bit down. Reserved bits are a named
  field, so a declaration states the whole layout and a field that does not fit is refused. Each
  field `f` of `T` is the model `T.f x : Nat`, `bitsAt` of the word, a getter `T.getF` that returns
  a `UInt64`, since contracts read words as numbers, and a setter `T.setF` that takes one, requires
  that it fits and ensures that `f` reads it back and every other field reads as before.
- The generated proofs cite lemmas proved once in `Meta/Bits.lean`: `toNat_getField`,
  `toNat_setField`, `bitsAt_setField_same` and `bitsAt_setField_other`. Each declaration proves by
  `decide` only that a setter's mask clears its field, `ClearMask` over at most 64 bits, and the
  numeral facts of the offsets. Neither `bv_decide` nor `native_decide` is used.
- `Flags E` and the lemmas of its model are in `Meta/Bits.lean`, beside the bitfield lemmas, and
  not in the library, because `mp flags` generates code that names them and the modules of the
  library are not precompiled. `mp flags S : E` derives `FlagEnum E` from the constructors' order,
  which needs `E` to derive `DecidableEq`, and generates `S.single`, `S.insert`, `S.erase`,
  `S.contains`, `S.union` and `S.inter` for that enum, because a function generic over a type index
  is refused. A constructor's mask is a literal in a `match`. There is no `S.empty`: a function
  without parameters cannot be called, and the empty set is the literal `⟨0⟩`.
- `mp table t : Arr T N := spec` defines `t`, the theorem `t.get : t[i] = f i` when `spec` is
  `Arr.ofFn f`, and the function `t.make ()` that returns the literal array, since Core has no
  read-only data. A program makes the table once and passes it by reference, and a function that
  reads it requires `tab = t`. The command computes the entries with the kernel's `whnf`, and
  `t.make` is proved by `rfl`, so the specification must reduce in the kernel: `crcStep` iterates
  with `Nat.repeat`, since a loop over `[0:8]` is well-founded recursion, which does not. Entries
  are `UInt8` or `UInt64`, and a table has from 1 to 65536 of them.
- A table indexed by an enum, `Table E T`, is not built. An enum has no operation that gives its
  tag, the example needs none, and a flag set covers the enums that index bits.
- An array of at least 256 elements accepts an index of type `UInt8`, which the check of
  `Meta/Check.lean` converts to a size, and any other index is a size as before. The bound is still
  an obligation of `vcgen`, which the automation of `mp def` proves from the index's type and a
  proof by hand from `UInt8.toNat_lt`.
- The option `mp.autoProve`, true by default, can be set false for one `mp def`, which then leaves
  its specification to the `mp prove` that follows without trying the automation or warning.
  Every function that the three commands generate uses it, as do the functions of
  `Lib/Bytes.lean` and the sums of the examples, where a failing `grind` costs seconds and its
  diagnostics hide the goal.
- The modules of `Millipede.Tests` are precompiled, and one that imports a module of the library
  or of the examples fails with an environment extension used twice. So `Tests/MetaLayout.lean`
  tests the commands alone, and the examples hold the refusal of a little-endian field where a
  big-endian one is expected and the check value of the CRC.
## Generic structures and generic calls

- A parameter of a structure or enum that the type of a data field names is a type parameter, of
  type `Type`, or a size parameter, of type `Nat`, and every other parameter is a type index.
  `Meta.layoutParams` tells them apart from the fields alone, so `Vec T n` with a field `Arr T n`
  has two layout parameters and `Door s` has one index. A field's type that names a parameter of
  any other kind is refused, because a field's Core type may vary only with what an instance
  gives it.
- `deriving Data` on a type with layout parameters gives one instance that takes `Data T` for each
  type parameter, so the Core type of `Vec UInt64 16` is the structure of `Arr UInt64 16` and
  `usize`. The theorem `Vec.layout_ty` states that Core type as `Core.Ty.inst` of the type with
  placeholders at `Data.ty T` and `n`, which the kernel checks by reduction.
- The head of a user type in the elaborator keeps its indices and leaves its layout arguments to
  its fields, which `mtyOfExpr` reads at the arguments given. Its Lean type names a parameter of
  the generic function being checked as a loose bound variable of the parameter's position, so the
  head reads alike wherever the parameter is bound, and `TyHead.typeIn` puts the parameter's
  local back. Matching a parameter's type against an argument's matches the fields of two heads
  of the same type.
- A generic function may call another generic function at any arguments, its own type and size
  parameters among them. Such a call is of an instance whose arguments name the caller's
  placeholders, and the module lists it with the others. The driver checks the call against the
  callee's signature at those arguments, and the caller's declaration adds the callee's cost and
  stack at the caller's quantities, through `Core.Generic.substPoly`. A module that is not generic
  calls only instances whose arguments have no placeholder.
- A module's unit records, for each generic function, the instances its body calls, which
  `Driver.compileUnit` reads off the body when it compiles the module. `Driver.withInstances`
  starts from the instances the units list without placeholders. For each instance it reads the
  record of its owner's unit for the generic function and puts the instance's arguments in place
  of the placeholders. It repeats this until a round finds no new instance, which takes at most one
  round per generic function, because a generic function calls only functions before it. The
  driver reads no body of another unit to find instances, only these lists.
- An instance is compiled from its generic body with each call of an instance renamed to that
  instance at the instance's arguments, by `Core.Fn.renameCalls`. The compile knows the owner's
  declarations, those its module was compiled against and the declarations of the instances the
  body calls, each instantiated from a generic declaration among the first two. So every instance
  is still compiled in its defining module's unit against that module's declarations.
- The statements of a generic function's caller cite the callee's statements at the instance's
  arguments, where a type argument may be a type parameter of the caller. The Core term the
  statements are about calls the instance under its symbol with placeholders, and the compiled
  instance calls it under the renamed symbol. No theorem yet connects the two, which is part of
  bringing instance units under the headline.
- The Core statements of a generic function assume, for each type parameter `T`, that every Lean
  value of `T` is a value of `Data.ty T`, the hypothesis `T_admits`, because a call of an instance
  at `T` passes such values. A `usize` is a Lean `Nat`, so a type that holds one has values too
  large for a word, and at such a type the hypothesis would be false. A type argument therefore
  holds no `usize`, reference or slice, which `Core.Generic.argsFit` checks with `Ty.fitsParam`. A
  `Vec T n` counted by a `usize` is no type argument, while a structure counted by a word is, so a
  container of containers counts its inner ones by words.
- A generic function may have a precondition, which its normal form tests as a concrete one's
  does. Its list of the specifications its callees meet, `f.specs`, takes the type and size
  parameters, since it names the callees' statements at the instances it calls.

## Relations and atomicity of effectful, generic and slice functions (G2)

- An effectful function that is lent a guarded place publishes `f.keeps` over its effectful
  normal form `f ctx world xs`. It is a partial-correctness statement: for every context whose
  environment meets the callees' specifications, every world, and arguments that fit the signature
  and meet the precondition, a result the normal form gives relates each guarded place's final
  value to its first. It holds whatever the world answers. The hypotheses are those of `f.spec`,
  because the proof reads each effectful callee through the triple of the callee's specification,
  which needs them.
- The relation of an effectful function is conjoined to its postcondition, last, after the
  `ensures` clause and the clause of atomicity. A caller in any module reads a callee's relation
  from the callee's declaration, as it reads the rest of its contract, since the normal form calls
  the callee's meaning and never its normal form. `f.spec` is proved from `f.keeps` with
  `Effect.post_and`, so the automation still proves the `ensures` clause alone.
- An effectful function without a normal form publishes nothing, so a guarded place is never lent
  to it. That is a generic effectful function, which has no trace contract.
- A program whose step is effectful publishes `p.StepKeeps` with the step's arguments covered by
  `Guard.Ready`, the admission of the root and the precondition. `Runs` is a run of such steps,
  each from a root that `Guard.Ready` covers, and `Runs.rel` and `Runs.recall` carry the relation
  and any predicate it keeps along a run, whatever the world answers. A run needs `Guard.Ready` at
  each step because the relation is proved only there. A step preserves the root's admission
  through its own postcondition, which the run does not assume.
- An effectful program's trace invariant reads the relation from `step.Post`, which `ReactorTraces`
  hands to the obligation of preservation. So a frozen field in the root proves a trace invariant
  over it without unfolding the step, as `ConnB` shows.
- An effectful function may be marked `atomic`. Its clause is the same as a pure function's: on
  `err`, each exclusive parameter is as it was. The world is not in the clause, and an `err` may
  follow a call of the world that already happened, so the world may have advanced. Failure
  atomicity is a statement about the memory a function is lent, and an event that went out stays
  out. A caller that needs to know whether an event happened reads it from the trace contract.
- The proof of an effectful `f.atomic` is a total triple stated as the specification is. A loop
  whose body calls the world carries the world first, so the invariant's projections shift by one.
- Reading the final values of effectful calls needs the encodings of struct values to be
  injective, `Data.Inj`, and the admission of struct arguments computed by earlier calls,
  `Data.Fits`, which holds of every type that holds no `usize`. `deriving Data` proves both of a
  structure or enum whose fields have them, and leaves out an instance whose proof fails. A struct
  that holds a `usize` and comes back from one effectful call is admitted by the callee's
  signature, `Data.Admitted`.
- A generic function that calls no extern publishes `keeps` and may be `atomic`. Both statements
  hold for every value of its type and size parameters, which they bind first, implicitly, as its
  specification does. A caller reads a generic callee's `keeps` at the instance it calls, binding
  the instance's arguments explicitly. A generic effectful function has no normal form, so it has
  neither.
- An exclusive slice parameter `s` of an atomic function gives back an array of its length, so its
  clause is `s' = s.toVector`, and a loop's invariant states the same of the array it carries.
- A call that lends an exclusive slice of a tracked place, or a tracked slice itself, writes that
  place, so a return of `err` after it is refused by the check rather than left to the proof.
- An atomic function may lend a slice of an exclusive parameter to an atomic callee, as the
  section on H1 describes.
- A cursor's final window is not of its parameter's type, and no clause states that it is
  unchanged, so an atomic function takes no cursor.
## C on AArch64 and RISC-V 64 (G1)

AArch64 and RISC-V place the entries of a program's C functions in their machine with
`Backend.MachEnv.withC`, which both targets share, so that `A64.link_cfacts` and `RV64.link_cfacts`
are the lookup by address that x86-64 proves, and `Compose.a64_cheadline` and
`Compose.rv64_cheadline` follow from `Compose.link_cheadline`. A step of either machine adds at most
one event whether or not it holds entries, because the event of a call of C ends no process, so one
`step_events` serves the headlines with and without C.

A Millipede function whose result goes through a hidden pointer should take and pass that pointer
as the platform's C convention does, because `DECISIONS.md` 21 and 24 make every deviation a defect
and C calls such a function as its convention says. On RISC-V it already does. The convention
passes the pointer as the first word, as Millipede's word convention does, and leaves the result
registers undefined after the call, so the pointer that a Millipede function gives back in `a0` is
allowed, and a Millipede caller never reads the result word of such a call, which `lower` puts in a
fresh slot that no code reads. `scripts/test-abi.sh` runs both directions on RISC-V with these calls.

On AArch64 it does not, because AAPCS64 passes the pointer in `x8` and the other words from `x0`.
Conforming changes what the theorem says a call is: the argument registers in `SelTarget.ArgsAt`,
and so in `EntryOk`, `Realises` and every statement of `Link/` that carries them, depend on the
callee's signature. That change is left for later, since the statements it touches are those that
the work on the cost claim and on generic instances edits now. Until then the AArch64 harness leaves out the five cases whose Millipede function takes or
passes a hidden pointer.

The fixed-width harness runs both directions. Its `abi_enter` keeps the caller's registers in
static memory instead of on the stack, so that a Millipede function called from C finds its stack
arguments where C put them. Its seeds apply per architecture.

`mp build` gets no syntax for C functions at absolute addresses. `linkUnits` takes them, and
`Tests/CLink.lean` links and runs a program so on the machine model of each Linux target, but
nothing places C code at a fixed address of an executable that Millipede's linker writes, so no
test could run a program built that way. `doc/agents/NEXT.md` gives the design of the AArch64 change.

## Tests that import programs

A module of `Millipede.Tests` that imported a module of `Millipede/Lib/` or `Millipede/Examples/`
failed with "invalid environment extension, 'Millipede.Meta.declExt' has already been used", so
checks that need a type of the library of arenas lived in the examples.

- The cause is two copies of the elaborator's native code in one process. Lake loads, for a
  precompiled module, the shared library of each precompiled module it imports, such as
  `millipede_Millipede_Meta_Registry.so`. A module of `MillipedeLib`, which is not precompiled,
  needs the native code of `Millipede` too, and Lake gives it the whole library
  `libmillipede_Millipede.so`. A precompiled test that imports `Lib/Bytes.lean` therefore loads
  both, and each copy has its own flag that its initialisers ran, so the second registers `declExt`
  again and Lean refuses the duplicate name. Nothing is wrong with how `declExt` is initialised:
  every persistent extension would fail the same way, `declExt` is only the first.
- The fix is the library `MillipedeTestsPrograms` of `lakefile.toml`, whose root is
  `Millipede.Tests.Programs` and whose modules are under `Millipede/Tests/Programs/`. It is not
  precompiled, so a test in it loads only the whole library, as an example does, and it is declared
  last, so Lake places these modules in it rather than in `Millipede`. `Millipede.Tests` does not
  import it, and the gate builds it as "build program tests". Its tests run in the interpreter,
  which is fast enough for checks of refusals and for proofs by the kernel. The precompilation of
  every other library is unchanged.
- `Tests/Programs/Network.lean` holds the refusal of a little-endian field where a big-endian one
  is expected and the CRC-32 check value, both moved from `Examples/Ipv4.lean` and
  `Examples/Udp.lean`. A test of another program goes in a module of its own beside it, imported by
  `Millipede/Tests/Programs.lean`.

## Additive declared costs

A function's declared cost charges each callee by how often the code can call it, so costs add
along a chain of calls. On the examples, the cost of `multiStep` falls from 134,217,728 to 65,536,
of `httpStep` from about 1.8e13 to 8,388,608 and of `Ct.checkTag` from about 7.7e25 to 7.0e13.

- `Backend.SelectCorrectWithin` bounds the callees' steps by a potential of the Lin code,
  `Lin.CallsBounded`, rather than by the largest callee's cost for every step of Lin. The potential
  falls along each instruction by at least the cost of its callee and rises by at most `perTick`
  for each unit of cost the instruction charges and by `perStep`. With `perStep` the largest
  callee's cost and no potential it gives the bound it replaces, so the statement is stronger.
- A potential is the right certificate because it needs no knowledge of loops: a run reaches an
  instruction on no cycle at most once, and every cycle charges cost when `Lin.tickSpan` exists.
  The proof is the same induction over Lin's steps that bounded the steps, with the potential and
  the cost charged added to what it carries.
- `Lin.callBound` computes the potential by relaxing longest paths from the last instruction to the
  first until nothing changes. It tries as `perTick` the sum of the costs of the callees of the
  calls that lie on a cycle, found by a search from each call, divided by 32, 16, 8, 4, 2 and 1,
  and keeps the least the check accepts, since an iteration charges a unit for each node of its
  body. None of this is trusted:
  `Lin.checkCalls` checks the potential and `Lin.callBound_bounded` proves the check sound. The
  compile refuses a function whose potential the check rejects, which no function `lower` accepts
  should have, since the rise is enough for every cycle.
- The declared cost is `costFactor * 2 * length + entry + perTick * tickBound`, from
  `Driver.declaredCost` of each callee, and `Link.machineBound` is the same expression. A callee's
  symbolic terms, which no concrete callee has today, are multiplied by `tickBound + 1`, since a
  run reaches an instruction at most once between two units of cost.
- The compile of an instance checks the declaration `Driver.declare` computes from the instance's
  code against the instance's declaration, so the cost of an instance is a check and not a claim.
  The generic declaration is the same expression as `bounds` with each quantity of the code
  estimated from the body: the length by the cost model's allowance for one pass, which
  `checkCodeLength` checks; the span by one node and an entry, since the code of each node starts
  with a unit of cost; the units of cost by `Lower.tickBound` with no copy loop; and the calls by
  each callee's cost, and for a call in a loop that cost again for each unit. The whole is doubled,
  because an instance's own declaration rounds up to a power of two, which the instances of the
  containers' `SortedVec` exceeded without it. The estimates are not trusted, and an instance
  whose code exceeds them is refused.
- The cost model becomes `16 + 16 * words` instructions a node and 64 at entry, from `64 + 16 *
  words` and 128, which every function of the examples and tests still meets. A word keeps 16,
  because a literal of bytes, such as the table of `Tests/MetaLayout.lean`, takes two
  instructions for each byte, and `8 * words` refused it. The old constants made each estimated
  factor some thirty times the code's, and the generic declaration multiplies two of them. The
  instances of `generic` and `stack` that call nothing declare 100 to 1,600 times their code's
  cost, so `genStep` declares 16,777,216 and `rpnStep` 1,073,741,824, where their declarations
  had been 16,384 and 2,097,152 under a claim that was false for them.
## Instances under the headline

The headline covered programs of concrete modules only, because `Link.Separate` did not list the
units of instances. It now lists them, and `Link.realise_steps` composes them with the modules'.

- A compile in `Separate` is a module's or an instance's, `Link.CompileStep.Compiles`. An
  instance is compiled by `Driver.compileInstance` in its owner's unit, one of the units before it,
  against the declarations `Driver.instanceKnown` reads from that unit and those of the instances
  its body calls. The link reads only the lists the units record, as before, and every instance is
  compiled in the unit of its generic function.
- A compile step records the declarations of the instances its module calls beside its imports,
  and `CompileStep.known` is both. `Link.StepFacts` says what either compile gives the link: the
  stages up to the object, the unit's object, C functions and declarations, and for each function
  that is not generic its compiled form and a declaration that covers the one `Driver.declare`
  computes from its code, `Driver.DeclCovers`. A module's declarations are those, and an instance's
  is its generic function's at the instance's arguments, whose stack the compile checks.
- The declaration of an instance states more stack and cost than its code needs, so `FnBuild` asks
  that the code's stack be within its symbol's and that its own declaration bound a call by no
  more than its symbol's cost. `SelTarget.RealisesWithin.mono_need` and `RealisesCore.mono_cost`
  carry a realisation to the larger bounds.
- The cost of an instance needs no premise: the compile checks the declaration from its code
  against the instance's declaration, as the section on additive declared costs says.
- A module either defines only generic functions or none, and calls instances only at arguments
  without placeholders, `CompileStep.separable`. A module that mixes the two is not covered: the
  position of a function among the unit's declarations would differ from its position among the
  module's functions, and a function that calls an instance its own module defines would need that
  instance's unit before the module's.
- No function calls a generic function directly: `Driver.checkCallSigs` and
  `Driver.checkPublishedCalls` refuse such a call, and `Link.linkUnits` refuses a generic `init` or
  `step`. A generic declaration has no code, so the theorems discharge only declarations that are
  not generic.
- `Driver.withInstances` places the instances of one owner in the order of their generic
  functions, so that the unit of an instance follows the units of the instances it calls, as
  `Separate` requires of the declarations a compile is made against.
- `Core.Fn.meaning_renameCalls` relates the meaning of a body whose calls are renamed to its meaning
  in the environment that looks up the renamed symbols, so the compiled instance, which calls its
  callees under their instance symbols, has the meaning of the generic body at the instance.
- The link of a test reads the units' objects only in a file that is not a module, and meta code
  lives only in `Millipede/Meta/`, so `scripts/test-multimodule.sh` runs the check of
  `Tests/Programs/GenericHeadline.lean` from a file it writes.
## Write cursors

- A writer is a cursor whose slice is exclusive. A parameter `(w : &mut Writer T)` is the two
  parameters `(w_data : &mut [T])` and `(w : &mut Window)`, so a writer has the cursor's calling
  convention, its recast of the window at a call and its final type `Window w.lo w.hi`, which says
  that the position, the window's `lo`, only advances. `cursorParams?`, `cursorOf?`, `cursorArgs`
  and the members of `Meta/Slice.lean` take a kind, read, write or sticky, rather than a second
  copy of each function being written for writers.
- A local writer `let mut w := buf.writer` names the array variable, the array of a `&mut`
  parameter or the exclusive slice parameter it writes as its data, rather than binding an
  exclusive slice to a local, which Core's checks refuse. `w.put b` is the assignment of element
  `w.pos` of that place, then of the window, so Core and the borrow checker see only places they
  already know.
- A contract names `w.written`, the elements of the slice before the position, each byte or word
  read as its natural number, as a contract reads every byte. It is computed from the slice and the
  window, so a writer has no ghost state. `written_put` and `written_put_after` say what a write
  does to it, and `length_written` is instantiated for every `written` that `grind` sees, so a
  contract that states what a call appends also tells the caller where the position ends.
- The window's type says that a writer's end does not grow, but a caller needs to know that it does
  not move at all, to show that there is room for what it writes after a call. The postcondition of
  every function that takes a writer therefore has the conjunct `w'.end = w.end`, which
  `writerFacts` adds and the automation proves, and a function without `ensures` is given one. A
  loop that writes keeps the end in its invariant, and the automation finds no such invariant, so
  `putBytes` of `Millipede/Examples/WireA.lean` gives its own by `mp prove`. A type that fixed the end would have needed a
  second window code in the typed terms, which `Typed.Code` and its soundness proof do not have.
- `vcgen` reads three operations by triples rather than by unfolding them, so that each result is
  a variable with equations: `Window.mk?`, which builds the window after a `put` or a call,
  `Op.spanElems`, which gives the elements a call lends, and `Op.spanWrite`, which writes the
  callee's elements back. Unfolded, a window holds the window before it once for each bound and
  the array after a call holds the array before it twice, so the terms of a run of writes or
  calls doubled with each one, and four calls took minutes. With the triples, six calls in a row
  take seconds. The checked constructors of other structures with ghost data still unfold.
- The triples of `Op.spanElems` and `Op.spanWrite` state the case of a span that covers the whole
  array apart, as the branch of an `if`, because a writer is always lent whole. Stated only with
  `take` and `drop`, the facts of six calls led `grind` to rewrite lists until it reached its
  limit of instances.
- `grind` in the proofs of `mp def` may instantiate to a generation of 32 rather than the default 8.
  Each write of a run derives its fact from the one before, so a run of six writes passed the
  default limit, and a header of a dozen fields would need about twice that.
- A contract that appends an encoding gives its callers the position after the call through the
  encoding's length, so an encoding defined in a contract has a lemma of its length tagged
  `@[grind =]`, as `length_be16` and `Header.length_encode` of `Millipede/Examples/WireA.lean` are.
  Without it, a caller cannot show that the next write has room.
- `w.end` is the window's `hi`, an `abbrev` that Lean parses after a dot although `end` is a
  keyword. `w.len` is the room left, as it is for a cursor.
- A writer refuses `advance`, `dropBack`, `take`, `rest`, `peek` and `w[i]`, because a position
  that moved without a write would make `w.written` hold bytes that no `put` wrote. A writer is not
  lent to a cursor parameter, nor a cursor to a writer parameter.
- Sticky failure is a second type over the same representation. `Sticky T` is a writer and a flag
  `w_ok : &mut Bool`, a third parameter, so a sticky writer is lent to a writer parameter as its
  writer, which lets a field of known size be written with obligations after one test of room. A
  single type with the flag in every writer would add a parameter to every call and a conjunct
  about the flag to every contract that has no use for it.
- `w.put b` of a sticky writer is a call of `Millipede.Lib.Writer.stickyPut`, an `inline` function
  whose `if` writes or clears the flag. Written in place, each write's `if` is a join, which the
  automation could not take apart: two writes in a row were not proved. The call is read through
  its contract, `ok' → ok ∧ w'.written = w.written ++ [b]`, which is the fixed lemma of sticky
  failure, and a run of writes composes it by list concatenation. A module that writes through a
  sticky writer therefore imports `Millipede.Lib.Writer`. The inliner substitutes each call, as
  "Inlining slices (I1)" below says, so a program does not link that module's object. A
  precompiled module cannot import it, so the sticky writer's `put` is tested by
  `Millipede/Examples/WireB.lean` and `Millipede/Tests/Programs/Inline.lean`.
- The flag only falls because `stickyPut` is the only code that writes it, the checker refuses an
  assignment of `w_ok`, and `stickyPut`'s contract says so. It is not stated by a type, and a
  function's own contract states `w'.ok → w.ok` when its callers need it.
- `w.finish` is `ok w.pos` when the flag holds and `err ()` otherwise, a `Result Unit usize`, which
  is linear and so cannot be ignored.

## Inlining slices (I1)

- The substitute passes a slice argument through rather than copying its elements, as a C
  compiler passes a slice. It binds the argument with the references, binds `()` where a
  reference's copy would be, so the body's cells sit where a callee has them, and binds the
  parameter to the argument, so the body indexes the caller's array.
- The inliner substitutes a slice only when it is exclusive and comes before every reference
  parameter, so a callee has at most one. A call writes its exclusive parameters back in order, so
  it writes the slice's elements before any reference's value, and the substitute writes the
  elements in place during the body and the references after it, in the same order. A slice after
  a reference, or a second slice, would be written back after a parameter that the substitute
  writes later, and the two would end differently when the parameters overlap.
- A shared slice is refused. The call copies its elements, so a write into the same array through
  an exclusive parameter is not seen through the slice, while the substitute would see it. The
  checks refuse that alias, but `Inline.Statement` does not assume them, as the tests `fromPair`
  and `repoint` of `Millipede/Tests/FrontInline.lean` show for references.
- `eval_embed` of `Millipede/Compile/InlineFrame.lean` replaces `eval_raise`. An `Embed` places
  the callee's frame on the caller's cells and moves each reference and slice the frame holds by
  `Embed.path`. When a slice is passed, it also maps the window, the cell in which the callee holds
  the slice's elements, to the run of the caller's array that the slice names. `Embed.Fine` asks
  that no value name the window's cell as a whole, so the run reaches that cell only through its
  elements. The window's length is the slice's length because the run keeps the length of the
  window's cell and the call's write-back succeeds only when the final elements have the slice's
  length. `Inline.statement` states what it stated before.
- `Borrow.NoAlias.callArgs` gains a conjunct: the value a checked call passes for a slice
  parameter is a slice. `Good.callArgs` proves it from the type of the argument.
- `mp def inline` warns at the definition, with the reason `Inline.refusal` gives, when the
  inliner can never substitute a call of the function. No function of the library or the examples
  warns.
- `#mp_inlined` shows each function's callees before and after inlining, as the compile of the
  module sees them, so a test checks a substitution without linking an object. It is a command in
  `Meta/` because a test module may hold no meta code.
- The inliner still substitutes once. Substituting the inlined bodies to a fixpoint is not cheap.
  If an `inline` function published its inlined body, `Decl.inlineBody` would no longer be the
  function whose meaning the link gives its symbol, and `Inline.Premises.envMeans` and the
  `published` premises of `Link/Compiled.lean` and `Link/Realise.lean` would need a second use of
  `Inline.statement` per function. If the caller substituted again, the premises would have to
  cover the callees of callees, and `eval_embed` would need `passesArgs` of the visits of a
  substituted body, which the borrow checker has not checked as a term. Either way costs several
  hundred lines of proof.
- The work costs about 1,480 library lines against a budget of 800. Most of it is the window of
  `Embed`, whose lemmas about reading, writing, resolving, passing and writing back must each
  handle the elements of a slice as well as the cells of the frame.
## Map and Links (C2)

- `Map V n` removes an entry by marking its slot removed, a tombstone, rather than by shifting the
  entries after it back. A probe stops at the key, at a vacant slot or after `n` slots, and `n`
  slots is the bound each operation's cost carries in any case, so tombstones cost nothing in the
  worst case. Backward shift would move entries and need a proof that every probe the moves cross
  stays intact, while a tombstone changes one tag and keeps every probe as it was. A map that has
  seen many removals probes further on average; `Map.clear` resets it.
- The invariant `MapWf` is a ghost field of `Map`, so a user never states it. It is a `def` with
  its own `Decidable` instance, which the ghost needs. `Refine.ghost_eq_some` took the instance by
  synthesis, which found a different term from the one the field's check builds when the
  proposition is a `def`, so the lemma now takes it by unification.
- `Map.get` and `Map.size` are the model, and no contract mentions a slot. The one hard fact,
  `absent`, says that a probe which stops without finding a key shows the map has no entry for it.
  `probe`'s contract `Probed` carries it, so the operations reason about a probe's result and not
  its loop.
- The operations are named `Map.insert`, `Links.pushBack` and so on, because `mp def` names live in
  `Millipede.Lib` and bare names such as `insert` or `clear` would collide between containers.
- `Map.insert`, `Map.update` and `Map.remove` are atomic generic functions, which G2 allows. The
  automation proves `Map.update.atomic` but not `Map.insert.atomic` and `Map.remove.atomic`, whose
  writes rebuild the map through its ghost field. As F6 decided, `mp prove` then proves the whole
  postcondition, the clause of atomicity included, so callers see it in `f.Post` all the same.
- `Links n` keeps the shape of its list, `Links.Inv`, outside the type, as a precondition and a
  postcondition of each operation. A ghost field would make each of the up to four writes of a
  link or an unlink rebuild the value and prove the invariant between writes, where it does not
  hold.
- A code is `0` for the sentinel and `j + 1` for slot `j`, so an array of zeros is an empty list,
  and `head` and `tail` are the sentinel's next and prev. The model `toList` walks `n` steps from
  the head, but the proofs never walk: `Links.Wf l L` says the arrays link the list `L` position by
  position, and `toList_eq` shows that the walk of such arrays is `L`. `Wf.insert` and `Wf.erase`
  then take a pointwise description of the arrays after a link or unlink at a position, so the
  operations' proofs state what each write did and nothing about walks.
- That every code is at most `n`, of an unlinked slot too, is the ghost field `Links.codes`. The
  proof that a call is safe needs each `usize` in its arguments to fit a word, and it reads that
  only from the callee's precondition or from a ghost field of the argument's type. With the bound
  in `Links.Inv`, `Links.clear` could not be called on a root that `init` is given, which holds
  anything. As a ghost field it holds of every value, each write of a code proves it for that code,
  and `Links.clear` only resets the sentinel. The generated proofs do not instantiate a ghost
  field's `∀` over an array, so `Links.next_lt` and its siblings state the bounds for `grind`
  through `grind_pattern`. This is a limit of generic structures that hold sizes: such a type
  bounds its sizes in a ghost field and publishes the bounds as patterns, or no caller can pass it.
- `Lru.Cache` bounds its count of used slots by the ghost field `fits` for the same reason.
- `Examples/LruCache.lean` and `Examples/LruServer.lean` are an LRU cache over a `Map UInt64 16`
  and a `Links 16`, and a server whose invariant is the cache's. The cache's invariant is stated on
  the containers' models alone, and its three lemmas, `Cache.Inv.setVal`, `Cache.Inv.fill` and
  `Cache.Inv.evict`, are about lists and finite maps. The program links with eleven instances of
  the containers' functions at 16.
- `length_range_usize`, the length of a loop over `0...<n`, moved to `Meta/Ops.lean` beside
  `Range.split_usize`, since every container's loops use both.
## Containers

- `Vec T n`, `Ring T n` and `SortedVec T n` count their elements with a `UInt64`, and the ghost
  field of each requires `n ≤ sizeMax`, so the count read as a `usize` is the word's value. A
  container counted by a word is a type argument, so containers nest, as `Vec (Vec UInt8 4) 3`
  does.
- Each container's model is a `List T` named `toList`, and every contract speaks of the model
  alone, so a caller's proof is a proof about lists. A container's invariant is one ghost field,
  a conjunction. The ghost field's own `grind` tag does not fire on the terms a caller's goal holds,
  so each module states `grind_pattern`s that bring the invariant in wherever `toList` or a field
  it constrains appears.
- A ghost field's proposition needs a `Decidable` instance, because the structure is rebuilt
  through `T.mk?`, which tests it. Without one the function is refused as a body not covered by a
  typed term, so `Keyed.Sorted` has an instance.
- A function that stores a value takes it as `&T`, because a parameter of type `T` passed by value
  is refused when `T` is wider than a word, which an element often is.
- `Ring` keeps the slot of its first element and its count. The slot of the element at position
  `k` is `slot h k n`, which is `h + k` when that is below `n` and `h + k - n` otherwise, so it
  needs neither division nor a sum past `2n`. `Ring.index` computes it, and the lemmas
  `getElem?_toList`, `toList_push` and `toList_pop` read the model through it once for every
  operation.
- `SortedVec` holds entries `Keyed T` of a word key and a value in a `Vec`, with the ghost field
  `Keyed.Sorted`. `Keyed.rank l k` is the number of entries whose key is at most `k`, which is
  where `insert` puts an entry of key `k`, so entries of equal keys stay in the order they were
  inserted, and what `upperBound` returns. `find k` looks at the rank of `k - 1`, and its contract
  says that the entry it finds is the first of key `k`.
- `upperBound` bisects for a constant 32 rounds, which a loop needs because its bound is fixed
  before it runs. Its invariant `Keyed.Bisect` keeps the rank between the two ends, and
  `bisect_rank` closes it from `l.length < 2^32`, which `sizeMax` gives.
- The lemmas of a container are local `grind` lemmas of its module, with a few public ones that a
  caller's goals need, such as `length_toList_le` and `sorted_toList`, each with a pattern on
  `toList`. A caller's automatic proof sees the contracts and these alone.
- Each module of the library defines only generic functions, so its units are separable and the
  headline covers its instances. Concrete users, such as `Millipede/Examples/TimerA.lean`, live in
  other modules.
- Iteration over a container is a counted loop with a constant bound that breaks when the
  container is empty, because a loop's count is fixed before it runs. In the timer example both
  loops take an element from the front, and each loop's proof is an invariant over the loop's state
  and about ten lines of cases written by hand, named by `vcgen`'s numbering, which changes when
  the body changes. A generator would hide the bound and the break, but its proof rule would still
  ask for the invariant, so the evidence does not call for generators.
- An `if` in a function's body before a loop, as a statement or as an expression, has the loop
  verified once in each branch, which doubles the cases of a hand-written proof, so `tick`
  computes the clock in a separate function.
  In a hand-written proof, an invariant given to `vcgen` is elaborated where a binder of the body
  may shadow its names, and `‹_›` with an unknown type takes the first hypothesis, so the proofs
  name the function's parameters apart and close such goals with `assumption`.

## LZ4 codec (P3)

`Examples/Lz4Block.lean` holds an LZ4 block decoder and a greedy block encoder, and
`Examples/Lz4Frame.lean` holds a frame of a header, length-prefixed blocks and a CRC-32 trailer.
`Examples/Lz4.lean` holds the reactors `lz4c` and `lz4d`, which compress and decompress standard
input. Every theorem of the three modules is proved, and the round trip is tested rather than
proved.

- The decoder is a single loop over the input bytes with a state number, rather than nested loops
  for literals and matches. A generic function's declared cost multiplies nested loop limits, so
  only a flat loop over the input gives a cost linear in its size. The copy of a match is the one
  nested loop, bounded by 19 or 255 bytes for each byte of input.
- The decoder is generic in the input's size `n` and the output's size `m`, and its output is the
  whole array `&mut (Arr UInt8 m)` rather than a slice.
- The decoder tests, before each write, that the writer has room and that the offset reaches back
  no further than the bytes it has written, so an overlapping match copies the byte it has just
  written. Its precondition bounds only the lengths, so `decodeBlock.safe` covers every input.
- The encoder is not generic: its input is at most 65536 bytes and its table has 4096 entries.
  Its loops nest, and as a generic function its declared cost would be quadratic. It writes
  through a sticky writer and tests once with `w.finish`, and two invariants by hand bound the
  positions.
- The reactors pass each array of the root to a pure function as its own reference. A writer or a
  cursor over a field of a reference is refused, and a slice of such a field is not covered by a
  typed term.
- The steps of the reactors call the externs in loops of their own bodies, not through helpers
  lent the root. A helper lent `&mut root` that calls an extern leaves goals about the injectivity
  of `Data.toVal` that `grind` does not prove. A loop inside an arm of an `if` or a `match` in an
  effectful step also defeats the automation, so each step sets a status and every loop is a
  statement of the body.
- `x &&& 0xFFFFFFFF` is written `x % 4294967296`, because the interval analysis bounds a remainder
  and not a mask.
- `scripts/examples/bufio.c` buffers 64 KiB of input and of output, so that an extern call per
  byte is not a system call per byte. `mp_flush` writes out the output before each exit.
- `f.pre_of_isSome` first applies `Millipede.pre_of_isSome_guard`, which unifies with the test of
  the precondition at the head of the normal form. The `simp` it tried alone reached its step limit
  on the encoder's normal form.
- An exclusive slice lent to a call counts its root as assigned in `lentIn`. A call lent an
  exclusive slice inside a loop, such as each sticky `put`, otherwise left the loop's
  `denote_eq` with a join the kernel refused.
- A writer over an array whose length is a generic size names the size variable in its window,
  where it had named the placeholder number of the size, which exceeds `2^64`.
- A doc comment before `mp def` is refused with "expected 'bitfield', 'flags' or 'table'", so the
  functions of these modules have line comments, as `LineProto.lean` has plain block comments.
## ChaCha20-Poly1305 (P2)

`Millipede/Examples/Aead.lean` seals and opens as section 2.8 of RFC 8439 specifies, in
constant-time mode, over the primitives of `Examples/CtA.lean` and `Examples/Poly1305.lean`.
`Examples/Rfc8439.lean` is the specification, in Lean over lists of numbers.

- Every length is at most `maxLen`, 16384 bytes, which is the largest plaintext of a TLS record.
  The bound keeps every `usize` sum and the block counter below their limits, and an input over
  it gives `err`. A loop over an input runs to `min len maxLen`.
- `aeadOpen` is `atomic` and decrypts into the caller's slice `out` through a writer it cuts from
  it. A failed tag, or an `out` shorter than the ciphertext, returns before the first write, and
  `aeadOpen.atomic` is proved by the automation.
- The key is `Arr (Secret LE4) 8` and the nonce is an array of `LE4`, so their byte order is in
  their types. The received tag is a slice of 16 bytes, which `wordAt` reads as little-endian
  words, so a record layer passes the tag of the record it holds. `LE4.get` has public parameters and a secret cannot be passed to
  it, so `le32` is a secret copy of it. Without label polymorphism there are two encryption loops:
  `encryptTo` releases each byte of ciphertext with `declassify`, and `decryptTo` writes secret
  plaintext through a `Writer (Secret UInt8)`.
- The tags are compared by or-ing the exclusive or of their words, and only `ctIsZero` of the
  result is released, so the time of `aeadOpen` depends on whether the tags are equal and not on
  where they differ.
- Poly1305 keeps five limbs of 26 bits in 64-bit words. Between blocks the accumulator's second
  limb may reach `2^27`, because one carry is left to the next block, and `polyFinish` carries in
  full before it subtracts the prime in constant time. `polyPadded` always adds the bit `2^128`
  to a block and pads the last one with zeros, which is the padding of section 2.8 and not the
  general MAC of section 2.5.
- `putTag` writes each word of the tag through `putWord`, because sixteen `put`s in one function
  took 42 seconds to prove, and with the calls the module elaborates in 24 seconds less.
- The specification computes each block of the key stream once, so that `decide +kernel` checks
  the vectors of sections 2.4.2, 2.5.2 and 2.8.2 in `Tests/Programs/Aead.lean` in reasonable time.
- The block function is proved against the specification: `chachaBlock`'s contract is
  `nats out' = blockOf (nats input)` when the input's words are below `2^32`. A quarter round is
  written with four locals and four writes, because a contract over four reads and writes of the
  array in sequence made terms that `grind` could not finish.
- `polyBlock` is proved to multiply modulo the prime: from the bounds of the accumulator and of
  `r`, its limbs after one block stand for `(acc + block) * r` modulo `2^130 - 5`. `mulStep` is the
  lemma over words, and it shows every product and column sum fits in 64 bits.
- `wordAt` requires its index at most `65536`, so that `i + k` fits a size for each of the four
  bytes it reads.

## Sizes in proofs (H3)

- `usize` is another name for the constant `Nat`, added by `Lean.addAlias` in `Meta/Ops.lean`, so
  the name elaborates to `Nat` itself. `omega` matches the type of a comparison against `Nat`
  syntactically and unfolds no definition to get there, so a size must be a `Nat` for it to read a
  comparison. Every comparison of sizes is then at `Nat`, in contracts, in structure fields and
  their ghost fields, and in the normal form, and a goal shows `Nat` where the source says `usize`.
  A notation for `Nat` would make `usize` a token, and so a keyword wherever a constructor named
  `usize` is declared or written `.usize`.
- `mp def` ends the precondition of a function with `x < 2 ^ 32` for each size `x` it takes by
  value, joined at the right end of the `requires` clause's chain of conjuncts, so a proof that
  takes the clause apart by its first conjuncts still does. The proof that a call agrees with the
  callee's Core meaning, `g.Agrees`, holds for every Lean argument on which the normal form gives a
  result, while the callee's Core contract covers only arguments that fit their types, so the
  normal form's test of the precondition must bound each size. A bound read from the type instead
  would need an invariant that every value of a run fits its type, carried through every case of
  `Exp.sound`, so a caller proves the bound as it proves the rest of the precondition.
- The bound is `2 ^ 32` and not `Word.max`, because a pure function's contract names no width,
  while its theorems hold at every width, and a size fits a 32-bit word only below `2 ^ 32`. The
  bound is the one `sizeMax` names, which `x.toUsize` and the size operations already check on
  every target, since 64-bit sizes and `requires Word.max = 2^64 - 1` are not built. When they
  are, a function that asks for 64-bit sizes has a width in its contract, and its bound becomes
  `x ≤ Word.max`. The bound is written as a numeral so that `omega` reads it.
- A structure argument that holds a size still needs a ghost field that bounds it, as `Links.codes`
  and `Cache.fits` do, because the bound is added only for a size passed by value.
- `wordAt` and `streamByte` require their index below `65536`. A callee whose `usize` parameter no
  precondition bounds leaves every caller's safety and contract unproved, because
  `calleeAgreement` of `Meta/Proofs.lean` bounds the callee's size arguments only through its
  precondition, and the goal left is `decide (y + 1 ≤ 2 ^ width.bits) = false`.

## Atomic callees lent a cut slice (H1)

- An atomic function may lend a cut `&mut a[lo...<hi]` of an exclusive place, or of an exclusive
  slice it holds, to an atomic callee. The check treats the call as it treats a call that lends the
  whole place: it writes the place only when it gives `ok`, so a `match` on its result counts the
  write in the `ok` arm, and a result returned as it is excuses it.
- On `err` the callee gives back the cut's elements unchanged, `b = x.toVector`, and the caller's
  write-back of them is `a'.toList = a.toList.take lo ++ b.toList ++ a.toList.drop hi`. Two rules,
  published in `Meta/AtomicRules.lean` for every proof, let `grind` read that `a' = a`.
  `Atomic.cut_restore` says that a list cut and joined again is the list, with the grind pattern
  `l.take lo ++ (l.drop lo).take len ++ l.drop hi` and the side fact `hi = lo + len`, which
  `grind` proves by arithmetic. `Atomic.toList_injective` is a `grind inj` theorem: an array is
  determined by its list. The dependent length of `b` needs nothing more, because `grind` reaches
  `b.toList = x.toList` by congruence from `b = x.toVector`.
- The end of the cut is a variable of the pattern rather than `lo + len`, because `grind` folds a
  sum of numerals such as `1 + 2` into `3` and the pattern would not match it. The equation needs
  no bound on the cut, because `take` and `drop` are total.
- Injectivity is a `grind inj` theorem rather than the pattern `a.toList, b.toList`, which would be
  instantiated for every pair of arrays of one type in every proof.
- `aeadOpen` decrypts into the caller's slice `out` and takes the tag as a slice of 16 bytes, and
  it gives `err` when `out` is shorter than the ciphertext. `Examples/Record.lean` is a record
  layer in a second module: `openRecord` reads a record's header, lends the free end of its receive
  buffer, cut at the count of bytes it holds, to `aeadOpen`, and counts the plaintext on `ok`. Its
  `openRecord.atomic` is proved by the automation, so a record that is short, too long or forged
  leaves the buffer and its count as they were.
- A structure field cannot be cut, `&mut b.data[lo...<hi]`, because a typed term slices only an
  array variable or a reference's array. The record layer therefore takes the buffer and its count
  as two parameters.
## Cost in the sizes of the arguments (H5)

`Core.Exp.sized` bounds the steps of a Core term by a `Core.SizeLin`, a constant plus a
coefficient for the size of each argument, where `Core.Val.size` is a scalar's number or an array's
or slice's length. `Core.Fn.steps_le_sized` proves it of a function's body, `Lower.statement` now
bounds the units of cost of a call by `Lower.tickBoundAt`, the smaller of the static bound and this
one at the call's arguments, and the driver declares `Core.Decl.sizeCost`, which
`Link.FnBuild.coreWithinSized` proves the function's code keeps.

- The analysis tracks facts of the form "variable `i` is no larger than argument `k`". A
  parameter's cell has one, and a `let` of a known variable or of its length inherits it. A
  loop whose upper bound is known, or whose body starts with the test `for i in 0...<min e n`
  lowers to with a known snapshot of `e`, counts that argument's size times its body.
- A fact survives a term that calls nothing and assigns no known variable as a whole and nothing
  behind a reference, `Core.Exp.keeps`. Assigning an element or a field keeps a size, so those
  are allowed. A `let` whose scope does not keep its fact leaves the variable unknown, so the
  copy `let mut c := init` that the loop then assigns does not cost the loop its other facts.
- A loop whose body's bound grows with the sizes counts its static bound, so the bound stays
  linear. A nested loop over a slice is therefore counted as before.
- The headline keeps one number per symbol. `RealisesWithin`, `CalleesWithin` and the potential
  `Lin.callBound` checks take a callee's declared cost as a number, so a caller charges a callee
  its number, and the sized bound reaches only the realisation of one function,
  `RealisesCoreAt`, whose bound may depend on the call's arguments. `RealisesCore` is that with a
  constant bound.
- `Driver.sizedCost` is `Link.machineBound` with `Lower.tickSized` for the units of cost, which is
  affine in them, and `Driver.roundSized` rounds it as the number is rounded, leaving a zero
  coefficient zero. A declaration has `sizeCost` only when its cost is a number.
- The CRC-32 of `Examples/Udp.lean` declares 2^31 steps and `32768 + 32768 * s.len` in the sizes,
  which `Tests/Programs/CostSized.lean` checks.
## Callees charged in the sizes a call passes (H5)

A function charges a callee that declares `Core.Decl.sizeCost` that cost at the static bounds of
what its calls of the callee pass, when that is less than the callee's declared cost. The
declarations, the headline and its statement keep one number per symbol, and no claim is added.

- `Core.Exp.sites` lists the calls of a term with a static bound on the size of each value a call
  passes: a literal, a variable whose fact is a constant, or a slice up to one. A reference passes
  the value it names, so it has none. The facts are those of `Core.Exp.sized`, which now bound a
  variable by a `Core.SizeLin` rather than by one argument's size, so a constant is a fact.
- `Core.Fn.meaning_restrict` proves that a function means the same in an environment whose callees
  are narrowed to calls within its sites' bounds, `Core.Env.restrict`, for arguments without
  references. The facts it reads, `Core.PassOk`, also say that a known cell holds no reference,
  because a slice parameter passed a reference would pass the value it names.
- The proof of a function charges the callees in a narrowed program, `FnBuild.charged`, where each
  narrowed callee means less and costs its charge. `ProgramCode.Realises.sized` is the callee's
  side: its code realises its canonical meaning narrowed to any static bounds within the most its
  cost in the sizes gives there, which `FnBuild.realises` proves from `coreWithinSized`.
  `ProgramCode` carries `symbolSized` for it, and `DeclCovers` asks that a unit's declaration's
  cost in the sizes, when it has one, be no less than the function's.
- A call that passes nothing exclusive writes no cell back, so it keeps the facts,
  `Core.Exp.keeps`, and a slice bound before such a call keeps its bound at the call.
- The reactor `crcRecords` of `Examples/CrcRecords.lean` reads records of 64 bytes and calls the
  CRC-32 on a slice of its root's 65536-byte buffer up to 64. Its ledger's instruction bound per
  step is 4,294,967,296, where charging the CRC-32's declared cost gives 17,179,869,184, and
  `recordCrc` declares 2^30 rather than 2^32. Most of what is left is the 2^29 of `crcTab.make`,
  which builds the table at each call.
  `Tests/Programs/CostCalls.lean` checks the charge, and that a slice to a parameter and one
  before a call passed an exclusive reference are charged the declared cost.
- The coefficient 32768 is `span · 2 · length` for each unit of cost, rounded, not the rounding,
  so it stays; NEXT.md says what would tighten it. The `cost` clause of `mp def` stays separate
  from the driver's declaration, as NEXT.md says.

## Loop invariants at the loop (V1)

- A loop states its invariant in Lean's own `invariant pref suff => P` clause of `for`, which the
  parser already accepts, so no syntax is added. `Meta/Check.lean` keeps the clause beside the
  loop under a name made from the counter, and `Meta/LoopClause.lean` elaborates it after the
  normal form is built, where the parameters, the variables bound before the loop and the
  loop's state are the fvars of the term, so nothing in the body shadows them. A carried
  variable is primed for its value at the point of the loop and unprimed for its value before the
  loop, as in a contract, because those are the two values an invariant compares.
- A loop with a clause is `Loop.runWith`, which is `Loop.run` by definition, so `denote_eq`,
  the core term and the compiled program are unchanged. It carries the invariant and the names of
  the loop's goals, and its `@[spec]` theorem `Loop.runWith_spec` states the four parts of a
  loop's proof as premises, each behind a label `Loop.Origin names kind`. `vcgen` makes each
  premise a goal and introduces the label as a hypothesis, which `Meta/VcNames.lean` reads to
  name the goal and its hypotheses and then clears. `vcgen` itself names goals only `vc1`,
  `vc2` and so on, and its invariant holes by position, so the names come from the label.
- `Loop.Names` holds the names as strings and `Loop.Origin` its kind as a string, because the
  term of a program holds the record and the code audit refuses a term that mentions
  `Lean.Name`, a part of the machinery of macros and parsers. `mp_vcgen` reads each string back
  as a name.
- Lean's `forIn` rule asks a loop that stops early for the invariant at the whole range, so
  `runWith_spec` does too; an invariant of a loop up to `min e N` speaks of
  `min pref.length e`. A rule that asked for the invariant where the loop stopped would need the
  reason it stopped at the exit, which the state does not hold.
- When the body returns, the elaborator conjoins `suff ≠ [] → result = none` to the invariant,
  because without it the code after the loop cannot tell a return from the end of the range.
- `mp_case` runs a tactic on every goal of a name, because one part of a loop's proof gives a goal
  for each path through the body and Lean's `case` takes only the first.
- A loop with a clause is left out of the worlds that `Meta/Proofs.lean` adds as loop invariants
  of an effectful function, since its own invariant states what it keeps.
- `Lib/Pool.lean`, `Lib/Vec.lean` (`removeAt`, `insertAt`) and `Examples/WireA.lean`
  (`putBytes`) state their loops' invariants at the loop. `Lib/Ring.lean` has no loop, and
  `Examples/TimerA.lean` keeps `vcgen`'s numbered goals.

## Views lent to generic instances (H2)

A caller lends an instance of a generic function a shared or exclusive slice, a writer, a sticky
writer or a cursor as it lends one to any other function. `Examples/CodecA.lean` and
`Examples/CodecB.lean` are the example, and `Tests/Programs/GenericViews.lean` the test.

- Three things stopped such a call. `matchParams` had no case for a slice, so a parameter `&[T]`
  never bound `T` and the call was refused as not fitting. A call of a function that takes an
  exclusive slice or a cursor reads the callee through a view of conversions, `viewCallee`, which
  named the callee's `Agrees` without the instance's arguments, so `calleeEntry` refused every
  instance with "a typed term does not view an instance". And an array lent to a slice parameter
  is accepted by checking the argument against the parameter's type, which a generic call does
  not know until the call has bound its parameters.
- `matchParams` binds through the elements of a slice, and a cursor's window matches any window,
  because the window's type names the slice variable of the caller's or the callee's own scope.
  `MTy.instArgs` instantiates slices and final values. An array lent to a slice parameter binds
  through its elements, `lentElem?`, and is checked again against the parameter's type once the
  call has bound the parameters, so it is lent as the slice of all of it, as at any other call.
- `viewCallee` takes the instance, applies the callee's `Agrees` to the instance's arguments with
  `instApp`, names the instance's symbol and gives the evidence `wfProof` of an instance whose
  arguments name the caller's own parameters. The view's agreement is then `Typed.Fun.via_agree`
  as for any other callee, so the caller's `denote_eq` is proved by the kernel as before and a
  generic function lends views to another at its own type parameter, as `putArr` does.
- A contract reads the elements a writer has written as numbers when they are bytes or words, and
  any other element as itself, where it had read it through `id`. A generic writer's contract
  reads its elements as values of `T`, and at an instance at bytes a caller's contract reads them
  as numbers, so `written_map` says that what a writer has written read by `f` is `f` mapped over
  what it has written, and the automation proves `usePut` of the test and `packTag` of the example
  from the generic callee's contract. `written_set` and `written_set_after` are `written_put` and
  `written_put_after` without the reading, for the loops of generic writers.
- The headline needs nothing new. An instance that takes a view is compiled as a concrete function
  that takes one, and `Driver.withInstances` and the separation of the units do not look at
  parameter types. `Tests/Programs/GenericHeadline.lean` checks the decided premises of the
  headline for `codec`, whose five instances take writers, cursors and slices, and
  `scripts/test-multimodule.sh` runs it and checks that it exits with 88.
- A sticky writer's `put` calls `stickyPut`, which takes a writer of bytes, so a function generic
  in its element type cannot write through a sticky writer, while one generic only in sizes can,
  as `putSome` of the test does. A generic `stickyPut` would have to be `inline`, which a generic
  function is not.
- A loop over the elements of a slice has the static limit `sizeMax`, the most elements a slice
  holds, so the step bound the ledger of `codec` states is `2^62` instructions. The cost of a
  generic codec is linear in the length of what it reads only when the length is a size
  parameter, as the LZ4 decoder's is.
## Labels II (G3)

A function may be generic over labels. A label variable is a section variable with a
`LabelLattice` instance that the signature names, as `{ℓ : Secrecy}` in `ctSelect (mask a b :
Labeled ℓ UInt64) : Labeled ℓ UInt64`. It enters the local context only while the function is
checked. Labels are ordered as a constant part with a set of variables, and a variable flows only
to a label that names it, since the check cannot assume that a variable is the top. A caller
instantiates each variable as the join of its arguments at the parameters that name it, so
`ctSelect` called with public arguments gives a public result and is written once. `LabelSig`
publishes the constants, the variables of each parameter and of the result, whether the function
was checked, whether it releases, and its lattice. A slice's length has the slice's label for
flows. Constant-time mode still treats a parameter slice's length as public, since a protocol's
lengths are public and the language has no way to label one. `Examples/Aead.lean` therefore
releases the plaintext's length with `declassify`, which the ciphertext shows anyway. A length
that is public while its elements are secret would need the observer to see the shape of secret
values, a different statement of noninterference.

The elaborator's check is not the guarantee. Labels are carried to Core, as `Fn.labels :
Option LabelInfo` and `Decl.labels : Option FnLabels`, which hold each function's own labels with
a bit for secret on each parameter, final value and result, and the labels of each callee as
published. The compile runs `LabelCheck.module` of `Millipede/Compile/LabelCheck.lean` after the
other checks. It compares each function's record of its callees with what they publish, then
checks the body against those labels alone, so the check is modular as linking is. A function
that releases with `declassify` or `endorse` is not checked, and its labels are trusted as an
extern's are. A function generic over labels is checked once for each instantiation of its
variables, of which there are `2 ^ n` for `n` variables.

The Core check labels each cell of the store. It is flow-insensitive within a scope, so a `let`
that is assigned a secret is checked again with a secret label rather than tracking labels per
program point. A reference or slice is a cell only when a `let` binds a borrow, a slice or a copy
of another reference, and it takes the label of the cell it points into. A write through it that
needs a secret label raises the variable it borrows. A reference bound any other way, through an
`if` or a pair of borrows, is refused in a function that names labels. Under a secret program
counter, a call that reaches the world is refused, and so is an exit from a function with a public
result. A loop whose body may exit under a secret condition is checked again under a secret
program counter, because after one run leaves, the other may go on iterating.

An extern's result and final values take the labels of its exclusive parameters. The proof found
that the answer's bytes are split over the exclusive parameters at offsets that the earlier
parameters' lengths set, so a secret slice moves what a later public final value reads. Externs
take only scalars at the elaborator today, so no program changed.

`Millipede.LabelSound.Statement` is proved as `Millipede.LabelSound.statement`. A function the
check accepts noninterferes at every instantiation of its variables when its callees do for their
published labels. Two runs whose arguments agree on the public parameters, from worlds that agree
on public events and against oracles that agree on public calls, give the same public events, the
same public result and the same public final values. The proof has four parts:

- `run` of `LabelSoundRun.lean`: one run keeps what the labels say each cell holds, and under a
  secret program counter it changes no public cell and no event.
- `lock` of `LabelSoundLock.lean`: two runs under a public program counter end in related stores,
  and agree on their signals when no exit was secret.
- `statement` of `LabelSoundFn.lean`: the entry cells and the final values.
- `LabelSoundState.lean`: the store invariants and places.

Because the headline theorem gives the machine the source's trace of events, the machine's traces
noninterfere too. The constant-time half is still a test at the source.

## AArch64's hidden result pointer in `x8` (H4)

This section replaces the AArch64 paragraph of "C on AArch64 and RISC-V 64 (G1)" and the last
paragraph of "Calls of C through a hidden result pointer on the fixed-width targets". A Millipede
function on AArch64 whose result goes through a hidden pointer now takes the pointer in `x8` and
its other words from `x0`, as AAPCS64 does, and every call at such a signature passes them so,
whether the callee is C through `extern c`, C imported as a Millipede function, or Millipede code.
`scripts/test-abi.sh` compiles every case on AArch64 again, and the seed `hidden-pointer` on
`mp_y_triple` is caught there as on RISC-V.

- The kind of a function is a `Bool`, whether its result is hidden. `Lin.Fn` records its own kind
  in `hiddenResult` and the symbols it calls at a hidden signature in `hiddenCalls`, both from
  `lower`. `hiddenCalls` replaces `cHidden` and lists Millipede callees as well as C ones, because
  on AArch64 the registers of a call depend on the callee's kind and not on whether it is C.
- The register convention gives the argument registers of each kind, `RegConv.argRegs`, from the
  optional `hiddenArgs`. x86-64 has none, so the kind changes no register there, and the SysV
  convention, which passes the pointer first and returns it in `rax`, is the word convention.
  RISC-V names the same eight registers as `args`, so the kind changes no register there either.
  AArch64 names `x8` and then `x0` to `x7`. The laws state `argRegs_ok`, `argRegs_nodup` and
  `argRegs_long` for both kinds, in place of the four laws of `args` and `hidden`.
- `SelTarget.ArgsAt`, `EntryOk`, `Realises` and `RealisesWithin` take the kind. A callee's
  realisation in `CalleesRealise` and `CalleesWithin` is at the kind its caller's `hiddenCalls`
  gives it, and `hiddenAt` says that list matches the machine's C entries only on a target with
  `hiddenArgs`, where the two kinds differ.
- Every call at a hidden signature on a target with `hiddenArgs` uses `selectCallHidden`, which
  copies no result. `hcall_runs` covers a C callee through `hccall_step` and a Millipede callee
  through `call_runs` at the hidden kind, dropping the result word, which `lower` never reads. The
  pattern now passes the words past the registers on the stack, as `selectCall` does, so the
  former refusal of a C function with a hidden result and more words than registers is gone and
  `hccall_step` on AArch64 and RISC-V reads stack words through `ArgsAt`.
- In `Link/`, `CodeSite` carries the kind, which `ProgramCode.site` takes from the symbol's
  declared signature by `ProgramCode.hiddenResult`. `canonical_realisesCore` takes the premise that
  the site's kind is the signature's, and `RealisesCore`'s `EntryOk` is at that kind. The reactor
  enters `init` and `step` at the word kind, since their result is `Unit`. The fact
  `cHidden_cCall`, that only a C entry returns through a hidden pointer, is gone, since a
  Millipede function now may.
- The kind is a `Bool` and not the signature, because the registers depend on nothing else, and
  a `Bool` keeps `SelTarget` free of Core's types.

## The LZ4 block decoder against a specification (E1)

`Examples/Lz4Spec.lean` states the LZ4 block format as plain Lean over lists. A block parses into
sequences, each with its literals, a match offset and a match length, and `Spec.decompress block
capacity` is the expansion of the sequences when they parse, each match reaches back only into
bytes already written, and the output fits. The decoder's postcondition now says that it computes
exactly this.

```lean
ensures (∀ k, result = ok k → k ≤ m) ∧ ∀ out,
  Spec.decompress (src.toList.take srcLen) m = some out ↔
    result = ok out.length ∧ dst'.toList.take out.length = out
```

- The specification parses a sequence at a time, and the decoder reads a byte at a time. The proof
  goes through a byte machine, `Decoder.step`, whose state is the decoder's variables. It has two
  layers, in `Examples/Lz4Proof.lean`. The first is plain Lean: `Decoder.rest` gives, for a state
  and the bytes left, what the specification makes of the whole block, and `Decoder.upto_rest`
  shows by induction over the bytes that each step keeps it. The second is the decoder's own
  proof, whose loop invariant `Decoder.Tracks` says that its variables are the machine's state
  after the bytes read, or that it has returned an error where the machine fails.
- The theorem is `decodeBlock.spec`, about the compiled function's normal form, and so it is
  proved in `Lz4Block.lean` with `mp prove`. The function's body is private, so no other module
  can prove a stronger postcondition of it. `Lz4Block` imports `Lz4Proof` for the lemmas.
- Each path through the loop's body has its own lemma in `Lz4Proof`, stated in the terms the
  verification conditions use, such as `tracks_write` for a literal and `tracks_match` for a
  match's first bytes. The proof normalizes each remaining goal and closes it with the lemma of
  its path, and its side conditions are linear arithmetic. The proof of `decodeBlock` runs with
  `mp.proofHeartbeats` at 600000, half as much again as the default, because its goals are many
  and their contexts large.
- The copy loops run over `0...<min e N` and break at `e`, and the invariant is asked at the whole
  range after a break or a return, so their invariants count `min pref.length e`, and an early
  return is stated as an implication from `result`.
- `subst_vars` over goals with many hypotheses about arrays of size `n` is the slowest step, so the
  proof substitutes once and turns the loop's count of iterations into two inequalities, which
  `subst_vars` leaves alone.

## The LZ4 compressor's round trip (E1)

`encodeBlock` now promises that its output decompresses to its input, for every input it accepts
and every capacity at least the input's length.

```lean
ensures ∀ k, result = ok k → k ≤ dst.len ∧
  ∀ cap, src.len ≤ cap → Spec.decompress (dst'.toList.take k) cap = some src.toList
```

- Each part of the compressor states the bytes it appends: `putExt` the bytes `Enc.extBytes`,
  `putLiterals` the token and literals `Enc.litBytes`, and `putMatch` the offset and extension
  `Enc.matchBytes`. A sticky writer may fail, so each says this only when the writer's flag is
  still set, and that the flag was set before the call.
- `read4` returns `Enc.quad`, the four bytes at a position, and `matchLength` that the bytes past
  the first four agree at the two positions over the length it returns. Equal values of `read4`
  give the first four, and the two together are the fact that a match copies bytes equal to the
  ones it replaces, which `Enc.copyMatch_take` turns into the input.
- The loop's invariant `Enc.Prefix` is stated about the parse that `Spec.decompress` runs, fused
  with its expansion: whatever bytes follow, the parse of what is written and those bytes is the
  parse of those bytes from the input before `anchor`. This needs no lemma about the parse of a
  concatenation, only that the parse of one sequence followed by more bytes is that sequence's
  output and the parse of the rest, `Enc.blockFrom_seq`.
- The decoder fails when the output would pass its capacity, so the round trip is stated at every
  capacity of at least the input's length, the form a caller with a fixed output array needs.
- `Examples/Lz4RoundTrip.lean` puts the two specifications together as `encode_decode`: a block
  that `encodeBlock` wrote decodes under `decodeBlock` to the input. It is a theorem about the
  two postconditions and needs nothing of either body.
## Goals named by their branches (V2)

- `mp_vcgen` appends to a goal's name the branches its path takes, after the part of the proof
  it falls in, so `post.find_err.else.popFront_ok` is a postcondition and
  `pre.Millipede.Lib.Map.insert.find_err.then` a callee's precondition on that path. The part
  comes first so the names of the section above stay prefixes, and a proof addresses a subtree
  of paths by a prefix and the end of a path by a suffix, as `case` and `mp_case` match names. A
  name in the middle of a path is not matched, because `loop_step` would then also address
  `obligation.loop_step`, which the proofs of loops keep apart.
- A branch's name is derived from the source. An arm of a `match` on a call's result is the
  callee's last name and the constructor, because a function often matches on several calls and
  the constructor alone, `ok`, would not say which. An arm of a `match` on any other value is the
  constructor, and an `if` gives `then` and `else`. A short form of the condition was rejected as
  hard to derive for arbitrary conditions and unstable when the condition is edited, and a label
  written by the user was not needed in the proofs listed at the end of this section. `then` and `else` are keywords, but a
  dotted name such as `post.find_err.else` is an identifier, so `case` and `mp_case` take it.
- `Meta/Branch.lean` wraps each branch of the partially evaluated normal form in
  `Branch.arm name x`, which is `x` by definition, so `denote_eq`, which holds by definition, and
  the core term are unchanged. A `match` with one arm or on several values, an `if` on a
  proposition rather than a `Bool`, such as the test of a precondition, and a branch whose type
  is not `Option` are left alone. The name is a string, as V1's are, because the code audit refuses `Lean.Name` in a term.
- `Branch.arm` is a `@[spec]` definition, so plain `vcgen` unfolds it and a proof by `vcgen` sees
  the same goals, numbered the same, as for a normal form without labels. `mp_vcgen` erases that rule and passes
  `Branch.arm_spec`, whose premise opens with the label `Branch.Taken name`, which `nameGoal`
  reads and clears as it does `Loop.Origin`. `arm_eq` is a `simp` and `grind` rule, because the
  automation of `mp def` reads `Spec.bind_ite`'s hypothesis that an `if` gave a result, and the
  branches in that hypothesis carry their labels.
- An `if` added ahead of a `match` puts the rest of the body on each of its branches, so the paths
  after it gain a leading `then` or `else`. A suffix still names them. Numbering the branches of a
  function would not have survived either edit.
- A loop bounded by `min e N` tests `e` at the head of each iteration and leaves when the counter
  reaches it, so the goals of its step take `then` for that iteration and `else` for the others.
- `mp_case` with a name no goal has lists the names the goals have, which is how a proof's author
  learns them.
- `Examples/LruCache.lean` (`Cache.put`, `touch`, `clear`, `lookup`), `Lib/Map.lean` (`contains`,
  `find`, `insert`, `update`, `remove`) and `Lib/Links.lean` (`unlink`, `pushBack`, `pushFront`,
  `insertAfter`) name their goals. `Tests/MetaBranch.lean` proves a function before and after an
  edit that adds a call ahead of its `match` and an `if` in one arm, with the same proof text.
## Public lengths of slices (L1)

This section replaces the sentences on lengths in "Labels II (G3)" and its paragraph on an
extern's result. A slice's length is public whatever its elements' label when the slice is fixed.
A slice parameter is fixed, and so is a slice of a fixed slice at public bounds. Any other
slice's length has its elements' label, as before. Noninterference states the standard form: two
runs whose public arguments agree and whose slice arguments have the same lengths give the same
public events, result and final values.

- `Cell.fixed` marks the array of a slice parameter and a fixed slice. The body reaches the array
  only through the parameter, so the check refuses a place that names it, and a write through the
  slice keeps its length. A fixed slice is equal in two runs, since its bounds are public and its
  array's length is. `Cell.seen` is the cells two related runs hold equal: the public ones and the
  fixed slices.
- `FnLabels.slices` says which parameters are slices, padded with `false`, and `slicesFit` checks
  it against the signature at each call and at the function's own entry. `ShapeAgree` is the
  hypothesis of `Noninterferes` that the slices' arrays have equal lengths. A slice parameter is
  passed a fixed slice or one of public elements, so a callee's hypothesis holds at each call.
- The join of an extern's result into its final values is gone. The bytes an extern answers for
  each exclusive parameter are as many as its type's size or its slice's length, both now public,
  so each final value lies at the same offset in the two answers. `ExclAgree` in
  `LabelSoundFn.lean` states this agreement in shape.
- The elaborator's check sees a fixed slice's length as the least label, records the slices bound
  by `let` that are fixed, and refuses a slice argument whose length is secret. A slice bound by
  `let` that stops being fixed as labels rise makes a loop walk its body again.
- A slice argument cut at bounds that are computed was bound by a `let` whose own bound held the
  `let`s of its bounds, which Core's check refuses. `genAtom` and its typed twin `trAtom` now bind
  the bounds first and the slice after them, so `f (&x[a...<a + n])` passes the check.
- Core's check does not see types, so it takes the length of a slice of a secret array as secret,
  whatever the array's type says. The elaborator's check reads the length from the type only in a
  function that releases, which Core does not check, so `checkTag` of `Examples/CtB.lean` still
  lends its secret tag, an array of eight bytes, to `ctEqBytes`. Seeing local arrays as fixed over
  Core needs the array's length kept across whole writes and calls that lend it, and was left out.
- `Examples/Aead.lean` releases no length. `putCipher` releases one byte of ciphertext and
  `tagHolds` whether a tag holds, and they are the construction's trusted functions, so
  `encryptTo`, `decryptTo`, `aeadSeal` and `aeadOpen` are checked over Core. `openRecord` in `Examples/Record.lean` takes its receive
  buffer as a slice, `&mut [Secret UInt8]`, since a slice of an array that a reference names has a
  secret length when the array is secret: the check cannot see that its length is the type's.
- A length computed from secret contents is still secret: a slice cut at a secret count has a
  secret length, and returning it as public or passing the slice to a slice parameter is refused,
  as `Tests/LabelCheck.lean` and `Tests/MetaLabels.lean` test.
## A key-value server (P1)

`Examples/KvProto.lean`, `Examples/KvStore.lean` and `Examples/KvServer.lean` hold a key-value
server with a binary protocol, the program `Millipede.Examples.Kv.kv`. `scripts/test-examples.sh`
runs it on the corpus of `scripts/examples/kv`, malformed requests among it, against
`reference.py kv`, and `Tests/Programs/Kv.lean` runs its monitor on traces.

- A frame is a big-endian length of 16 bits and a body. The body's header is an opcode, a request
  identifier of 32 bits and the lengths of the key and the value of 16 bits each, which `parse`
  reads through a read cursor as byte-order fields and checks against the body's length. A response is a
  length, a status, the identifier and a value, written through a sticky writer.
- The store is the LRU cache of `Examples/LruCache.lean`, a `Map` from the key's FNV-1a hash to a
  slot and an order of slots in `Links`, with sixteen slots of a 16-byte key and a 32-byte value. A slot keeps its key
  beside its value and a read compares them, so two keys with one hash share a slot and a read
  never returns the other key's value. `Lru.Cache` has no removal, so a deletion writes a tombstone length into the
  slot. A put, a delete and a clear go through `handle`, which is `atomic`, so a refused request
  leaves the store as it was, and the automation proves it.
- The server reads and writes one byte per extern call, `mp_readbyte` and `mp_putbyte` of
  `scripts/examples/sys.c`, so a request spans steps and is assembled in the root. Each step is four
  actions, a loop of four calls of `act`.
- `cfg` is frozen after `init` by `mp guard`, and the count of requests served is a `Mono`
  counter that a request for statistics reports.
- The protocol's monitor has the phases owed, idle, reading and closed. Its state is the function
  `phaseOf` of the root, and `act` says in its contract that the monitor moves from the phase
  before to the phase after, so conformance follows from the contract in three lines. The
  automation proves that contract. The server
  greets the client with a response before it reads, so the monitor starts owing a response.
- The extern triple gives each argument word of an extern whose parameters are all bytes, with
  simp lemmas for the bound of a byte, so an extern with a byte parameter elaborates.
- `p.Assumed` takes the contract of each extern whose class a class of `init` or `step` covers, as
  the capability check reads classes, and not only of those whose class is one of theirs. The step
  of `kv` declares `stdio` and `readByte` has the class `stdio.in`, so the exact match left the
  program assuming nothing of its reads. `Tests/MetaTraceContract.lean` checks the covering.
- A derived `DecidableEq` of a public inductive is written `deriving @[expose] DecidableEq`. The
  handler defines the decision as a function, and without `@[expose]` the module system exports
  its signature and not its body, so `decide` in an importing module is stuck in the kernel.

## Callee contracts in relations and stepping monitors (F9)

- The proof of an effectful function's `keeps` reads each pure callee that has a specification
  through `Guard.triple_of_spec`, whose postcondition is the callee's postcondition and, when it
  publishes one, its relation. A later call's precondition then follows from what an earlier pure
  call ensures, as it already did from an effectful callee's postcondition. A pure function's
  `keeps` reads its callees as before, since a partial-correctness triple asks no precondition of
  a pure call and gains nothing from it.
- A call of an effectful function gives back values that the callee's signature admits, which
  `Spec.Holds` states and `Effect.call_spec` gives. The triple of such a call, in the proofs of
  `f.spec`, `f.keeps` and `f.atomic`, says `Data.Admitted` of each value it gives back whose type has
  no `Data.Fits`, and the simp set of admission reads that hypothesis with
  `Data.admits_of_admitted` before it unfolds `Ty.admits`. `Data.Admitted` is a definition of its
  own, so `grind` sees it as an opaque fact, and the discharger finds it by `with_reducible
  assumption`. Without it a struct that holds a `usize` could not pass from one effectful call to
  the next, which was the wall `kvStep` hit after its precondition.
- A value a pure callee gives back has no such fact, because `f.spec` says nothing of admission. So
  a struct that holds a `usize`, lent to a pure function and then to an effectful one, is still not
  admitted at the second call. The tests lend a structure without a `usize` to the pure callee
  between effectful calls.
- The keeps proof carried only the relation across a join and around a loop. The section on facts
  across joins and loops below lifts this.
- `monitor_step` of `Millipede/Meta/MonitorStep.lean` rewrites a monitor's run over a list of known
  events into one step per event, with `Monitor.run_cons`, `run_nil` and `run_append`, and the
  dsimproc `reduceMonitorStep` unfolds the step of a constant monitor into the function its
  definition holds. It leaves the constant folded elsewhere, so a run over an earlier call's events
  still matches that callee's postcondition. The automation of an effectful function runs it on
  every goal before `grind`, and `run_nil`, `run_cons` and `run_append` are `grind` equations, so
  `grind` joins the runs over the events of two calls. What the monitor reads of the root, such as
  `phaseOf` and the phase functions, is given to `grind` by `attribute [local grind =] … in` before
  the definition.
- `grind` alone does not step a monitor whose step is a field of a structure instance, because it
  does not reduce a projection of a constructor applied to further arguments, and an equation
  `(Monitor.mk s f).step = f` is not a valid pattern for it. So the step is unfolded by `simp`
  before `grind` runs, rather than by a `grind` lemma.
- With these, the automation proves `act`, `kvStep` and `kvInit` of the key-value server, which
  needs no lemma about the monitor's moves.

- `Phase.exits` replaces an equality of phases in the monitor, because the derived `DecidableEq`
  of a public inductive does not reduce in the kernel of a module that imports it.
## The LRU cache refines its model (E3)

- The model of `Examples/LruModel.lean` is a list of entries, each a key and a value, from the
  least recently used to the most, with `Model.get`, `Model.put` and `Model.run` over requests
  `Op`. Keys and values are natural numbers, because a contract reads a word as the number it
  stands for, so the cache's contracts and the model meet without conversions.
- The abstraction `Cache.view` of `Examples/LruRefine.lean` reads the entries of the slots in the
  order. What `Cache.get` gives hides the order, so the contracts of `Cache.lookup` and
  `Cache.put` each carry the conjunct `Cache.Placed c c' (c.slotFor k) k v`: the slot
  `Cache.slotFor` picks holds the key and the value and moves to the back of the order, and every
  other slot keeps its entry. `Cache.touch` also ensures its keys and its order, and a lookup that
  gives `err` leaves the cache as it was. The conjunct speaks only of slots, so `LruCache` does
  not import the model, and `LruRefine` holds the facts that turn a moved slot into a moved
  entry, among them that the slots of the order hold distinct keys. The proofs of `put` build the
  conjunct in `Cache.Inv.fill`, `Cache.Inv.evict` and the case of a cached key.
- `lruStep`'s contract states the model, `Served r r' 4`, because a step's normal form is sealed
  and its contract is all a later proof sees, so `LruServer` imports `LruRefine`. Its loop
  states `Served` for the requests done in an `invariant` clause, and `Served.put` and
  `Served.lookup` close the two paths of the body.
- The program has no externs, so its trace is empty and says nothing of its answers. The run is
  stated over a fold of the step function, `serveBatches`, which places each batch in the inbox
  before a step, and gives the outboxes. `lruInit` ensures that no key
  is cached, which `Cache.clear_view` turns into the empty view, so `lru_refines` starts from the
  empty model.
- The server writes 0 for a miss and for a put, so the theorem compares each answer with the
  model's through `getD 0`, and a cached value of 0 is indistinguishable from a miss in the
  outbox, as it is in the program.

## The time to elaborate the examples (E5)

- A profile of the six slowest example modules puts most of their time in the automatic proofs
  of `spec`, which run `vcgen` and then `grind` on each goal, in the bridges that prove `safe`
  and `contract` from `spec`, in waits for the kernel, and in the partial evaluation of `mp def`.
  The partial evaluation and the `spec` proofs are kept as they are, because their results are
  stored in `scripts/meta/generated.txt` and in the proofs that later modules read.
- `checkSealed` checks a proof in a kernel environment in which the bodies of the module's other
  functions are opaque. It builds that environment from the environment just after the imports,
  adding without checks only the constants of the file that the proof uses through their types
  and values. The file's checked environment would wait until the kernel had checked every
  declaration added so far, and those checks run one after another in the background, so a
  proof of a few milliseconds could wait five seconds. The kernel still checks the proof in the
  sealed environment and each added constant when the file adds it, so no check is dropped.
- A check that fails in that environment is done again in the file's checked environment, with
  the same bodies opaque, which holds every constant of the first. So a proof is refused exactly
  when the checked environment refuses it, and only a refusal waits. A lemma that Lean realizes
  on demand, such as the splitter of a plain definition's `match`, can use auxiliary constants
  that the elaborator's environment does not find but the kernel's holds, and without the second
  check such a proof would be refused. `Tests/Meta.lean`'s `smallFirst` is one.
- The bridge proves at each call that the arguments fit the callee's Core types, by `simp` and
  `grind` from the callee's precondition. The first proof of a module that needs this fit for a
  callee `g` proves the private theorem `g.admits_mp`, that arguments meeting `g`'s precondition
  fit its signature, with the same tactic through `tryProve`, and every later call cites it. The
  theorem mentions only `g`'s precondition and signature, so `checkSealed` checks it with every
  body sealed. A generic callee has no such theorem, and neither has a callee whose theorem
  fails, so the calls of those prove the fit at the call.
- The automatic attempt at `spec` runs `grind` with `verbose := false`, so a failure reports the
  goal left without `grind`'s diagnostics. The diagnostics of the failed attempt at
  `Examples/WireA`'s `putBytes` ran to 7 MB and took 85 s to print, more than half of that
  module's time. A written proof that replaces the attempt is unaffected.
- Every module of `MillipedeLib` and of the examples loads the library's shared object as a
  plugin, so none of them starts until the whole library is compiled and linked, about 245 s
  into a clean build. After that the longest chain of imports runs through `Examples/Lz4Block`,
  `Lz4Frame` and `Lz4` to the test of the LZ4 program, and `Lz4Block` takes four fifths of it,
  most of that in the written proof of `decodeBlock`. The next longest runs through
  `Examples/WireA`, `KvProto`, `KvStore` and `KvServer`.
## Hypotheses named by the source (V3)

- `mp_vcgen` names the hypotheses of each goal after the source: a callee's postcondition
  `h_find` after the callee's last name, the equation of a `match` arm or the test of an `if`
  `h_find_ok` or `h_then` after its branch, and the function's own precondition `h_pre`. Naming
  a result after the callee rather than the bound variable was chosen because a `match` on a call
  binds no variable, and the callee is also what V2's branch names already use.
- A name that comes again on one path is numbered from its second time on, `h_find_2`. Numbering
  from the first occurrence changes a name only when an edit adds a call of the same callee or a
  branch of the same name ahead of it on that path. Shadowing the earlier hypothesis instead would
  have kept the latest name stable but left the earlier one unreachable.
- `Meta/VcNames.lean` finds the names in the local context that `vcgen` builds, so the normal form,
  `denote_eq` and the core term are unchanged and no new label is added. A branch's condition is
  the hypothesis directly before its `Branch.Taken` label when that is an equation or a negation;
  a postcondition is a hypothesis whose head is `f.Post` for a Millipede function `f`.
- The names change no hypothesis's type, so `simp` and `grind` see the goals they saw before. A
  rewrite of each test `decide p = true` to `p` was tried and dropped: it sent the `grind` calls of
  the LZ4 encoder's proofs past their heartbeats, since `grind` instantiates far more lemmas from an
  inequality than from a `decide`.
- `mp_vcgen` closes a goal with a hypothesis `False`, or with a hypothesis and its negation as the
  same term, because each ported proof began or ended with `contradiction` for the goal where the
  precondition's test fails. The check is syntactic because `contradiction` on every goal of the
  LZ4 encoder used up the heartbeats of its proof.
- Hypotheses that `vcgen` leaves anonymous for other reasons stay anonymous: the facts of a bound
  check on an index, the values a `match` arm binds and the final values of `&mut` arguments.
- `Examples/LruCache.lean` (`Cache.touch`, `lookup`, `put`), `Lib/Map.lean` (`contains`, `find`,
  `insert`, `update`, `remove`), `Lib/Links.lean` (`unlink`, `pushBack`, `pushFront`,
  `insertAfter`) and `Examples/LruServer.lean` (`lruStep`) use the names, with no hypothesis
  fetched by its type from a callee's contract. The proofs of `Links.splice`, `popFront`, `front`
  and `clear`, of `Ring`'s `peekFront`, `pushBack` and `popFront`, of `Pool8.free` and of the twelve
  byte-order accessors of `Lib/Bytes.lean` moved from `vcgen` and goals numbered `vcN` to
  `mp_vcgen` and named goals.
- A proof that bound anonymous hypotheses by position with `rename_i` breaks when some of them
  gain names. `Examples/Aead.lean` (`macTag`, `putTag`, `aeadSeal`, `aeadOpen`) and
  `Examples/Poly1305.lean` (`polyPadded`) now cite their callees' postconditions and the tests of
  their branches by name, and bind the rest with shorter `rename_i` lists.
## Bulk input and output, files and sockets (X1)

- An extern passes a byte slice as the word of its address and the word of its length, and Core
  passes it as its length word and its bytes. `mp extern` accepts scalars and byte slices as
  parameters. The triple it proves of such an extern states the event exactly: a system call
  reads the bytes of its shared slices and a C function those of all its slices, and an exclusive
  slice afterwards holds `Core.layBytes old out`, the answer's bytes from its front and its old
  bytes past them. Any run of bytes is an array of bytes, so the call is never stuck on what the
  answer writes. The lemmas of `Core/ExternBytes.lean` evaluate the call by `simp` without
  unfolding the layout of an array.
- `read`, `write` and the other bulk externs state no contract. A contract is an assumption about
  the world that the ledger lists, and the triple already says which bytes the event carries and
  which bytes the slice holds afterwards. What a contract could add about the answer, that a count
  is at most the slice's length, is a comparison the program makes at run time in any case,
  because Linux answers an error as its negated number. A count is a `usize` and a descriptor a
  word, and a contract's result may not be a `usize`, whose number differs with the width.
- `SyscallSpec.linux` models `read`, `write`, `close`, `socket`, `connect`, `sendto`, `bind`,
  `exit` and `exit_group`. `linuxBufferSlots` gives each its number of argument words and the
  argument of each buffer's address, the length being the next argument, and whether the call
  writes it. `SyscallSpec.linuxAgrees` refuses a signature whose slices are not those slots, and a
  slice passed to any other system call. AArch64 and RISC-V translate the new numbers to the
  generic table's.
- `openat` and `recvfrom` are C functions, `mp_open` and `mp_recvfrom` of
  `scripts/examples/sys.c`. `openat` reads a path ended by a zero byte, and `recvfrom` writes the
  length of the sender's address through a pointer, so neither passes its buffers as an address
  followed by a length. `mp_open` copies a path of at most 255 bytes and ends it with a zero byte.
- A program reads its command line from `/proc/self/cmdline`. This needs no change to the
  process's start, to the loader model or to the reactor's semantics, and the arguments reach the
  program as the answer of a `read`, an event like any other. It is Linux only, and
  `Lib/Args.lean` reads the first 4096 bytes.
- x86-64 passes a system call's fourth argument in `r10`, a scratch register, which a parallel
  move may not name. `syscallSetup` moves the number and the arguments into `rax`, `rdi`, `rsi`,
  `rdx`, `rcx`, `r8` and `r9` at once and then copies `rcx` into `r10`. The kernel overwrites
  `rcx` anyway.
- A loop of `writeAll` states its offset in an `invariant` clause, which keeps the world as the
  loop's first world followed by its events, as F10 made it. A slice of a type that fits is
  admitted whatever computed it, by `Effect.admitsPassed_slice`, and `grind` is given
  `Effect.pow_bits_ge` and `toNat_le_u64`, so that an offset no larger than a slice's length is a
  word and a computed word is admitted.
- `Lib/Io.lean` keeps each buffer as an array beside its state, because a slice is taken of an
  array variable or of a reference parameter, and an effectful function may not take an
  exclusive slice. The counts of `Input` and `Output` are words, because a structure with a
  `usize` field has no `Data.Fits`, and the automation does not show that such a structure is
  admitted when it is passed to an effectful callee.
- `sums` is a program of ten modules. Each is compiled alone, the link reads their objects and
  interfaces and takes about two seconds, and an edit of the body of `fnvUpdate` rebuilds
  `SumFnv` alone, in about five seconds. Nothing broke at that scale.
- A bulk event has the shape of every other event, so `monitor_step` steps a monitor over it
  unchanged. `echoProtocol` of `Examples/UdpEcho.lean` reads the events of a step by their names.
  A clause over the length of a send's bytes, which the triple of `sendto` gives as the bytes of
  its two slices, made the automation of `echoOnce` run for more than ten minutes, so the
  protocol does not read the bytes.
- The ledger of every program says `system calls: none`, because `Build.ledger` leaves the list
  empty and no caller fills it. Filling it needs the system calls of each unit in its record, as
  the C functions are in `cImports`.
## DEFLATE and gzip (D1)

- `Lib/BitCursor.lean` reads bits least significant first, as DEFLATE packs them, from a byte
  cursor into a 64-bit buffer `BitBuf`, and its flag `ok` is sticky like a writer's: a read past
  the end clears it and gives zero bits, so a decoder checks the flag once a part instead of after
  every read. `BitOut` is the writer's side and keeps fewer than eight bits between calls, a ghost
  field that its `put` needs to emit whole bytes in a loop of five.
- A Huffman code of `Examples/Huffman.lean` keeps the counts and the symbols of a canonical code,
  as zlib's `puff` does, and a table of 512 entries for the first nine bits. The table is filled
  by calling the slow decoder `search` on each nine-bit value, so the fast path agrees with the
  slow one by construction, and a code longer than nine bits falls back to `search`.
- `inflate` does one part a call: a block's header, a run of stored bytes, or one literal or
  copy. The caller's loop refills the input and moves the window, so every function has a
  bounded body, and its precondition names only the room in the window, never the input.
- The decoder's state is split into the records `Block`, `Codes` and `BitBuf`. One record of
  fourteen fields made each goal carry all of them, and the module took three minutes to
  elaborate; split, each function sees only the records it changes.
- Loops over the code lengths take their bound from `min n 288` or from a table made by
  `mp table`, never from a literal loop of hundreds of iterations, whose unrolled goals take
  minutes.
- The reader of `Examples/Gzip.lean` stops a step while fewer than 1024 bytes of input remain and
  the input has not ended. The longest part it reads at once is a dynamic block's header, of
  about 570 bytes, so a part never sees the end of the buffer unless the file ends there.
- The window holds 98304 bytes, the 32768 a distance may reach back and 65536 of new output. A
  step writes at most 65536 bytes, which is what one call of the CRC-32 of `Examples/Udp.lean`
  covers, and then slides the last 32768 bytes to the front.
- One bit cursor reads the gzip header, the DEFLATE stream and the trailer, so the bits after the
  last block are not lost to a second reader, and a file of several members decodes member after
  member with no bytes pushed back.
- The compressor of `Examples/Deflate.lean` writes fixed-Huffman blocks of at most 65535 input
  bytes with matches from a hash table of 16384 heads, and falls back to a stored block when the
  fixed block is larger. It reuses `Lz4.read4` and `Lz4.matchLength` of `Examples/Lz4Block.lean`.
  Its output is about half again the size of `gzip -6`'s, and `gzip -dc` reads it.
- The step of the program `gunzip` copies its output into a buffer and writes it in a loop
  indexed by a counter, because a loop that calls an extern with a computed index leaves goals on
  the world that the effect tactics do not close.
- The names `build`, `flags`, `from` and `step` are keywords of the embedding, so the functions
  and fields that would carry them are named `fromLengths`, `flg` and `base`.
- The seeded link of `scripts/test-examples.sh` replaces `verdict`, the comparison of the trailer
  with the CRC-32 and the length of the output, with one that accepts every trailer, and some
  corrupted copies of a gzip file must then be accepted, which shows that the test reaches it.
## The key-value server answers as its model does (E4)

- The model of `Examples/KvModel.lean` builds on the LRU model of E3: 16 entries whose keys are
  the words FNV-1a gives, each binding the key's bytes, of at most 16, to a value of at most 32,
  or to a tombstone after a delete. Two keys with one hash share an entry, as they share a slot in
  the store, so a read of a key whose hash another key holds is a miss, and a write gives the
  entry to the newer key. The model states the collision, so the refinement needs no assumption that hashes
  differ.
- The store refines the model through `Store.view`, which reads the cache's view of E3 and the
  slots' bytes. The contracts of `hashKey`, `keyEq`, `Store.get`, `Store.put`, `Store.del` and
  `handle` gained conjuncts in the model's terms, and no other contract changed. `handle` states
  the model only under the limits 16 and 32, the configuration `init` sets, because the model
  fixes them.
- `parse` and `parseFrame` state the model's `decode`; their proofs are by hand, since `grind`
  does not follow a loop's prefix of a slice. `feed` states its fields, and the separate lemma
  `feed_input` reads them as the model's `Input.feed`, because `grind` did not prove the equation
  of `Input` directly.
- The wire is a second monitor, `Spec.wire` of `Examples/KvWire.lean`, whose state is the model,
  the place in the stream of requests and the bytes owed, rather than a fold over the whole trace,
  so each contract states one step of it as `protocol`'s conjunct does. `wire_stream` turns a run
  of the monitor into the statement over the trace: the bytes written, followed by those owed, are
  the greeting and the encodings of the model's responses to the frames of the bytes read.
- `act`, `kvStep` and `kvInit` keep F9's automation. `act` needs `grind` patterns on two lemmas:
  `Io.owed_next` with the multi-pattern of two `Io.owed` terms, since an equation would unfold the
  bytes owed one byte further at each instance, and `feed_input` on `feed.Post`. `greet` is proved
  by hand, because `grind` does not evaluate the three bytes it writes.
- The monitor starts from the count of requests the root holds when `init` runs, which `setup`
  does not reset, so `kv_serves` quantifies over it, and `wire_run` says the monitor's step does
  not read it.
- `Examples/KvServes.lean` gives the theorem over the compiled program's trace, `kv_serves`, with
  its own trace invariant through `TraceObligations.ofReactor`, alongside `kv_conforms`.
## The AEAD meets RFC 8439 (E2)

- The contracts of `Examples/Aead.lean` state the functions of `Examples/Rfc8439.lean` directly.
  A key and a nonce enter the specification as `fieldBytes`, the bytes of their fields of four in
  order, and `fields_words` turns what `keyWords` and `nonceWords` ensure into the
  specification's words and their bound of `2^32`.
- `macTag` also ensures that the tag's words are below `2^32`. `aeadOpen` compares the tag word by
  word with the words of the bytes received, and the comparison matches the comparison of bytes
  only for words of 32 bits, which `tags_match` states.
- `aeadOpen`'s contract has two halves. When it gives `ok n`, `n` is the ciphertext's length and
  the specification's opening is the first `n` bytes of `out`. When it gives `err`, an input is
  too long, `out` is too short, the tag is not 16 bytes, or the specification's opening is
  `none`. For inputs of the right sizes, the two halves say that `aeadOpen` gives `ok` exactly
  when the tag matches. The contract does not repeat that `err` leaves `out` as it was, because
  an atomic function's postcondition already holds it.
- `Examples/AeadProof.lean` proves the round trip at the level of the specification, for a key
  of 32 bytes and a nonce of 12, and joins it to `aeadSeal`'s contract, so the bytes `aeadSeal`
  writes open to its plaintext.
- `putTag` writes the four words with `putWord` and is proved by rewriting along the chain of
  windows and slices that the four calls leave, because `simp_all` on that chain does not
  terminate.
- A proof that passes a lemma's list arguments as `_` and lets an equation between lists fix them
  can send the unifier through the definitions of `List.map` and `encryptWords` until it reaches
  the recursion limit, so the proofs of `aeadSeal` and `aeadOpen` give those arguments.

## WireGuard's primitives: BLAKE2s, HKDF and X25519 (C3)

- BLAKE2s holds a word of 32 bits in a `UInt64`, as ChaCha20 does, and calls `rotl32` of
  `Examples/CtA.lean`. Its functions are generic over a label, so one hash serves a transcript,
  which is public, and a key, which is secret. The message schedule is an `mp table` of bytes,
  and `round` reads each entry masked to four bits, so the bound of an index into the block is
  a fact about the mask rather than about the table.
- A slice parameter's length is public, and a slice of a secret array has a secret length, so a
  secret computed inside the hash cannot pass as a slice. `hashInto` takes the message as an
  array of up to 128 bytes, which holds a padded key or the inner hash of HMAC, followed by a
  slice that the caller gives. The keys of `mac`, `hmac` and the key derivation are arrays of 32
  bytes for the same reason.
- A message is at most 65536 bytes, the largest datagram of UDP, because the loop over blocks
  needs a bound known before the program runs.
- `compress` ensures RFC 7693's compression function of `Examples/Rfc7693.lean`, through `mix`
  and `round`. The loop over blocks, the padding and the loading of bytes are tested against
  `hashlib` and checked on the RFC's vector, and are not proved against the specification.
- WireGuard's key derivation gives one, two or three outputs, `kdf1`, `kdf2` and `kdf3`, each
  of 32 bytes, from a chaining key of 32 bytes and an input of up to 32, which covers its uses:
  a key from X25519, a pre-shared key, and the empty input.
- A field element of X25519 is ten limbs of 26 and 25 bits in words, because Millipede has no
  product of 128 bits. A product of two limbs below `3 * 2^26`, times 38 at most, sums to below
  `2^64` in a column, so a sum or difference of two reduced elements goes into a product
  without a carry first. A difference adds twice the prime limb by limb, which keeps each limb
  from going below zero.
- `feCarry`, `feMul`, `feMulA24`, `feAdd` and `feSub` ensure their numbers modulo the prime,
  with the bounds on limbs that the next operation needs. The product's proof is E2's for
  Poly1305 with ten limbs: the columns are exact on words, and stand for the product modulo the
  prime by an identity that `grind` proves in a few seconds. The inversion, the encoding and
  decoding of bytes, and the ladder are tested against OpenSSL and on RFC 7748's vectors, and
  are not proved against `Examples/Rfc7748.lean`.
- `ladder` takes the number of bits as a parameter, which `x25519` gives as 255. With the
  constant bound `0...<255` in `x25519`'s body, the kernel ran out of depth on the proof that
  the body agrees with its Core term, and on the body's equation lemmas. On a body that reads an
  array, that proof's time grows with a constant number of iterations, but not with a bound
  that a `min` with a parameter gives.
- The field operations are their own module, `Examples/Field25519.lean`, so that the ladder
  elaborates without them.
- `releaseKey`, which `publicKey` calls, releases the bytes of a public key, and `isZero`
  releases whether a shared secret is zero, which WireGuard refuses. They are the only uses of
  `declassify`, and each is a small function of its own, because a function that declassifies is
  trusted rather than checked by the Core label check.
## Two-party protocols (S1)

`Millipede/Meta/TwoParty.lean` derives the protocol of each party of a two-party protocol from one
global monitor. `Examples/KvProto.lean` states the key-value protocol as `kvGlobal`, the server's
`protocol` and the client's `clientProtocol` are its two projections, and `Examples/KvClient.lean`
is a client that conforms to its projection. `Examples/KvSession.lean` couples the two, and
`scripts/test-examples.sh` runs the client against the server over pipes.

- A `Trace.Monitor` reads letters of any type, `Event` unless its second parameter says otherwise,
  so a global protocol is a monitor over `Msg`, a direction and a letter. `Monitor.comap` pulls a
  monitor back along a map that gives each letter of another alphabet as a list of the monitor's
  letters, or `none` for a letter it refuses. A list lets one event of bulk I/O stand for many
  bytes.
- A port reads an event of either party as the letters it sends and receives, and
  `Monitor.project` reads a send of the server or a receipt of the client as a message to the
  client, and the other two as a message to the server. The server and the client of the
  key-value protocol call the same externs, so one port, `kvPort`, serves both, and their protocols
  differ only by the role.
- The end of a party's input and the close of its output are different letters, `Chunk.eof` and
  `Chunk.close`. A projection constrains what a party sends, but a party reads whatever the world
  answers, so its projection must accept every answer where it reads, or no program conforms for
  every oracle. The server may not close in the middle of a response, yet the client sees the end
  of its input there if the server fails, so `kvGlobal` accepts `eof` to the client in every phase
  and `close` from the server only between frames. Bytes need no such care, since the phases count
  a frame's bytes whatever they are.
- `protocol` accepts exactly the traces the monitor it replaces accepted, and the automation proves
  `act`, `kvStep` and `kvInit` of the server without a change to them. `reduceMonitorStep` unfolds a
  projection's step to the global monitor's run over the port's letters, with the port's definition
  unfolded at the event, and `monitor_step` pushes the run into the port's branches and steps the
  global monitor. A `match` under `Option.map` stays folded, so a port branches with `if`, and
  `kvPort` tests the length of a write's arguments rather than matching on them.
- The coupling needs three conditions. In each state of the global monitor only one party may send
  data, `OneSpeaker`; after an end no data passes, `EndsFinal`; and the channel delivers each
  direction in order, so that the data one party received is a prefix of the data the other sent,
  `InOrder`. Then one party's view of the data is a prefix of the other's, `comparable`, and the
  longer view holds every message either party sent, so the global monitor accepts it,
  `project_coupled`. The condition is on reads: what a party reads is a prefix of what the other
  wrote, and not the other way round.
- `InOrder` says nothing of time, so without one speaker it admits two views in which each party
  receives a message the other sends only after receiving its own. `OneSpeaker` rules that out,
  since both parties then speak in turn from the same state.
- The coupling of the whole streams, ends included, is false for the key-value protocol. After the
  response to a request to quit, the server may close while the client sends another request, and
  `Tests/Programs/KvSession.lean` shows that `kvGlobal` refuses both orders of the close and the
  byte. So `kv_coupled` merges the bytes and leaves out the ends, which may race. A protocol in
  which only one party may close in any state would need no such restriction.
- The client follows each frame with a `Frame` count of the bytes that pass, moved by `track` on
  each byte it writes or reads, so its phase is a function of its root, as the server's is, and
  the automation proves the contract of its `act`. It checks each response against the one
  `respond` of `KvProto` writes for it and exits with 1 when one differs. The shape of the client
  follows from what the automation proves. The state of the connection is a `Conn` apart from the
  root, because `act` may pass a structure to an extern call only if no pure call has changed it
  first, and the pure `receive` and `sent` move a `Conn` by one byte after the extern call. Every
  `usize` field has a ghost bound, which admission needs. The bodies are straight-line with `if`
  expressions, since facts are lost where an `if` statement's branches join, and `greet` is split
  from `setup` because `grind` times out on a dozen nested field assignments.
  `scripts/examples/kvpair.py`
  relays the bytes between the two programs and checks the server's output against the reference
  for the client's requests; a byte it flips in a response must make the client exit with 1.
## Facts across joins and loops of effectful functions (F10)

- A join gives the code after it the hypothesis that names its result, in `f.keeps` as in
  `f.spec`. `Guard.bind_ite_tracks` and `Guard.bindJoin_tracks` take that hypothesis beside the
  tracked relation, and the proof of an effectful function's `keeps` hands `grind` the facts that
  read a callee's postcondition from an equation `g … = some r`, as the proof of its specification
  does. A join is still verified once, and the hypothesis keeps every fact its branches give,
  rather than only those common to both, because `grind` reads it per branch.
- The fact that a call of an effectful callee meets its postcondition asks of the arguments what
  `grind` can show after a join: the callee's precondition, each size below `2^32`, and
  `Data.Admitted` of each value whose type `Guard.Admits` reads as admitted. Its proof derives the
  call's admission from these. When that proof fails, the fact asks for the admission itself, as
  before.
- What a join or a loop that calls the world gives back is admitted, which `Guard.Admits` states
  per type: a structure, an enum or an array without `Data.Fits` is `Data.Admitted`, and any other
  value, a size among them, meets nothing, since a precondition bounds each size a callee is
  passed. `Tracks` of the run's width is that fact of a state whose first part is the world, so it
  says nothing of a loop that does not call the world, whose state a body may build without a
  call. `mp_admitted_args` states it of the function's own arguments, from the hypothesis that they
  fit its signature, so a loop or a branch that passes an argument on unchanged meets it.
- A loop with an `invariant` clause is read with `Guard.runWith_tracks`, the clause conjoined with
  the tracked fact, in an effectful function's specification and `keeps`. A pure function's `keeps`
  has no precondition to establish a clause from, and reads no contracts, so it reads the loop with
  `Guard.runWith_only`, which tracks the places lent in place of the clause.
- A loop that calls the world names `events` in its clause, the events since the loop began, as a
  contract names a call's. Its invariant states that the world is the loop's first world followed
  by them, whether or not the clause names them, so the code after the loop knows the world it
  gives back, which the specification's postcondition needs.
- The conjuncts of such a clause that name the events come last, after an existential over them,
  and `f.keeps` reads the loop with `Guard.runWith_forget`, which drops them. No precondition names
  the world, and `grind` took over fifteen minutes on the monitor's run in `kvStep`'s clause where
  the proof without it takes seconds. The normal form does not read a loop's invariant, so any
  invariant is sound for it. `vcgen` takes one rule for every loop with a clause, so a function
  with a clause loop that does not call the world keeps the whole clause in `f.keeps`.
- `kvStep` of `Examples/KvServer.lean` performs four actions in a loop whose clause carries the
  root's well-formedness, its frozen configuration and the monitor's run over the events so far,
  and the automation proves its contract and its `keeps`. `Tests/MetaEffectRelation.lean` moves a
  cursor that holds a size after a join and in a loop.
- A struct that holds a `usize` and comes back from a pure callee is still not admitted at a later
  effectful call, since `f.spec` of a pure function says nothing of admission and a struct built in
  the body has no `Data.Admitted` either. Stating admission of a pure function's results needs the
  fact that every value of a run fits its type, which is the open work H3 names.
