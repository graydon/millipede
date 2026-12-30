# Decisions

This file holds the standing rules that every change to Millipede keeps, each with its reason. The
owner's own decisions are in `doc/agents/DECISIONS.md`. The rules follow the design criteria: keep
it simple, do what a C compiler would do, and preserve modularity.

The notes on each feature, what holds now, its limits and what turned out false, are in
`doc/decisions/`, one file per area:

| file | what it covers |
|---|---|
| `elaborator.md` | the verified translation, the shape of normal forms, the proofs `mp def` attempts, sizes in proofs, loop invariants and the names of goals and hypotheses |
| `types.md` | ghost data, type indices, linearity, units, accessors and aliases, slices, readers, writers and layout descriptions |
| `generics.md` | generic functions and structures, how instances are compiled and linked, and the containers |
| `effects.md` | effectful normal forms, extern contracts, effect sets, capabilities, event budgets, monitors, two-party protocols, guarded places and failure atomicity |
| `labels.md` | labels, label variables, lengths of slices, the label check over Core and its proof, and constant-time mode |
| `costs.md` | how declared costs are computed, how callees are charged, and costs in the sizes of the arguments |
| `compiler.md` | the checks of the compile and the link, the inliner, the scalar operations, `lower` and its memory model, and the premises of the headline |
| `backends.md` | the shared backend layer, each target, object formats, operating systems and results through a hidden pointer |
| `io.md` | byte slices through externs and system calls, files, sockets and buffered I/O |
| `examples.md` | the larger example programs: what each proves and what is only tested |

A new decision goes in the matching file under `doc/decisions/`, stated as what holds now. A rule
that later work must obey goes in this file.

## Modularity

Millipede compiles strictly one module at a time, and a caller sees a callee only through its
declaration. Every phase keeps this, and multi-module programs stay in the gate.

### Units and interfaces

- A module compiles to a `CompiledUnit`, which holds its object and its interface: the declarations
  of its exports, `Core.Decl`, with symbol, signature, cost and stack bounds and inline body. The
  compile of another module and the linker read only units, as a C compiler's object file and
  header.
- `f.core` and every proof are private, and no command defines a constant that holds a module's
  bodies. The normal form is noncomputable, equation lemmas and lemmas that proofs make on demand
  are private copies, and every generated declaration records the three standard axioms. So a body
  edit leaves a module's public `.olean` unchanged and rebuilds no importer.
- Whether a function's `spec`, `safe` or `contract` theorem is proved is part of its interface,
  because callers cite them, so a body edit that changes a proof's outcome rebuilds importers.
- Each function's cost model comes from the types it names, its inline callees included, so an edit
  of one body never changes another function's declaration. The inliner is handed imported bodies
  marked `inline` and small concrete private bodies from the same module.
- The constants that hold a function's bodies are named after the defining module, so a check run in
  a file that sees an imported private part finds them.
- Programs written in Millipede, the library and the examples, are not precompiled, because Lake
  rebuilds every importer of a precompiled module when one of its bodies changes, and their normal
  forms cannot run anyway. The compiler library stays precompiled, as the owner asked.
- The compiler is compiled into two shared objects rather than one for each module, so the C
  compiler runs beside the elaborator instead of between a module and its importers.
  `MillipedeElab` holds the modules the elaborator runs or cites and every module they import, and
  each module of a program loads its shared object, so a program waits only for those modules.
  `Millipede` holds the rest of the compiler and its proofs, which the tests load. `lakefile.toml`
  lists the modules of `MillipedeElab`, and a module one of them imports is added to the list,
  because otherwise the two shared objects need each other and Lake reports a cycle.
  `scripts/test-elab-lib.sh` names any import that breaks the list.
- `mp` commands run only in modules without `import all`. Linking reads objects in a separate
  link-only file that is not a module.
- The theorem of one function assumes of the program only that the symbols the function calls
  realise their declarations, and concludes the same of its own symbol, `ProgramCode.Realises`. The
  theorem of one module assumes only facts about its own symbols and the declarations it is compiled
  against, so an earlier module's conclusions discharge an importer's premises. `Link.unitBuilt` is
  about one module's compile and `Link.programBuilt` only about how the link and the loader place
  each module and the reactor. The modularity patterns refuse a premise about every symbol of the
  program, and `Millipede/Tests/LinkScope.lean` pins the statements.
- The elaborator's registries keep an imported entry only when it comes from the module that owns
  it: a unit from the module of that name, a declaration or contract record from the module that
  defines the function's `f.sig`. So no module can forge another's interface, bounds or contract.

### What a proof may cite

- A proof that `mp def` or `mp prove` accepts may cite another Millipede function only through its
  contract theorems as `mp` recorded them, name and statement checked, or through a statement that
  holds by definition with every other body sealed. This holds for local and imported constants
  under any name. Once a function's own proofs are done, its body is sealed from later proofs of its
  module, as from importers (DECISIONS 17).
- An imported definition is judged by its visible value as well as its type, with two exceptions:
  `g.Agrees : FnMeaning → Prop` and `g.coreSpec : Core.Spec` as `mp def g` made them in `g`'s own
  module and recorded in the owned contract registry. A definition of either name that `mp` did not
  make is judged like any other. Both name `g` but nothing of its body, and every caller's
  `denote_eq` takes `g.Agrees` while its `safe` and `contract` read `g.coreSpec`, so a call to an
  import is proved exactly as a call within the module. `scripts/test-multimodule.sh` checks both
  sides.
- A structure or inductive whose fields mention another Millipede function counts as a statement
  about that function, so a proof cannot reach a body's consequence through a projection. This is
  conservative.
- `checkSealed` caches, for one file, the imported constants that passed, in a non-persistent
  extension that is never exported and goes back with the environment when a command fails. It holds
  no constant of the current module, no private constant and no `Agrees` or `coreSpec` exemption. It
  is keyed on the imported functions `mentionedFn` looks for, which are fixed for a file, and
  `mentionedFn` records that a constant mentions nothing only once its search is complete, so a
  verdict does not depend on the order of the walk.
- `checkSealed` checks a proof in a kernel environment built from the one just after the imports,
  with the module's other bodies opaque, adding without checks only the file's constants that the
  proof uses. No check is dropped, because the kernel checks each of those constants when the file
  adds it, and a proof refused there is checked again in the file's checked environment with the
  same bodies opaque, so a proof is refused exactly when that environment refuses it.
  `doc/decisions/elaborator.md` gives the reason.

### Values fixed before the program runs

- A value that must be known before the program runs, such as an array's length, a constant used as
  a literal, the bound of `min` or a written cost, is evaluated with every definition unfolded,
  which sees through the seal on a body. `reduceStatic` therefore refuses a value whose constants
  reach a function's normal form or Core term. This is conservative.
- No tactic block is part of `mp def`, `mp extern` or `mp program`: `by`, `show … by`, `‹t›` and
  `by_elab` are refused anywhere in the command, because a tactic in a type, a length, a cost or a
  contract can unfold an earlier body and leave only the numeral it chose. The terms are also
  elaborated with every body sealed at every transparency, `withSealedBodies`, but the seal alone
  does not suffice, since `decide +kernel` reduces in the kernel. Elaborating in the public view
  would refuse the private definitions that sizes and costs may name. Lean's own term elaborators
  still run fixed tactics, such as the bound proof of `a[i]`, which choose no value.
- A type's indices are reduced in the public view, so the defining module and its importers compute
  the same index; an index naming a constant private to its module is refused. Array lengths, costs
  and literal constants are numbers, evaluated in the module's private view.
- A type's linearity and layout are its own module's. A type is linear when its module declares
  `T.instLinear`, read by name and module rather than by instance search, so an orphan instance
  neither makes a type linear nor, erased, makes one plain. The `Data` instance of a type must be
  declared in its module, so a higher-priority orphan cannot change the layout importers read.
  `deriving Data` and `deriving Linear` are refused outside the type's module, the scanners refuse
  `[-instance]` outside `Millipede/Meta/`, and the code audit refuses an instance of `Linear` or
  `Data` outside its type's module. The derived names start from the root, `T.instData`, so the name
  can be read.

### Generated commands

- A command that `mp` generates is checked as it is made, and the `mp` command fails when it logs an
  error or leaves its constant undeclared. A failed `mp def`, `mp prove` or `mp program` restores
  the environment and records nothing. The names Lean reserves for equation lemmas, `eq_def`,
  `eq_unfold` and `eq_1`, are refused up front.
- Every `mp` command that declares or records anything first refuses, in `requireModule` of
  `Millipede/Meta/Foreign.lean`, while a syntax extension it does not admit is in force: an entry of
  the tables of macros, elaborators or parsers declared outside Lean and `Millipede.Meta`, any entry
  the current file adds, a binding of a key that neither Lean nor an admitted module makes, or an
  option under `debug`. This reads what is in force rather than how it was spelled, so it holds
  where the scanners are wrong.
- `checkGenerated` checks that `g.Agrees`, `g.coreSpec`, `g.specs`, `g.SafeGoal`, `g.Contract`,
  `g.DenoteEq`, `g.CostLe` and a program's `Invariant`, `InitEstablishes` and `StepPreserves` are
  exactly what the term elaborator makes of the values `mp` built, which stops a macro of an
  admitted module from changing a declaration through the command alone. `deriving Data` is held to
  the same for `T.mk?`, and checks that each `grind` tag it adds made only E-matching theorems. The
  seeded run of `scripts/lib/meta-audit.sh` covers each case.

### Meta code and syntax

- Meta code, macros and syntax of every kind, tactic macros included, are refused outside
  `Millipede/Meta/`, because they are the only way an ordinary module could write the elaborator's
  registries, rewrite what `mp` generates, or hide a term from the proof checks. A one-line tactic
  macro can run arbitrary elaborator code. The proofs' shared tactic macros live in
  `Millipede/Meta/ProofTactics.lean`. `#eval` and `by_elab` count as meta code.
- Loading modules at run time, `importModules` or `readModuleData`, is refused in every Lean file
  but the elaborator and `scripts/lib/Statements.lean`, the audit's reader.
- Every file under `Millipede/Meta/` is the elaborator's and is exempt from the scanners' refusals
  of meta code and from the code audit.
- The option `debug.skipKernelTC`, which lets a declaration skip the kernel, is refused in every
  Lean file.
- The code audit, `scripts/test-meta-audit.sh`, judges meta code from what the build made rather
  than from spelling. `scripts/lib/Statements.lean --audit-code` imports every module of the library
  outside `Millipede/Meta/` with its private part, and refuses a constant whose type or definition
  mentions a constant of a `Lean` or `Lake` module, input and output outside the executables' entry
  points, an `unsafe` constant, a load-time, foreign or exported implementation, a direct import of
  Lean, and a write to any environment extension not listed in
  `scripts/lib/code-audit-extensions.txt`. Constants that `Init` or `Std` declare under `Lean` are
  refused too, except under `Lean.Grind`, `Lean.RArray` and `Lean.Order`, the logic `grind` and
  `vcgen` leave in definitions. So a term may not mention `Lean.Name` or `Lean.Syntax`, and a
  binder's `:= by` default is refused. Its seeded run compiles one module per refusal and a clean
  module.

### The guards

- The guards defend against drift by cooperative agents, not against a saboteur. A shell with write
  access can always defeat checks that run from the same working tree, and against that the defence
  is detection. The owner judged on 2026-12-07 that the guards should catch the whole-program
  mistakes that occur naturally, not contrived or adversarial routes. Real whole-program code,
  premises or body leaks are fixed at once; routes that need deliberate sabotage, or that only
  respell code past a scanner, are recorded as residual risks. A change that removes hardening of
  that second kind records here what it removed.
- So the scanners do not refuse unusual paths, symbolic links, submodules, `.gitattributes`,
  `.gitmodules`, Lean files outside `Millipede/` and `scripts/`, inline tables in the lakefile, or
  respellings of meta code, which the code audit refuses by meaning. The command guard does not
  refuse git configuration in the environment, aliases, `--git-dir`, `git stash create` or spellings
  of a commit that hide it from the auditor, and it refuses a command that names a guard file only
  for a file command such as `rm`, `cp` or `sed -i` or a redirection into a guard path.
  `scripts/lib/lakefile-roots.pl` and `scripts/lib/meta-files.txt` remain in the tree, but no
  scanner reads them.
- The Lean-level code audit and `mp`'s refusal of foreign syntax, which read Lean's own parser and
  environment, carry the guarantee. The line scanners are an early warning at commit time, and
  `scripts/lib/lean-code.pl` only blanks comments and reads lines; it is not extended into a lexer.
- The pre-commit and pre-merge-commit hooks run `scripts/precommit-modularity.sh`, which reads the
  lines a change adds against the shared whole-program patterns of
  `scripts/lib/modularity-patterns.sh`, the lakefile patterns, and `lean-code.pl` over each Lean
  file the change touches. Every diff is read with `--text --no-textconv --no-ext-diff`, over Lean,
  shell, Python, TOML, Markdown and JSON files outside `doc/agents/`.
- After `scripts/precommit-modularity.sh` passes, `scripts/githooks/pre-commit` runs
  `scripts/lib/lean-readability.py --staged` when the staged index adds or modifies any Lean file
  under `Millipede/`. The linter enforces the proof readability rules on touched declarations alone,
  so untouched legacy proofs in the same file do not block commits, and `scripts/audit.sh` runs
  `scripts/lib/lean-readability.py --enforced` over directories added to its enforced list
  (ratcheted directory by directory as readability waves land; all eight compiler directories are
  now enforced: `Millipede/Backend`, `Millipede/Compile`, `Millipede/Core`, `Millipede/Link`,
  `Millipede/Meta`, `Millipede/Object`, `Millipede/Target`, and `Millipede/Translate`).
  `scripts/test-readability.sh` verifies every rule and escape hatch against seeded inputs.
- The guard that matters is the git `reference-transaction` hook, which runs for every branch update
  however it is made and which no option skips. `scripts/test-ref-guard.sh` checks a plain commit, a
  commit that skips the hooks and a clean commit, in a clone that has `main`.
- The command guard, `scripts/lib/commit-guard.sh`, refuses skipping hooks, changing the hooks path
  or git's configuration, writing into the git directory, pushing, writing a guard file from the
  shell, and putting an older tree into the primary checkout. A list of forbidden commands is never
  complete and only adds depth. A guard file is edited with the Edit or Write tool, whose auditor
  rejects any weakening, and every change to a guard file comes with a reason in this file. Every
  command hook blocks when it fails, so a crash never lets a command through.
- The lakefile may build only modules under `Millipede`, with no dependency, source directory, glob,
  extra arguments, plugin or shared library. Every file of the library starts with the `module`
  header.
- An auditor agent checks each commit and merge. An independent audit runs every six hours over
  substantive merges, compares the guard files and hooks with hashes pinned outside the repository,
  and `check-hooks` confirms the hooks are in force. Any finding stops other work.
- The git hooks run from the primary checkout's working tree, `core.hooksPath`. Running them from a
  pinned copy outside every working tree would be stronger, but changing the setting is refused to
  agents and waits for the owner. Meanwhile the primary checkout stays on a branch.
- `scripts/lib/scan-seeds.sh` keeps one seed per remaining check of the scanners.
- The audit of forbidden tactics, `scripts/lib/forbidden.py`, skips `.claude/` whole, so another
  agent's unfinished proof does not turn the primary checkout's gate red.
- Agents never push or bundle; the owner publishes. Agent worktrees are removed once merged.
- Modularity is closed: an independent closure audit found no whole-program route within this threat
  model, and each finding of the audits before it is fixed with a test that goes red without the
  fix.
- `scripts/test-multimodule.sh` runs its source-editing and Lake-building checks first in sequence,
  then runs its read-only checks in two parallel waves over isolated directories. Keeping only the
  read-only checks concurrent shortens the script without racing module edits or builds and
  preserves every seeded check. Its symbol-list comparisons sort under `LC_ALL=C` so expected
  instance lists do not depend on the container's collation locale.

### Residual risks

- `mp def` and `mp_vcgen` replace a numeric `abbrev` named in a contract by its value, and the
  constant may come from an imported module. Only an `abbrev` whose value is arithmetic on
  numerals and other such constants qualifies, so what crosses is a constant of the interface, not
  a body. A module could still encode a value it computed by hand as such a constant.
- The elaborator trusts constants of modules named under `Init`, `Std` and `Lean`, which only
  shadowing the toolchain's own packages could exploit.
- `Millipede/Meta/`, where the sealing rules live, is covered by the seeded tests of
  `scripts/test-multimodule.sh` rather than by the edit auditor or the hash pin, and no check pins
  which files are there.
- Code hidden behind a comment marker inside a string passes `lean-code.pl`, and respellings of meta
  code pass the scanners. The code audit and `mp`'s own checks meet both.
- Two sibling modules may declare one C symbol, or one extern, with different bounds or effect
  classes, since each module checks agreement only within its own imports. The ledger then lists
  both, and such a program is outside the event-budget theorem. This is a missing check, not a read
  beyond a module's imports.
- `keeps` and the relation checks find a function's relation by the name `f.keeps`, and relation
  proofs cite a callee's `f.spec` and `f.pre_of_isSome` by name, rather than through entries keyed
  by their owner. Only sabotage could forge these names, and their statements are type-checked.
- The link compiles a generic instance from the private generic body of the unit that owns it, as
  `doc/agents/DECISIONS.md` allows. It is the one place where the link reads a body rather than an
  object.
- `mp program` gathers its externs' contracts, `externContracts` of `Meta/Program.lean`, from the
  declarations of every transitive import whose effect class `init` or `step` reaches, rather than
  from the externs the program calls. It reads declarations only, and an extra extern can only add
  an assumption to `Assumed`, weakening the theorem rather than unsoundly strengthening it.

## Trust

What the headline theorem trusts beyond Lean's kernel and the toolchain is listed here, so that a
change that adds to it adds a line.

- The files of the elaborator, `Millipede/Meta/`, which the scanners and the code audit exempt.
- An extern's contract, which is an assumption about the world. The trace corollary assumes the
  oracle meets every assumption of the program, `Link.OracleMeets`, and the ledger lists each one,
  as DECISIONS 37 asks of every assumption stronger than the weakest model of the world. The ledger
  `mp build` writes names no theorem, since `mp build` checks no proof, and its list of system calls
  is always empty.
- An extern's labels, and the labels of a function that releases with `declassify` or `endorse`,
  which the check over Core does not check. Constant time has no theorem and is tested at the
  source.
- For an executable that imports shared-library functions, the thunks' code and the system's loader,
  since the machine model treats a call that reaches a thunk as the call of the function it names.
- On arm64 macOS, `A64.macosStep`, the model of libSystem's entry points.
- On x86-64 Windows, `X64.windowsStep`, the model of kernel32's entry points; the placement of the
  import thunks that the loader model assumes; the runtime functions `__mp_read`, `__mp_write` and
  `__mp_exit`, until `X64.RuntimeCall.Statement` is proved; and the world assumption that every read
  and write asks for fewer than `2^32` bytes.

## Budgets

- The compiler stays under 220,000 lines of code, proofs included (temporary ceiling raised from
  150,000 by owner decision on 2026-12-29 while the directory-by-directory readability and
  `lean-fmt` rollout finishes alongside `LowerCt`, to be revisited once all 8/8 compiler
  directories are enforced), as `scripts/loc.sh` counts them: code as `tokei` counts it, leaving
  out blanks, comments, the standard library (`Millipede/Lib/`, reported separately as `stdlib`),
  the examples and the tests. The build
  cycle stays under five minutes, which a clean build, at about 590 s, does not meet yet;
  `doc/decisions/elaborator.md` says what sets its length. Proofs are factored, lean on automation,
  and state only the facts a theorem needs, because many near-copies of lemmas were the failure of
  the previous implementation. Work that grows the library comes with its shrinking: what the
  targets share goes into the backend layer, and parallel proofs written by different agents are
  merged.
- Cost and stack bounds are loose linear bounds in symbolic inputs and part of the declaration, as
  the owner set out. They bound resource use against denial of service and are not exact instruction
  counts. Cost is rounded up to a power of two, and stack is exact. `doc/decisions/costs.md` says
  how costs are computed.

## Targets

- The targets are x86-64 Linux, the default, AArch64 Linux, RISC-V 64 Linux, arm64 macOS and x86-64
  Windows. What more than one target shares lives in `Millipede/Backend/`, and a target supplies its
  registers and convention, selector, encoder, decoder, and machine, system-call and cost models, as
  a C compiler's backend does. A shared piece is factored into the backend layer before another
  target is added.
- Each target states its facts about the machine once, in the generic spelling of
  `Backend.SelTarget` and `LinkTarget`, and keeps no twin in its own spelling.
- Every deviation from the platform's C calling convention is a defect (DECISIONS 21 and 24). The
  known one is that calls between Millipede functions on Windows keep the System V convention, so
  calling C on Windows needs the Win64 convention in selection.
- Core and every level down to Lin name a system call by its x86-64 Linux number, so a trace means
  the same on every target, and a target with other numbers translates them.
- A unit is compiled once per target that `mp.targets` lists, at `mp unit`, so the link stays a
  reading of published units. An importer compiles against the same target's unit, because costs and
  stack bounds differ by target, and `mp build` refuses a module whose unit lacks the target.
  `scripts/test-examples.sh` runs `generic` on the other Linux targets under qemu.
- On a 32-bit target a 64-bit value is passed in two words, as C does, and Core's event records it
  as its low word then its high word, `Core.scalarWords`, with the class `ParamClass.wide`. `lower`
  refuses the class, because it lowers only for 64-bit words, and no 32-bit target is built.
- `doc/decisions/backends.md` holds each target's choices.

## Reviewable surface

`scripts/audit-surface.sh` reports the size of the compiler's reviewable surface by running
`scripts/loc.sh --breakdown` and `scripts/lib/Statements.lean --surface`.

- `scripts/loc.sh --breakdown` classifies non-comment Lean lines per compiler directory into
  structures and interfaces, other definitions and code, theorem statements, and proof bodies, and
  counts non-private and private theorems. Default `scripts/loc.sh` keeps its single-column output
  for `scripts/gate.sh`.
- `scripts/lib/Statements.lean --surface` loads `Millipede` read-only and walks the transitive
  statement-type closure from the nine headline theorems in `Millipede.Link.Compose`, skipping
  proof bodies of theorems and opaque constants. It exists to measure the types, definitions, and
  contracts a reviewer must trust independently of proof length.

## Tests that import programs

A test that imports a module of `Millipede/Lib/` or `Millipede/Examples/` is not precompiled.
Lake loads, for a precompiled module, the shared object of every library it imports from, so it
would compile every module of the programs' libraries into C and link them for one such test. So a
test that imports a program goes in its own module under `Millipede/Tests/Programs/`, imported by
`Millipede/Tests/Programs.lean`. Its library, `MillipedeTestsPrograms`, is not precompiled and is
declared last in `lakefile.toml`, `Millipede.Tests` does not import it, and the gate builds it as
"build program tests". Its tests run in the interpreter.
