# Decisions

This file holds the standing rules that every change to Millipede keeps, each with its reason. The
owner's own decisions are in `doc/agents/DECISIONS.md`. The rules follow the design criteria: keep
it simple, do what a C compiler would do, and preserve modularity.

The notes on each feature, what holds now, its limits and what turned out false, are in
`doc/decisions/`, one file per area:

| file | what it covers |
|---|---|
| `elaborator.md` | the verified translation, the shape of normal forms, the proofs `mp def` attempts, sizes in proofs, loop invariants and the names of goals and hypotheses |
| `types.md` | ghost data, type indices, linearity, units, accessors and aliases, slices, cursors, writers and layout descriptions |
| `generics.md` | generic functions and structures, how instances are compiled and linked, and the containers |
| `effects.md` | effectful normal forms, extern contracts, effect sets, capabilities, event budgets, monitors, two-party protocols, guarded places and failure atomicity |
| `labels.md` | labels, label variables, lengths of slices, the label check over Core and its proof, and constant-time mode |
| `costs.md` | how declared costs are computed, how callees are charged, and costs in the sizes of the arguments |
| `compiler.md` | the checks of the compile and the link, the inliner, `lower` and its memory model, and the premises of the headline |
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
  of one body never changes another function's declaration. The inliner is handed only bodies marked
  `inline`.
- The constants that hold a function's bodies are named after the defining module, so a check run in
  a file that sees an imported private part finds them.
- Programs written in Millipede, the library and the examples, are not precompiled, because Lake
  rebuilds every importer of a precompiled module when one of its bodies changes, and their normal
  forms cannot run anyway. The compiler library stays precompiled, as the owner asked.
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
  refuse git configuration in the environment, aliases, `--git-dir`, `git stash create` or
  spellings of a commit that hide it from the auditor, and it refuses a command that names a guard
  file only for a file command such as `rm`, `cp` or `sed -i` or a redirection into a guard path.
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

### Residual risks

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
  `DESIGN.md` allows. It is the one place where the link reads a body rather than an object.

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

- The compiler stays under 100,000 lines of code, proofs included, as `scripts/loc.sh` counts them:
  code as `tokei` counts it, leaving out blanks, comments, the examples and the tests. The build
  cycle stays under five minutes. Proofs are factored, lean on automation, and state only the facts
  a theorem needs, because many near-copies of lemmas were the failure of the previous
  implementation. Work that grows the library comes with its shrinking: what the targets share goes
  into the backend layer, and parallel proofs written by different agents are merged.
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

## Tests that import programs

A precompiled module that imports a module of `Millipede/Lib/` or `Millipede/Examples/` fails with
"invalid environment extension, 'Millipede.Meta.declExt' has already been used". Lake loads, for a
precompiled module, the shared library of each precompiled module it imports, and for a module that
is not precompiled the whole `libmillipede_Millipede.so`, so such a test loads two copies of the
elaborator's native code, and the second registers every persistent extension again. So a test that
imports a program goes in its own module under `Millipede/Tests/Programs/`, imported by
`Millipede/Tests/Programs.lean`. Its library, `MillipedeTestsPrograms`, is not precompiled and is
declared last in `lakefile.toml`, `Millipede.Tests` does not import it, and the gate builds it as
"build program tests". Its tests run in the interpreter.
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
