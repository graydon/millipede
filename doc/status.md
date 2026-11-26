# Status

This document records the state of `main`, with one table per subsystem. It is written from
the code, and where another document disagrees with the code, the code is right.

Each feature is in one of the following states. A proved feature has a theorem that the kernel
checks, with no `sorry` and no axiom beyond those `#audit` allows. A trusted feature is a model
that tests compare with the real thing. A tested feature has tests and no theorem. A construct
that is refused by `compile` is rejected with a message, so the correctness theorem never has to
cover it. A feature that is not built is planned.

There are no unproved statements: scripts/audit.sh finds no `.Statement` that is neither proved
nor listed in [open-claims.md](open-claims.md). Figures such as code size, instruction counts and
proof burden are in [measurements.md](measurements.md).

## The theorem

| feature | state | evidence |
|---|---|---|
| `CompileSound.Statement compile x64Linux` | proved, no hypotheses | `Millipede.compile_sound` (Millipede/Top/Sound.lean) |
| `CompileSound.Statement compile arm64Linux` | proved, no hypotheses | `Millipede.compile_sound_arm64` (Millipede/Top/SoundA64.lean) |
| `CompileSound.Statement compile rv64Linux` | proved, no hypotheses | `Millipede.compile_sound_rv64` (Millipede/Top/SoundRV64.lean) |
| the statement for every setting of the options | proved | `compileWith_sound` (Millipede/Top/SoundA64.lean), `compileWith_sound_rv64` (Millipede/Top/SoundRV64.lean) |
| one composition for every backend | proved | `compile_sound_of_backend` (Millipede/Top/Sound.lean) |
| `compile` refuses what the checker rejects | proved | `compile_wf` (Millipede/Top/Sound.lean) |
| every accepted building block is lawful | proved | `compile_lawful` (Millipede/Top/Sound.lean) |
| per-program corollaries, given `compile p t = .ok b` | proved; acceptance by compiled evaluation | `Examples.revProg_sound` (Millipede/Top/Examples.lean), `reqsPool_sound`, `reqsBump_sound` (Millipede/Top/Requests.lean) |
| what `hello` and `revchunks` do, for every oracle, carried to the bytes | proved, given `compile p t = .ok b` | `hello_events`, `revProg_events` (from the contracts `helloInit.spec`, `revStep.spec`, both proved automatically), `revProg_rounds`, `hello_behaviour`, `revProg_behaviour` (Millipede/Top/Behaviour.lean); Tests/Witness.lean |
| what the key-value server `kvsrv` does, for every oracle, carried to the bytes | proved, given `compile kvsrv t = .ok b`: its trace is that of an abstract key-value store | `kvsrv_events` (from `kvsrv_refines`, the instance of `Program.Simulation.refines` for the contracts `srvStep.spec`, `fill.spec`), `kvsrv_behaviour`, `kvsrv_answers` (Tests/KVRefine.lean) |
| `compile` accepts `exit42`, `hello` on both targets, with the default options | proved by kernel evaluation; theorems without hypothesis | `hello_runs`, `exit42_runs` (Millipede/Top/Accept.lean) |
| `compile` accepts `revchunks` with the default options | open: `CompileAccepts.Statement`; `#guard` | Millipede/Top/Accept.lean; Tests/Witness.lean |
| the whole pipeline agrees with the source on the model | tested | Tests/Top.lean (`agrees`, `eventsInBudget`) |
| instruction and stack bounds against runs under qemu, both targets | tested; step bounds 3.2 to 26 times the largest step of the registered programs, the image's stack request 1.0 to 1.5 times the stack used; `p.stackBytes` within 3 times the stack of a run without register allocation | scripts/bound-check.sh (`--selftest`), scripts/step-measure.py; doc/measurements.md, Tests/StackRatio.lean |
| instructions of a reactor step within the source's steps in it, for `compile` and every option set, both targets | proved; tested with a seeded bound, with and without Core passes | `compile_path`, `compileWith_path` (Millipede/Top/PathBound.lean), `Opt.Config.optimize_pathLe`, `Program.stepSteps_le_stepCost`; Tests/PathBound.lean |
| `mp cost` contracts: the steps of a function's runs bounded by a function of its arguments and result | built, tested | Millipede/Meta/Cost.lean; Tests/CostSurface.lean (a false bound and a second contract refused), `scan.cost` (Examples/Httpd/Cost.lean) |
| the HTTP server's reactor step bounded by cost contracts: `scan` charges the bytes it searches, each header-line reader a fixed number of searches of its line, `parseHeaders` a constant and a charge per byte of the header block; each step takes at most 100,000,000 source steps under `X64.κ` and the x64 image at most 100,000,000 instructions | proved | `httpd.stepBound`, `httpd.machineBound` (Examples/Httpd/StepCost.lean), `parseHeaders.costLe`, `Exp.loop_steps_pot`, `Exp.exec_steps_le_costOv` (Examples/Httpd/) |
| substitution and bottom-up rewriting keep the steps of a run; `inline`, `fold` and `dce` never add steps, nor does `strength` when `κ.prim ≤ κ.div`; every pass keeps the step's mode | proved | `Exp.subst_steps`, `bu_stepsLe`, `inlinePass_stepsOk`, `foldPass_stepsOk`, `dcePass_stepsOk`, `strengthPass_stepsOk`, `Exp.subst_tailVar`, `registry_pathOk` (Millipede/Opt/Steps.lean); Tests/Opt.lean |
| the machine's stack within the size the image asks for, which is at most `p.stackBytes` | proved, no hypotheses, both targets | `compile_stack_tight`, `compile_stack_tight_arm64` (Millipede/Top/StackTight.lean) |
| the driver compiles only programs with a proof of `p.Safe` | built | `Entry` (Millipede/Top/Driver.lean), `#mp_compile`, `#mp_emit` (Millipede/Meta/Emit.lean); Tests/Driver.lean, Tests/UnitFile.lean |

## Surface language and elaborator

| feature | state | evidence |
|---|---|---|
| `mp def`: Core term, normal form `f`, `f.exp_denote` | proved per definition (kernel) | Millipede/Meta/Elab.lean; Tests/MpDef.lean, Tests/MpDef2.lean |
| `mp def` on long bodies: a loop of 32 statements, 24 of them `continue`, `break` or `return`, within a quarter of the default heartbeats | tested; a seeded return to definitional steps fails | Tests/LongBodies.lean |
| bodies in Lean's `do` notation, `mp program` | proved per definition | Millipede/Meta/Syntax.lean, Millipede/Meta/Program.lean; Tests/DoNotation.lean |
| linearity and borrow check with source positions | tested; the kernel re-checks `f.wf` by evaluating `Exp.chk`, which `Exp.chk_sound` relates to the checker | Millipede/Meta/ANF.lean; Tests/MpDef2.lean |
| the checks of `mp def` in time proportional to the function's own body, with each callee's `wf`, `isPure`, `total` and `syms` standing for its body | proved (`Exp.chk_sound`, `Fn.wf_of_chk`, `Program.wf_of_chk`, `Exp.isPure_of_sites`, `Exp.total_of_sites`, `Exp.syms_sub_of_sites`); tested on a 300-statement body and a 40-deep chain under heartbeat limits | Millipede/Core/WfFast.lean, WfFastSound.lean, SiteFacts.lean; Tests/CheckScale.lean |
| `deriving Data` (structs, enums, certified lenses, constructors, splits) | proved per type | Millipede/Meta/Derive.lean; Tests/Derive.lean, Tests/Layout.lean, scripts/layout-check.sh |
| loops, `let mut`, assignment, borrows, slices, pairs of places | proved per definition | Tests/LoopRef.lean, Tests/Slice.lean, Tests/PairRef.lean, Tests/Bytes.lean |
| statements in `do` notation: `for i in lo...<hi`/`lo...=hi`, `break`, `continue`, `return`, place assignment | proved per definition; tested on both targets (differential, seeded translation bugs) | Tests/DoNotation.lean, Tests/Differential/DoFuncs.lean |
| the size type `usize` (`Word`, a 64-bit word): checked `+ - * / %`, comparisons, conversions, loops over sizes; Core's indices, slice bounds and lengths, loop counter, and the lengths and indices of `Slice`, `ByteBuf` and `Utf8` are sizes; `/ %` by a power of two become a shift or a mask, and certified obligations are relaxed as on words | proved per definition; tested on both targets, with a seeded translation bug | Millipede/Core/Word.lean; Tests/Usize.lean |
| `mp extern` (`write`, `read`, `exit`) | proved per definition | Tests/MpDef.lean, Tests/ByteBuf.lean |
| sealed structs (private constructor: unforgeable keys) | tested | Tests/Brands.lean |
| `#mp_cost` | tested | Tests/MpDef.lean |
| `#mp_report` | tested; lists the stack per target | Millipede/Meta/Report.lean; Tests/Modules.lean |
| `#mp_analyse` | tested | Millipede/Meta/Analyse.lean; Tests/Tutorial.lean (`closerOf`, `digit`) |
| `#mp_asm`, `#mp_bytes` | not built | — |
| `inline` definitions with block parameters | not built | doc/open-claims.md "Not built" |

## Core semantics and checker

| feature | state | evidence |
|---|---|---|
| terms, value semantics `Exp.denote` | definitions | Millipede/Core/Exp.lean, Millipede/Core/Denote.lean |
| instrumented semantics within the static cost | proved | `Exp.exec_sound` (Millipede/Core/Cost.lean) |
| borrow checker guarantees (`Exp.Frozen`) | proved | `Exp.frozen_of_wf` (Millipede/Core/WfSound.lean) |
| checked forms are safe without proof | proved | `Exp.readChk_safe` (Millipede/Core/Checked.lean) |
| total terms are safe | proved | `Exp.safe_of_total` (Millipede/Core/Safe.lean) |
| certified lens/constructor/split laws for derived shapes | proved | Millipede/Core/Lawful.lean |
| C layout of structs and sums | tested against gcc | scripts/layout-check.sh (with `--selftest`), Tests/Layout.lean |

## Obligations, contracts, analyser

| feature | state | evidence |
|---|---|---|
| `requires`/`ensures`: `f.spec` (`@[spec]`), `f.post` | proved per definition | Millipede/Meta/Contracts.lean; Tests/Contracts.lean |
| `mp program … invariant I`: `p.inv`, `p.safe` | proved per program, from `Program.safe_of_inv` | Millipede/Meta/Spec.lean; Tests/ProgramInv.lean, Tests/Reactor.lean |
| `mp_safe`, `mp_loop_inv`, `mp_loop_lift` | tested | Tests/LoopRef.lean, Tests/Slice.lean |
| `mp_auto` | tested, with negatives | Tests/Reactor.lean (`rPushBad`, `rStepBad` not proved); how often it suffices: measurements.md |
| `vcgen` on every normal form, no workaround | tested | `expandTupCarriers` (Millipede/Meta/Elab.lean); doc/upstream/vcgen-carrier.lean |
| `+ - *` and `/ %` obligated, `+% -% *%` wrapping, `+? -? *?` and `/? %?` checked; `a[i]` and `.to` obligated | proved per definition | Millipede/Meta/Overflow.lean; Tests/Overflow.lean, Tests/Differential/OverflowFuncs.lean |
| verified analyser (intervals, loop growth bounds) | proved | `Exp.an_sound`, `Exp.safe_of_safeBy` (Millipede/Analysis/Sound.lean) |
| partial certification (relaxed term, computed with the analysis by `Exp.anR`) | proved | `Exp.relax_denote`, `Exp.safe_of_relax` (Millipede/Analysis/Sound.lean) |
| analyser over a callee whose body the kernel does not see: the call's result is unknown and its obligations go to `mp_safe`, which cites the callee's `safe` | proved | `Exp.an_sound` (Millipede/Analysis/Sound.lean); `deepFor` (Millipede/Meta/Analyse.lean) |
| analyser certifies programs and refuses wrong ones | tested | Tests/Analysis.lean, Tests/Overflow.lean |
| `Exp.LoopsOk`, the analyser's hypothesis | proved per definition (`rfl`), not decided | doc/open-claims.md "Automation limits" |
| `f.safe` and `f.spec` in one `vcgen` run | not built (two proofs) | doc/open-claims.md "Not built" |
| `ensures` about events (`history`, `events`, `exited`); `p.reach`, `p.events_reach` from the contracts of `init` and `step` | proved per definition; also for a `step` with a `requires`; the automatic attempt finds a loop's invariant only for a contract `events = t` with `t` naming the loop's bound | `Spec.eventSpecH`, `Spec.runE_of_triple` (Millipede/Meta/Spec.lean), `Program.reach_of_contracts`, `Program.reach_of_contracts_req` (Millipede/Meta/Reach.lean); Tests/EnsuresEvents.lean; `revStep.spec`, `helloInit.spec` (Millipede/Top/Examples.lean), `srvStep.spec` (Tests/FormatKVSrv.lean) |
| abstract machines and refinement of a machine by a program, for every oracle, carried to the bytes | proved once: a simulation between the root and the machine's state, from the contracts of `init` and `step`, gives the refinement and a bound on the events per step | `Program.Simulation.refines`, `Program.Simulation.events_length_le`, `Program.Refines.behaviour`, `AbsMachine.Det.prefix` (Millipede/Top/Refine.lean); instances `kvsrv_refines` (Tests/KVRefine.lean) and `echo_refines` (Tests/MachineEcho.lean); `badEcho_not_refines` and a failing simulation (Tests/MachineEcho.lean) |
| analyser inputs: callee `ensures`, fields of reference parameters, relational facts | not built | doc/open-claims.md "Automation limits" |
| listing of indices and slice bounds computed with a wrapping `+ - *` | tested (`#mp_report`); loop bounds, conversions, a gate check not built | `Millipede.Wraps` (Millipede/Meta/Report.lean); Tests/Overflow.lean |

## Modules, interfaces, brands, units

| feature | state | evidence |
|---|---|---|
| generic definitions under `variable` binders (types, sizes, hypotheses, implementations): Core term, `wf`, `safe`, contract, program safety, each one theorem | proved | Millipede/Meta/Elab.lean; Tests/Generic.lean; Millipede/Lib/Pool.lean, Bump.lean |
| `mp def f` exports `f.fn` or `f.fnRef`, `f.req`, `f.SafeGoal`, `f.SpecGoal` and the statements of its theorems, and keeps `f.exp`, the normal form `f`, `f.expR` and its proofs private; a program lives in a module that imports the program's modules with `import all` | built | Millipede/Meta/Elab.lean `addDef`; Examples/Httpd/Main.lean (`mp program httpd`), Millipede/Top/Examples.lean |
| `deriving Data` for parameterised structures and enums | proved (layout laws once) | Millipede/Meta/Derive.lean; Tests/Generic.lean `GBump`, `Opt`, `Tri` |
| interfaces (`mp interface`, generated hygienically), implementations (`mp implementation`, an operation's contract its `mp def`'s), clients proved once, instances by application | proved | Millipede/Meta/Iface.lean; Tests/Modules.lean, Tests/Tutorial.lean (`Counter`); Millipede/Lib/Alloc.lean; Millipede/Top/Requests.lean, Tally.lean |
| a generic callee's variables at a call: from the expected type, the arguments, instances, hypotheses, the one context variable of its type; else named in the error | tested | Millipede/Meta/Elab.lean `inferGen`; Tests/Generic.lean (`Ctx.twice`, `outside`), Tests/Ring.lean (`rInit`) |
| one client over two allocators, both compiled | proved | `reqsPool_sound`, `reqsBump_sound`; scripts/mpc-check.sh (`reqspool`, `reqsbump`) |
| key brands (the key type); use after free rejected | tested | Tests/Brands.lean |
| held-key accounting proved once (`Alloc.Holds`, `Alloc.KeyStack`) | proved | Millipede/Lib/Alloc.lean, Millipede/Lib/Bump.lean |
| per-value brands, ghost set of outstanding keys | not built | doc/open-claims.md "Not built" |
| analyser, numeric figures and `Program.wf` of code over an implementation variable | closed instances only; decided per instance | doc/open-claims.md "Modules and brands" |
| slice parameters of interface operations; a generic callee's contract cited at an implementation (`f.g_at`) | proved | Millipede/Meta/Iface.lean, Millipede/Meta/Elab.lean (`specialiseCallee`); Tests/IfaceSlice.lean |
| interface relations between operations; `footprint` syntax | not built | doc/open-claims.md "Not built" |
| `mp dimension`, `mp unit`, `Q u` erased to `U64` | proved (`inBase` lemmas); tested | Millipede/Core/Quantity.lean, Millipede/Meta/Units.lean; Tests/Units.lean, Tests/Differential/UnitFuncs.lean |
| a size computation in mixed units, all obligations by the analyser | proved | Tests/Units.lean ("The exit example of phase 3") |
| `exactTo`, `cmp` across scales, quantity fields of derived structs | not built | doc/open-claims.md "Not built" |

## Compiler stages

| stage | state | evidence |
|---|---|---|
| `lower`: Core → Flat, values in byte memory, references as pointers | proved on everything accepted | `Flat.lowerM_sound` (Millipede/Compile/LowerSound.lean); Tests/Lower.lean |
| hand-back of `&mut` slices | proved | `Exp.hb_sound`, `Exp.hbx_exact` (Millipede/Compile/HandBack.lean) |
| small never-borrowed values kept in frame slots | proved (same theorem) | `Ty.slotTy` (Millipede/Compile/Lower.lean); Tests/Differential/SlotFuncs.lean |
| constructs outside `Exp.memOk` | refused by compile (message from `Exp.memWhy`) | doc/open-claims.md "Still refused by `compile`"; refusal step of scripts/differential.sh |
| values kept in memory that could be in slots | sound, not optimised | doc/open-claims.md "Not built" (values that stay in memory) |
| bounds of lowered accesses | proved | `Lin.lowerInBounds` (Millipede/Compile/LinearizeLower.lean) |
| `hoist` and `linearize`: Flat → a table with one function per distinct callee → Lin | proved; sharing tested | `Lin.linearize_sim`, `Lin.lower_linearize_sound`, `Flat.Tab.hoist_down` (Millipede/Compile/Hoist.lean, LinearizeProof.lean, LinearizeLower.lean); Tests/Lin.lean; Tests/Hoist.lean (two seeded hoisting bugs); Tests/Differential/ShareFuncs.lean and the mutant `lin-share-name` |
| `lowerTab`: each named function of the table of `mp program` checked, optimised by each Core pass and lowered once | proved | `Flat.hoistTab_eq`, `Flat.lowerTab_eq`, `Compile.frontT_eq`, `Opt.Config.optimizeT_prog`, `Program.wfT_eq`, `Ledger.Facts.ofT_eq` (Millipede/Compile/LowerTab*.lean, WfTab.lean, Millipede/Opt/Tab*.lean, Millipede/Top/LedgerTab.lean); Tests/LowerTab.lean (doubling at depth 24 with and without the passes, equality with the inline path on the registry, `wProg` and the differential suite, a call site against the table, a seeded memo keyed by name, the program after `inline` alone against its table) |
| a call of a generic instance named by its arguments (`g$4`), so every instance at natural-number or closed arguments is a function of the table and has one name in every module; table names by content hash | names distinct by `p.distinct` (`FnTable.distinct_of_codes`) and call sites by `p.coh`; distinct instances get distinct names checked by `mp program`'s walk | Millipede/Meta/SiteName.lean; Tests/LowerTab.lean, Tests/Hoist.lean, Tests/TableScale.lean, scripts/modules-check.sh (j) |
| slot-resident binders found in one pass; lowering and the borrow checker linear in a function's size | proved | `Exp.sbFast_eq`, `Flat.lowerMA_eq`, `Flat.LT.lowerTA_sim`, `Exp.slotNeedA_eq`, `Program.wfT_eq`, with `@[csimp]` (Millipede/Compile/SlotBind.lean, LowerTabProof.lean, WfTab.lean); Tests/SlotBind.lean (agreement on the registry and the differential suite, 16,000 lets within 20 s, a seeded tree) |
| a program compiled module by module (`#mp_emit_modules`, `mpc --module`, `mpc --link`, scripts/modules.sh): each Lean module to its own object from its own functions and the signatures it imports, relinked without recompiling an unchanged module | tested; proved sound for `compileModular` with only the checks of each module's compile and of the link; `mpc --link` links objects read from files and is not covered; a module's unit holds every closed `mp def` of its module with value parameters, except a program's `init` that nothing calls, and the instances of a generic function are named by their contents; proved: a module's compile reads only its imports' signatures, and the linker's stack bound is the program's | `Mod.compile_congr`, `Mod.stackOf_eq`, `ModuleFile.read_write`, `readOut_writeOut`, `readSigs_writeSigs`, `compileModular_sound`, `Mod.Run.link`, `Mod.Run.lock`, `Mod.Run.x64_select`, `Mod.Run.a64_select`, `x64_sound_of_parts`, `a64_sound_of_parts`, `Lin.Renum.lock`, `Lin.Renum.of_check` (Millipede/Object/Module*.lean, Renumber.lean, Millipede/Top/Modules.lean); scripts/modules-check.sh, Tests/Sep/ |
| the link of modules leaves out the functions the entry does not reach: one object per function and one for the module's buffers and data region; the link marks the reached functions from the recorded callees, checks the marks and links the kept objects | proved | `compileModular_sound` through `Mod.Run.link`, `Mod.x64_select_keepOnly`, `Mod.a64_select_keepOnly`, `Mod.x64_budget_keepOnly`, `Mod.a64_budget_keepOnly` (Millipede/Object/PruneSel.lean), `Lin.Renum.lockAfter`; Tests/Prune.lean |
| a function with reference parameters lowered once, by a calling convention fixed by its parameters; a client that changes the kind of reference argument it passes recompiles only itself | proved | `Flat.msound_callRef`, `RArgs.convOk_of` (Millipede/Compile/LowerCallRef.lean); scripts/modules-check.sh (i) |
| Lin stack within Core's bound; frame discipline | proved | `Lin.lower_linearize_stackBytes_le`, `Lin.lower_linearize_wf` (Millipede/Compile/LowerStack.lean) |
| `select`: Lin → Asm, one proof for both instruction sets | proved | `Sel.select_lower_sound` (Millipede/Target/SelSim.lean), from the simulation that the definition `Sel.selectSim` builds; `X64.run_of_init` (Millipede/Target/X64/Pipeline.lean); Tests/Select.lean, Tests/SelectLoops.lean, Tests/A64Select.lean |
| a system call selected as one symbolic instruction that the machine runs from memory in a fixed number of steps, which may call code outside the program; on x64 and arm64 Linux it is the system-call instruction, one step | proved | `Sel.Ops.SysCall`, `Sel.Ops.SysCall.one`, `A64Reg.sysCall`, `X64.selOps_ext` |
| instructions per reactor step | proved, given the per-program budget check | `Sel.select_lower_cost`; `X64.budgetOk` (Millipede/Target/X64/Budget.lean), `A64Reg.budgetOk` |
| `assemble`: a global symbol for each exported name, which for a whole program is its entry function, and a local one for every other | proved | `Asm.assembleObj_text`, `Asm.assembleObj_decode` (Millipede/Compile/AssembleLaws.lean), `X64.asmLaws` (Millipede/Compile/AssembleProof.lean) |
| `link`, of one object or several | proved | `Asm.link_objects`, `Asm.link_objects_bss`, `Link.resolve_defAddr` (Millipede/Object/LinkProof.lean), `X64.init_of_link` (Millipede/Object/ModuleInit.lean); Tests/Link.lean |
| ELF writer and loader model | proved (writer); loader trusted | `Elf.load_write`, `Elf.x64Linux_laws` (Millipede/Object/Elf/Laws.lean); Tests/Elf.lean, scripts/elf-check.sh |
| PE32+ writer and loader model for x64 Windows | proved (writer); loader trusted; images run under wine, never on Windows | `Pe.load_write`, `Pe.loadWith_write`, `Pe.loadSys_write`, `Pe.iatSlots`, `Pe.win64_laws` (Millipede/Object/Pe/Laws.lean); Tests/Pe.lean, scripts/pe-check.sh, scripts/win-check.sh |
| the split after `lower` into a frontend that makes a compilation unit and a backend that compiles one, through a unit file | proved | `Entry.unitOf_compile` (Millipede/Top/Driver.lean), `UnitFile.read_write`, and `UnitFile.readBytes_eq_read` for the reader that `mpc` runs on the file's bytes in place (Millipede/Compile/UnitFile.lean); scripts/unit-check.sh, Tests/UnitFile.lean |
| the backend's time linear in the number of functions, with each callee, frame and tick prefix read from arrays built once per program and one selection shared by the budget check and the linker settings | tested | scripts/scale-check.sh, Tests/Scale.lean; `X64.select_eq_fast`, `A64Reg.select_eq_fast`, `Compile.backendOf_eq_fast` |
| Core passes `inline`, `fold`, `dce`, `strength` | proved (meaning and safety kept); cost and stack bounds checked per program; every program of the suites compiles with every pass | `Opt.Pass.apply_sim`, `Opt.Config.optimize_sim`, `Exp.subst_denote` (Millipede/Opt/); Tests/Opt.lean, scripts/opt-compare.sh; gains in measurements.md |
| register allocation, Lin → Lin | proved; on by default on both targets, off with `mpc --no-regalloc` | the lock-step refinement that the definitions `RegAlloc.lockOfCheck` and `RegAlloc.allocOrId_lock` build (Millipede/RegAlloc/Sound.lean); Tests/RegAlloc.lean (seeded allocator bugs); both differential suites with allocation on and off |
| register locations: 6 preserved by default on arm64 (`x19 …`) and 5 on x64 (`rbx rbp r12 … r14`; `r15` holds the data region's address), saved through the callee's frame, and caller-saved ones for values live across no instruction that destroys them, 14 on arm64 (`x4…x7, x10…x14`, `x8` and `x0…x3`; an extern call destroys `x8`, `x0…x2`) and 6 on x64 (`r8 r9 r10 rdi rsi rdx`; an extern call destroys `rdi rsi rdx`, a division `rdx`, a remainder `rdi rsi rdx`), with arguments, `ret`'s operands, call results and the arguments of a buffer `write`/`read` each by a parallel move (`Sel.PMove.seq_run`, `Sel.Ops.ExtLaws.run_seq`, `A64Reg.run_retR`, `Sel.CallOps.Laws.run_retW`), so an operand or result may sit in any argument or result register, the allocator trying that register first and the clobber check `Live.clobOk`, with no frame word (`Sel.frameW`; allocated frames checked in words, `RegAlloc.frameOk`; the linked stack bound is `P.stackBytes (φ.words k c)` ≤ `P.stackBytes φ`, `Lock.stackBytes`); a call saves only the registers live after it and writes only the callee locations live at its entry; a move of a location to itself has no code; arm64 `add`/`sub` immediates and zero stores from `xzr` | proved | the self-simulation that the definition `RegAlloc.Live.flex` builds, `Sel.StepOkAt`; `A64Reg.cases`, `A64Reg.calls_laws` (Millipede/RegAlloc/A64CallLaws.lean), `A64Reg.entry_ok`, `a64Backend_laws`; `X64.cases`, `X64.sim_entry`, `X64.pkg_laws` (Millipede/Target/X64/SelectCall.lean), `X64.calls_laws`, `x64Backend_laws`; register-selector mutants in both differential self-tests (`xreg-slot-move`, `xreg-last-arg`, `areg-slot-move`, `areg-last-arg`, `areg-imm`, `areg-zero-store`, `xreg-clobber`, `xreg-div-clobber`, `xreg-sys-clobber`, `xreg-res-clobber`, `areg-clobber`, `areg-sys-clobber`, `areg-res-clobber`, `xreg-pmove`, `areg-pmove` among them); swapped `ret` and permuted `write` in Tests/RegAlloc.lean; Tests/A64Frames.lean, Tests/X64Frames.lean; Tests/Select.lean |
| data-region addressing (`Options.memBase`, on by default; `mpc --no-membase` computes every address in full): x64 keeps the address in `r15`, set at every entry, and loads and stores `[r15 + a + off]` (a SIB operand), stores an immediate by `mov qword/byte [m], imm` and uses 32-bit immediates in `add sub and or xor cmp` (`X64.stImm`, `X64.binImm`); arm64 keeps the address in `x29` (set at every entry) and loads and stores `[x29, a]` or `add x16, a, #off; [x29, x16]` | proved | `Sel.Ops.MemLaws`, `Sel.Ops.sim_load`/`sim_store` (Millipede/Target/SelOps.lean), `X64.selOps_memLaws`, `X64.run_memX_disp` (Millipede/Target/X64/SelectProof.lean); `Sel.Conv.regOk`, `Sel.StraightC`, `Sel.runIs_regOk` (Millipede/Target/SelFrame.lean), `A64Reg.selOps_memLaws`, `A64.run_entryB`, `A64Reg.calls_laws` (Millipede/RegAlloc/A64RegProof.lean, A64CallLaws.lean, Millipede/Target/A64/SelectProof.lean); `X64.parse_encode` (SIB, `C7 /0`, `C6 /0` without `bv_decide`), `X64.run_stImm`, `X64.binImm_correct`, `X64.run_okIn`; mutants `xmem-disp`, `xmem-base`, `xmem-index`, `xstore-imm`, `xcmp-imm`, `xcmp-signed` in the x64 differential self-test and `amem-disp`, `amem-base-call`, `amem-no-base` in the arm64 one; co-simulation of `[r+r+d]` and the immediate stores with seeded bugs 9 (SIB scale 2) and 10 (byte immediate); Tests/Select.lean |
| identity operations as moves (`Options.idOps`, on by default; `mpc --no-idops` selects them as operations): before allocation, `bin op x a w` with `w` a right identity of `op` (`add sub bor bxor shl shr` by 0, `mul udiv` by 1) becomes `mov x a`, so `bor x, x, 0` and `mul i, i, 1` select to no code on both targets | proved | `RegAlloc.step_idOps`, `RegAlloc.stackBytes_idOps`, `RegAlloc.Lock.idOps` (Millipede/RegAlloc/IdOps.lean), `RegAlloc.Lock.trans`, `Compile.prep_lock`; mutant `xidop-trunc` in the x64 differential self-test |
| branches on comparisons (`Compile.Options.branches`, on by default with allocation; `mpc --no-branches`): a `jz` on a slot with a known condition becomes `jcmp`, selected as `cmp` and `jcc` on x64 or `cmp` and `b.cond` on arm64; known constants become operands; jumps are threaded through jumps sure to be taken; the allocator drops dead definitions | proved | `RegAlloc.Branch.lockOfCheck`, `RegAlloc.Lock.trans` (Millipede/RegAlloc/Branch.lean, Lock.lean); `Sel.Ops.BrLaws.sim_jcmp` (Millipede/Target/SelBr.lean) with `X64.brOps_laws` and `A64Reg.brOps_laws`; mutants `xjcmp-cond`, `xjcmp-signed`, `xbr-drop`, `xbr-thread`, `ajcmp-cond`, `ajcmp-signed`, `abr-drop`, `abr-thread` in the differential self-tests |
| values that copies make equal share a location (`Compile.Options.copies`, `mpc --no-copies`); a forward jump to the position the code falls through to has no code (`Options.jumps`, `mpc --no-jumps`); arm64 compares with an immediate below 4096 by `cmp n, #imm` | proved | the allocation checker accepts the shared locations (`RegAlloc.lockOfCheck`); `Sel.silent_jump`, `Sel.jumpSilent`; `A64Reg.binImm_spec`; mutants `xreg-jump-fall`, `areg-jump-fall`, `areg-cmp-imm` in the differential self-tests |
| analyser-driven constant propagation and check elimination (blocked: `Exp.LoopsOk` not decidable), CSE; backend optimisations | not built | doc/open-claims.md (Core optimisation); [roadmap.md](roadmap.md) |
| Mach-O writer and loader model for arm64 macOS | proved (writer); loader trusted; the files of both macOS targets ran on an Apple silicon Mac by scripts/macos-run.sh | `MachO.load_write`, `MachO.loadStart_write`, `MachO.loadSys_write`, `MachO.gotSlots`, `MachO.got_place`, `MachO.a64Macos_laws`, `MachO.load_wxorx` (Millipede/Object/MachO/Laws.lean); Tests/MachO.lean, scripts/macho-check.sh, scripts/macos-check.sh |
| ELF64 relocatable objects (x86-64, AArch64) and reader model | proved (round trip, linking the read-back objects); system linker trusted, tested only | `ElfRel.read_write`, `ElfRel.link_norm`, `ElfRel.link_read_write` (Millipede/Object/ElfRel/Laws.lean); Tests/ElfRel.lean, scripts/elfrel-check.sh |
| `Compile.objects`: a program's relocatable object, the one its executable is linked from | proved; no driver option | `Compile.objLink_compileRun`, `Compile.objOf_link` (Millipede/Object/ElfRel/Objects.lean); Tests/ElfRelEmit.lean |
| calls between compiled code and C | not built; a C `_start` can call a program's entry | [roadmap.md](roadmap.md) |

## Targets

| feature | state | evidence |
|---|---|---|
| x64 ISA model (subset), decoder accepts only canonical encodings | trusted; laws proved | `X64.decode_encode` (Millipede/Target/X64/Laws.lean) |
| encoder agrees with GNU objdump | tested | scripts/x64-encode-check.sh, Tests/X64.lean |
| model agrees with the host's x64 processor on random sequences | tested, with seeded bugs | scripts/cosim.sh (`--selftest`), Tests/CoSim/Main.lean |
| arm64 ISA model (subset, no indirect branch but `ret`), canonical decoding | trusted; laws proved | `A64.decode_encode` (Millipede/Target/A64/Decode.lean); scripts/a64-encode-check.sh, scripts/a64-cosim.sh |
| RV64 ISA model (RV64I and M subset, no compressed instructions), its Linux ABI and ELF loader parameters | trusted; laws proved | `RV64.laws`, `RV64.decode_encode` (Millipede/Target/RV64/), `RV64.linux`, `Elf.rv64Linux_laws`; Tests/RV64.lean, scripts/rv64-encode-check.sh (`--selftest`: seeded encoder bugs), scripts/rv64-cosim.sh (`--selftest`: seeded model bugs), against llvm-mc, llvm-objdump and qemu-riscv64 |
| RV64 assembler and instruction selector (extern calls through `ecall`; branches within 4 KiB, calls within 1 MiB, frames below 250 slots) | assembler laws proved; selection laws of the operations, loads and stores proved; call, branch and system-call laws proved; the cases of one Lin step proved | `RV64.asm_laws`, `RV64.Select.selOps_laws`, `RV64.Select.selOps_memLaws`, `RV64.Select.calls_laws`, `RV64.Select.brOps_laws`, `RV64.Select.selOps_ext`, `RV64.Select.cases` (Millipede/Target/RV64/); Tests/RV64Select.lean (against Lin on the model; seeded bugs: division mask, branch conditions) |
| RV32 ISA model (RV32IM subset, RV32E as a configuration), sharing the RV64 codec, its Linux ABI and ELF32 files with `EM_RISCV`; no selector, not a target | trusted; laws proved | `RV32.laws`, `RV32.decode_encode` (Millipede/Target/RV32/), `RV32.linux`, `Elf.rv32Linux_laws` (Millipede/Object/Elf/Elf32.lean); Tests/RV32.lean, scripts/rv32-encode-check.sh (`--selftest`: seeded encoder bugs), scripts/rv32-cosim.sh (`--selftest`: seeded model bugs), against llvm-mc, llvm-objdump, GNU as and `qemu-riscv32` |
| Thumb-2 ISA model (ARMv7-M subset), its EABI Linux ABI and the ELF32 writer and loader; no selector, not a target | trusted; laws proved | `Thumb.laws`, `Thumb.decode_encode` (Millipede/Target/Thumb/), `Thumb.linux`, `Elf.parse32_write32`, `Elf.laws32` (Millipede/Object/Elf/Elf32.lean); Tests/Thumb.lean, scripts/thumb-encode-check.sh (`--selftest`: seeded encoder bugs), scripts/thumb-cosim.sh (`--selftest`: seeded model bugs), against llvm-mc, llvm-objdump, GNU objdump and `qemu-arm -cpu cortex-m3` |
| i386 ISA model (32-bit x86 subset), its `int 0x80` Linux ABI and ELF32 files with `EM_386`; no selector, not a target | trusted; laws proved | `X86.laws`, `X86.decode_encode` (Millipede/Target/X86/), `X86.linux`, `Elf.i386Linux_laws` (Millipede/Object/Elf/Elf32.lean); Tests/X86.lean, scripts/x86-encode-check.sh (`--selftest`: seeded encoder bugs), scripts/x86-cosim.sh (`--selftest`: seeded model bugs), against llvm-mc, llvm-objdump, GNU objdump and `qemu-i386` |
| Motorola 68020 ISA model (subset), its Linux ABI and the big-endian ELF32 writer and loader; no selector, not a target | trusted; laws proved | `M68k.laws`, `M68k.decode_encode` (Millipede/Target/M68k/), `M68k.linux`, `Elf.m68kLinux_laws` (Millipede/Object/Elf/Elf32.lean); Tests/M68k.lean, scripts/m68k-encode-check.sh (`--selftest`: seeded encoder bugs), scripts/m68k-cosim.sh (`--selftest`: seeded model bugs), against GNU as, llvm-mc, GNU objdump and `qemu-m68k` |
| Linux system calls `read`, `write`, `exit` (`X64.linux`, `A64.linux`) | trusted | the ledger text (Millipede/Top/Ledger.lean); scripts/mpc-check.sh, scripts/loader-a64.sh |
| cost models `X64.κ`, `A64.κ`: per target, each weight a count of the construct's selected code (doc/design/resources.md) | checked per program; no test program refused in any register-allocation setting or pass configuration | `X64.budgetOk`, `A64Reg.budgetOk`; scripts/kappa.lean (`KAPPA=…`) |
| RV64 Linux target, with the provisional cost model `RV64.κ` (twice `A64.κ`) | built; run under qemu-riscv64 | `rv64Linux`, `rv64Backend` (Millipede/Top/Compile.lean), `RV64.Select.init_of_link`, `RV64.Select.entry_ok` (Millipede/Target/RV64/Init.lean), `compile_stack_tight_rv64`, `compile_path_rv64` (Millipede/Top/SoundRV64.lean); `MP_TARGET=rv64-linux scripts/mpc-check.sh` (`--selftest`); `lake exe mpc --target rv64-linux` |
| arm64 Linux target | built; run under qemu-aarch64 and on the model | `arm64Linux`, `a64Backend` (Millipede/Top/Compile.lean), `A64.init_of_link`; Tests/Top.lean, Tests/A64Reach.lean; `lake exe mpc --target arm64-linux` |
| x64 Windows target `x64-windows`: the x64 Linux backend with each `syscall` replaced by a call of the routine `mp_win_sys`, which calls `ExitProcess`, `GetStdHandle`, `WriteFile` and `ReadFile` of kernel32.dll through the import address table, and an entry that zeroes the registers; a PE32+ console image | built; soundness open (`X64Windows.Sound.Statement`, stated for oracles whose result words are below `2^63` or `2^64 - 1` and programs whose data region is shorter than `2^31` bytes; the unrestricted statement is false, because the routine returns `2^64 - 1` for every failed `WriteFile` or `ReadFile`, which `statusTrace` in Tests/Platforms.lean shows); accepted by llvm-readobj and llvm-objdump; every registered program and a sample of the differential suite run under wine with the output of the x64 Linux image; the same traces as the Linux images on the models | `x64Windows` (Millipede/Top/Compile.lean), `X64.Win.windows`, `X64.Win.resolve_k32`, `X64.Win.fmt_load_write`, `X64.Win.k32Fns_fit` (Millipede/Target/X64/Windows.lean, Millipede/Top/Platforms.lean); Tests/Platforms.lean; scripts/win-check.sh (`--selftest`: wrong import slot, misaligned stack, words saved in the shadow space); `lake exe mpc --target x64-windows` |
| arm64 macOS target `arm64-macos`: the arm64 Linux backend with each `svc #0` replaced by `bl mp_mac_sys`, a routine that makes the macOS call with `svc #0x80`, negates a failed result and keeps `x1` in `x17` across the call, and an entry that zeroes the registers; a Mach-O executable with an ad-hoc signature | built; soundness open (`A64MacOS.Sound.Statement`), reduced to the run of the patched image from the loader state (`A64.Mac.sound_of_run`, Millipede/Top/Platforms.lean); proved that from any state at `bl mp_mac_sys` the macOS machine ends where one arm64 Linux step through `svc #0` ends, up to `x16`, `x17`, `x30` and the flags (`A64.Mac.sys_ok`, `A64.Mac.sys_exit`, Millipede/Target/A64/MacOSProof.lean), and that a Linux run over execute-only code that leaves the trace unchanged is a macOS run step for step (`A64.Mac.run_rel`, Millipede/Target/A64/MacOSRun.lean); accepted by llvm-readobj, llvm-otool and llvm-objdump and by the checker scripts/macho.py; the same traces as the arm64 Linux images on the models; not run on a Mac (scripts/macos-run.sh runs the images there) | `arm64MacOS` (Millipede/Top/Compile.lean), `A64.Mac.macos`, `A64.Mac.fmt_load_write` (Millipede/Target/A64/MacOS.lean, Millipede/Top/Platforms.lean); Tests/Platforms.lean; scripts/macos-check.sh (`--selftest`), scripts/macos-run.sh; `lake exe mpc --target arm64-macos` |
| arm64 macOS through libSystem, `arm64MacOSLib` (`arm64-macos-lib`, not registered with the drivers): the arm64 register selector on the platform `A64.MacLib.plat`, which selects each system call as `bl mp_mac_sys` and adds the start function and a routine that calls `write`, `read`, `_exit` and `__error` of libSystem through the GOT, keeps the selector's caller-saved registers in `mp_mac_save`, and returns the negated `errno` for a result of `-1`; a Mach-O file with `__DATA_CONST` holding the GOT and bind opcodes in `__LINKEDIT` | built; soundness not stated; the same traces as the arm64 Linux images on the models, and each seeded routine bug (wrong slot, `x4` not restored, `errno` not negated) changes a trace; no `svc` in any image; command shape, `__DATA_CONST` protections and flags and bind table equal to those of `ld64.lld -no_fixup_chains`; on an Apple silicon Mac every image gives the exit status and output of its arm64 Linux image, `badfd` exits with 247, and dyld refuses a bind into `__TEXT` and an unknown symbol (scripts/macos-run.sh) | `arm64MacOSLib`, `A64.MacLib.fmt_load_write`, `A64.MacLib.resolve_lib` (Millipede/Top/Platforms.lean), Millipede/Target/A64/MacLib.lean; Tests/Platforms.lean; scripts/macho-check.sh, scripts/macos-check.sh |
| other ABIs (arm64 Windows, x64 macOS) | not built | [roadmap.md](roadmap.md) |

## Libraries

| feature | state | evidence |
|---|---|---|
| pool arena `Pool T n W` (`Pool8`, `Pool100`) | proved (contracts) | Millipede/Lib/Pool.lean; Tests/Lib.lean |
| bump arena `Bump T n` (`Bump8`, `Buf16`) | proved (contracts) | Millipede/Lib/Bump.lean; Tests/Modules.lean |
| byte buffer `ByteBuf cap` | proved (contracts, once for every capacity) | Millipede/Lib/ByteBuf.lean; Tests/ByteBuf.lean |
| slice helpers `Slice.fill`, `copy`, `reverse` on `&mut [T; n]` | proved (contracts, once for every `T` and `n`) | Millipede/Lib/Slice.lean; Tests/Slice.lean |
| standard units | definitions | Millipede/Lib/Units.lean |
| format descriptions `Fmt`, nested messages with a length prefix among them: parser, writer, validator, static bound | proved for every description: round trip, length bound, soundness, canonical parse and injectivity, validator equals parser | `Fmt.parse_write` … `Fmt.valid_iff` (Millipede/Format/Theorems.lean); Tests/Format.lean |
| format leaves in Millipede: integers, byte strings (fixed and length-prefixed), constants and ignored bytes of any length, repetitions, the length of a nested message; parsers, writers and validators | proved (contracts against the model, once for every slice bound and length) | Millipede/Format/Code.lean, Leaves.lean, Seq.lean, Nested.lean; Tests/FormatLong.lean |
| `mp format`: parser, writer and validator generated from a structure and a description | proved by the command for each format (`T.parseAt.spec`, `T.writeAt.spec`, `T.validAt.spec` and `safe`); a failed proof stops the command and leaves nothing; the step from the text to the description and `T.toVal` is trusted | Millipede/Meta/FormatGen.lean; Tests/FormatKV.lean, Tests/FormatGen.lean; Tests/FormatGenFail.lean (rejections, six seeded generator bugs) |
| key-value request and response | generated by `mp format` (contracts against `reqFmt` and `respFmt`), used by `kvsrv` and its refinement theorem | `KReq.parseAt.spec`, `KResp.writeAt.spec` (Tests/FormatKV.lean) |
| batch echo program over a generated format with every form, a nested message among them | proved safe; run on both targets against an independent reference | `batchEcho.safe` (Tests/FormatGenProg.lean); scripts/format-check.sh |
| key-value server `kvsrv` | proved: safe; `handle` answers a request as `Serve.fmtAnswer reqFmt respFmt kvServe` does; run on both targets against an independent reference | `kvsrv.safe`, `handle.spec` (Tests/FormatKVSrv.lean); scripts/format-check.sh (`--selftest`) |
| the server refines an abstract key-value store | proved for every oracle and carried to the bytes: the trace is the reads, a `write` of each response of the abstract store (a map of at most 4 keys) to the requests decoded by `Fmt.parse reqFmt`, then `exit 0`, or `exit 1` at the first malformed request; the four slots refine the map; a get after a put answers the value put; one-sided | `kvsrv_refines`, `kvsrv_events`, `kvServe_refines`, `kvAnswers_refine`, `kvsrv_answers`, `kvsrv_put_get` (Tests/KVRefine.lean); the specification, the protocol `kvProto` and its machine `kvProto.machine`, in Tests/KVSpec.lean; scripts/format-check.sh compares `kvProto.trace` with the Python reference |
| readers of one field, `mp format read T x.y` | proved by the command for each reader: whenever `Fmt.parse` accepts the bytes, the field read is the part of the parsed value at the field's path (`T.read_x.spec`, `FieldAt`), and `safe` | Millipede/Format/Field.lean, Millipede/Meta/FormatGen.lean; Tests/FormatRead.lean |
| step bounds of generated format code from the description | checked by the kernel for each format with `mp format steps T` under `CostModel.ones`, when each byte string and repetition has as many cells as its bound; a bound under `CostModel.ones` times the largest constant bounds every cost model, but no theorem is generated for each format | `Fmt.parseSteps`, `Fmt.writeSteps`, `Fmt.checkSteps`, `Exp.cost_le_of_ones` (Millipede/Format/Cost.lean); Tests/FormatKV.lean, Tests/FormatGen.lean |
| servers over generated formats | proved once: a program whose step does what `Serve.StepSpec` says refines its protocol's machine, and its trace after `n` steps is the protocol's trace up to `n`, for every oracle | `Serve.refines_events`, `Serve.simulation`, `Serve.Handled.of_contracts` (Millipede/Format/Serve.lean, ServeCode.lean) |
| point server `ptsrv`, whose request holds a nested message | proved: safe, and its trace for every oracle, with a proof of its handler only; run on both targets against an independent reference | `ptsrv_refines`, `ptsrv_events`, `phandle.spec` (Tests/FormatPtSrv.lean); scripts/format-check.sh (`--selftest`) |
| HTTP server `httpd`, a reactor in the sixteen modules of Examples/Httpd that serves one connection on its standard input and output | proved: safe, with its root invariant; its request-line and header parsers return what their specifications do; run on both targets against an independent reference; no refinement theorem | `Httpd.httpd.safe`, `Httpd.httpd.inv`, `Httpd.parseReqLine.spec`, `Httpd.parseHeaders.spec` (Examples/Httpd/); scripts/httpd-check.sh (`--selftest`: four changed references disagree) |
| registered programs (`mpc --list`, from the unit files that scripts/units.sh writes) | run natively on x64 and under qemu on arm64; `Safe` proved for every entry (the registry cannot hold one without it) | `Examples.registry` (Millipede/Top/Examples.lean); scripts/mpc-check.sh (`--selftest`) |

## Tests and mutants

| suite | what it checks | teeth |
|---|---|---|
| scripts/differential.sh | compiled functions vs independent references, under qemu; every case read at run time, and a guard that the dividing functions' images divide | `--selftest`: seeded mutants (Tests/Differential/Mutants.lean); the guard rejects an image without a division |
| scripts/differential-srcseed.sh | a bug seeded in the compiler source | slow; not in the gate |
| scripts/cosim.sh | ISA model vs qemu, every addressing form of the selector, a new seed each run | `--selftest`: seeded encoder bugs and model bugs (carry after `sub`, shift count mask, `div` remainder) |
| scripts/bound-check.sh | proved instruction and stack bounds vs runs under qemu, both targets | `--selftest`: instruction bounds divided by 32 and stack bounds by 2 must both fail |
| scripts/mpc-check.sh | every `mpc` instance under qemu, ledger written | `--selftest` |
| scripts/unit-check.sh | `mpc` on the unit file of every registered program gives the bytes of `compile` in process, on both targets; a program outside the registry compiled from its unit file and run | `--selftest`: five malformed unit files refused; a unit with one immediate changed gives other bytes |
| scripts/scale-check.sh | `mpc` compiles a program of 12,000 distinct functions (Tests/Scale.lean) on both targets within 11 s of CPU time each, and the images exit with the status the program computes; the reader refuses the unit cut short by one byte within 1.5 s | `--selftest`: a bound of 0.01 s and a wrong exit status fail |
| scripts/modules-check.sh | a program of three modules compiled one at a time on both targets: images exit as `#mp_compile`'s; an edit of the client, also one that changes its frame and memory, recompiles only the client; a new function in a dependency recompiles only it and its caller; a call of a generic function's instances in another order recompiles only the client; a client that starts to call an existing function of a dependency recompiles only itself; an edit within the slack recompiles only the edited module; an edit beyond it recompiles its callers | `--selftest`: a wrong status, a truncated object and objects compiled against an old signature are refused |
| scripts/layout-check.sh | layouts vs gcc | `--selftest` |
| scripts/elf-check.sh, scripts/x64-encode-check.sh | ELF files, encoder | corrupted files (elf-check); no `--selftest` |
| scripts/differential-a64.sh | the differential suite compiled for arm64, run under qemu-aarch64; cost regression | `--selftest`: arm64 selection mutants (`a64Mutants`); a mutant whose generation fails is an error |
| scripts/a64-cosim.sh | arm64 ISA model vs qemu-aarch64, which does not check the alignment of `sp`, with `read`, `write` and `exit` on pipes in a child process; a new seed each run | `--selftest`: seeded model and encoder bugs, a wrong system-call result |
| scripts/a64-encode-check.sh | arm64 encoder vs llvm-mc and objdump | `--selftest`: seeded encoder bugs |
| scripts/a64-elf-check.sh | arm64 assemble/link/ELF (Tests/A64Obj.lean) vs readelf, ld.lld, GNU ld, and eu-elflint when it is installed; runs under qemu-aarch64 | seeded corruptions and fixup bugs (an `adrp` one page off, a branch unscaled, …) |
| scripts/macho-check.sh | Mach-O files and SHA-256 vs sha256sum, llvm-readobj, llvm-otool, llvm-objdump, an independent Python checker and ld64.lld | `--selftest`: a wrong SHA-256 constant, re-signed corruptions, a wrong signature identifier, a wrong hash of the last partial page |
| scripts/elfrel-check.sh | ELF relocatable objects vs `<elf.h>`, readelf, llvm-readobj, an independent Python reader and GNU as's section flags; three programs linked by GNU ld and ld.lld and run on both machines; links with C | `--selftest`: seven bugs seeded into the written files; Tests/ElfRel.lean: 29 corrupted files |
| scripts/loader-a64.sh | the arm64 loader model's initial state vs the kernel's (gdb) | `--selftest`: a seeded model error |
| scripts/pe-check.sh | PE32+ files vs llvm-readobj and lld-link's files, disassembly, runs under wine without a display | `--selftest`: eight bugs seeded into a file; Tests/Pe.lean: 36 corrupted files |
| `MP_TARGET=arm64-linux scripts/mpc-check.sh` | every `mpc` instance on arm64 under qemu-aarch64 | `--selftest` |
| Tests/Top.lean | compiled images run on each target's machine model: trace, instructions ≤ κ, stack ≤ φ | a zero cost model fails on both targets |
| Tests/Ledger.lean | each target's ledger names evidence that exists, and `#audit`'s `bv_decide` modules | three guards fail on an earlier arm64 ledger that named no co-simulation |
| `#guard_msgs` negatives in Tests/*.lean | refusals and failed proofs | each suite's own negatives |

## Tooling

| tool | state | evidence |
|---|---|---|
| `#audit`, `#audit_ledger` | tested, with seeded axioms | Millipede/Meta/Audit.lean; Tests/Audit.lean |
| scripts/audit.sh (`.Statement` ledger) | in the gate | scripts/check.sh |
| `mpc`, the backend executable, which compiles unit files, and the assumption ledger | tested | Mpc.lean, Millipede/Top/Ledger.lean; scripts/mpc-check.sh, scripts/unit-check.sh |
| proof-burden classifier | shared by `#mp_report` and the script | Millipede/Meta/Burden.lean; scripts/proof-burden.sh |
| measurements | scripts | scripts/measure.sh, scripts/kappa.lean |
| `scripts/leanq` | tool | scripts/leanq.py |
| CI configuration | not built | no `.github/` in the repository |

## Capabilities and typestate

| feature | state | evidence |
|---|---|---|
| `Exp.syms` covers every event a run appends, under every oracle | proved | `Exp.denote_syms` (Millipede/Core/Effects.lean) |
| `NoCalls` of a term and of a program from `syms` | proved | `Exp.noCalls_of_syms`, `Program.noCalls_of` (Millipede/Core/Effects.lean) |
| a program's `NoCalls` holds of the machine trace of its compiled code | proved | `Program.NoCalls.machine`, `.x64`, `.arm64` (Millipede/Top/NoCalls.lean) |
| tokens `Cap c`: zero size, linear, sealed; `Cap.drop` | proved per type (layout laws) | Millipede/Lib/Cap.lean; Tests/Tokens.lean (forging, duplication, loss) |
| `mp capability`, extern token parameters, the authority check of `mp def` with `f.noCalls` | proved per definition; the check is elaborator code | Millipede/Meta/Cap.lean, Millipede/Meta/Elab.lean; Tests/Tokens.lean |
| `mp program` grants through `init`'s token parameters, with `p.noCalls` for the classes not granted | proved per program | Tests/Log.lean (`logProg.noCalls`), Tests/Tokens.lean (`readOnly.noCalls`) |
| typestate on a handle: wrong state, use after close, double close, leak rejected | tested | Tests/Log.lean (`Log s`), Tests/Tokens.lean |
| a program with tokens and a handle, compiled for both targets | tested (traces by `#guard`; run by hand) | Tests/Log.lean (`logProg`) |
| classes finer than a symbol, attenuation, typestate transitions to a sum of states | not built | doc/open-claims.md "Not built", Surface and tooling |

## Information flow

| feature | state | evidence |
|---|---|---|
| flow judgment `Flows` on Core terms: labels that follow pairs and the fields of every structure, nested ones included, extern sinks and sources by symbol, endorsers | proved once: noninterference for every derivation and every pair of oracles that agree for the observer, unless the endorsers return different values | `Flows.sound`, `Flows.ni`, `Flows.confined` (Millipede/Flow/Sound.lean) |
| noninterference of a program after every step | proved once | `Program.flow_sound`, `Program.flow_ni` (Millipede/Flow/Sound.lean) |
| constant time at the source: equal step counts of `Exp.exec` when every test is at most a public label | proved once, about the source only | `Flows.steps` (Millipede/Flow/CT.lean) |
| `mp flow`, `mp flow program`: derivations built by the checker and checked by the kernel; each callee body walked once per check and labels | per definition | Millipede/Meta/Label.lean; Tests/Labels.lean (rejections, a seeded checker hole that the kernel rejects, `pick_leaks`) |
| endorsements declared in `mp policy` with a reason and cited theorems, for any `mp def` and both lattices; flow theorems name their endorsers; `#mp_endorsements` and `#mp_report` list them with their call sites | per definition | Millipede/Meta/Endorse.lean; Tests/LabelsEndorse.lean (every refusal, an argument above the bound, undeclared endorsements, a seeded hole the kernel rejects, the listings) |
| the key-value server: bytes read reach the store and the trusted sinks only through `KReq.parseAt`, which its policy declares an endorser citing `KReq.parseAt.spec` | proved for `handle`, the unchanged `srvStep` and the program | `handle.flow_sound`, `srvStep.flow_sound`, `kvsrv.flow_sound` (Tests/LabelsKV.lean) |
| labels in signatures and structure fields (`Sec ℓ T`, `mp policy`), checked as each `mp def` is defined; a call cites the callee's derivation | per definition; the call rule derived once | `Flows.mono`, `Flows.callAt`, `Flows.callRefAt` (Millipede/Flow/Modular.lean); Tests/LabelsSig.lean (rejections, seeded hole), Tests/LabelsChain.lean |
| a call in another module of a function whose signature declares no labels, cited at the policy's top label (`f.flowsTop`), for label types that are enumerations or pairs of them | per definition | `citeTop`, `topLabel?` (Millipede/Meta/Label.lean); Examples/Httpd/Flow.lean |
| the key-value server with its labels in its types | proved for every function and the program | `kvsrv.flow_sound` (Tests/LabelsKVSec.lean) |
| refusal of secret indices and divisors in constant-time mode | checked by the checker, no theorem | Tests/Labels.lean |
| the HTTP server: client bytes reach responses, log, exit and counter only through `classify`'s decisions | proved for every function and the program | `Httpd.httpd.flow_sound` (Examples/Httpd/Flow.lean) |
| nested labels: a nested leak, a write into an unlabelled nested field, an exit on an input byte, a copy from a buffer parameter and a root built with an input byte are refused | rejection tests, a seeded checker bug rejected by the kernel | Tests/LabelsNested.lean |
| constant time of compiled code | not built | doc/open-claims.md "Not built" |

## Discrepancies

Differences of substance between the design and the code are listed in
[design/deviations.md](design/deviations.md). One discrepancy found by the documentation audit is
still open: the module documentation of Millipede/Meta/Syntax.lean.