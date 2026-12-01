# Open claims

This file lists what is stated but not proved, what the compiler refuses, what is not built, what
the automation cannot do, and the redundancy kept on purpose.

## Open statements

An open statement is a `def X.Statement : Prop` with no proof, listed on a line of the form
`- \`X.Statement\` — file — what blocks it`. `scripts/check/audit.sh` accepts such a definition only when
a theorem proves it or when it is listed here.
- `CompileAccepts.Statement` — Millipede/Top/Accept.lean — that the default `compile` accepts
  `revchunks`: the kernel does not finish the budget potential `Sel.potential` (20 minutes).
  Checked by `#guard` in Tests/Witness.lean.
- `Comp.X64.ExportPrologue.Statement` — Millipede/Link/SrcStub.lean — that every export has entry
  code taking its C argument words (`cArgWords`) to the entry frame and memory of
  `SrcPre.entry_mhyp`: the compiler emits no such code, because a slice's count word reaches the
  frame and no parameter is stored into the callee's region, so `SrcPre.cEntry` covers only exports
  whose parameters are words kept in frame slots (`ExportSrc.SlotWords`), and `SrcPreDom.Statement`
  is stated for those. A module emits a C entry stub only for an export whose Core definition it
  finds and whose every parameter is a word parameter, so C cannot call an export that keeps a
  parameter in memory.
- `Comp.X64.SrcPreDom.Statement` — Millipede/Link/SrcPre.lean — that an export of a compiled module
  ends and meets its imports' preconditions from every entry that meets its source precondition
  `SrcPre`, so a C caller can establish the export's `Part.Dom` from the source `requires`. It covers
  exports whose parameters are words kept in frame slots (`ExportSrc.SlotWords`), at most five words.
  It asks that C calls the export through its stub, whose check makes every pair of the entry map
  pin a C argument word (`Part.allocEntry`), that the functions of `extras` are coherent (`FnTable.Coh`,
  which no Bool check can decide because a Core call site holds its callee's `requires` as a
  proposition, so `Exp` has no decidable equality), and that
  each import is an export that can stand for its signature (`ImpShape`), as the link establishes of
  every compiled export, so it reads its argument words where its signature's entry map puts them
  (`impsReadSig_of`). `srcPreDom_of`
  (Millipede/Link/SrcDom.lean) proves it from `ExportRun.Statement`, which stays open.
- `Comp.X64.ExportRun.Statement` — Millipede/Link/SrcDom.lean — that the open call of an export in
  the module's view before the passes, from the frame `abiFrame` of its C argument words and with
  the module's imports seen before allocation (`impsBefore`, Millipede/Link/SrcImps.lean), ends and
  meets its imports' preconditions from every entry that meets `SrcPre`. Proved pieces: the Core to
  Flat entry (`SrcPre.entry_msim`, `SrcPre.cEntry`), the hoisted function in the table
  (`extrasHoist`, `exportWords`), one call lifted to the closed Lin call of the linearized table
  program (`MSim.linReturns`), and the imports before allocation (`Part.impsBefore_moved`).
  It assumes that each import's outcome is one its callee's Core function gives (`ImpSrc.core`,
  Millipede/Link/SrcPre.lean), and that a running call returns its Core value as little-endian
  words (`CoreAnswers.rets`), which is not yet checked against the lowering's return convention. Missing: a simulation of the export's Core body in the open
  semantics of the view, which runs each call of an import by the import's meaning where the Core
  run takes the callee's result. The open run equals the closed run only when every import is the
  program's own function (`orun_closed`), and the view has stubs in place of the imports' code, so
  the closed `MSim.linReturns` does not reach it. At each call of an import the simulation also
  needs the importer's proof that its arguments meet the callee's `SrcPre` (B4).
- `Comp.X64.CDriveLaws.Statement` — Millipede/Link/CDrive.lean — that the selected code of a
  program with C calls on x64 Linux, from an `Init` state and under the C-ABI conformance `CAbi`,
  meets the laws `DriveLaws` of one step along `CStep`, Lin's step with each C call answered by the
  C code, with the states that runs of `CStep` reach (`CReach`) as the invariant and a potential
  that is at most `0` at the start and `0` at each reactor-step boundary. `CCallSound.Statement`
  follows from it (`ccallSound_of_laws`, through `cDrive_of`, `cRun_of`, `cEnv` and
  `ccallSound_of`). Proved parts: every reached state takes a Lin step (`cReach_progress_of`), the
  backend's cases on `cPlat` (`X64.casesP`), alignment at a C call under `X64.abi_align`'s
  hypotheses, and the output buffer in the data region at a C call Lin can take
  (`cOut_inData_of_step`), and the driver's step at a C call, which keeps `Ctx` and pays the call
  by the Lin potential plus the declared cost (`cCall_step`, Millipede/Link/CCallStep.lean). Three
  things block the rest: the driver's relation must ignore the Lin clock and the backend's cases
  must be shown to keep `Ctx`; `ccallSim` asks for one stack word for a C function declared with
  stack `0`, which `P'.stackBytes` counts as `0`; and `X64.abi_align`'s hypotheses, which
  `RegAlloc.Lock` does not establish of the allocated code.
  `CFnsOf.noConst` keeps programs that pass a constant buffer to C out of the statement,
  because `ccallSim` does not follow the block's `lea` of the buffer's address.
- `Comp.X64.CDrive.Statement` — Millipede/Link/CCallSound.lean — that the selected code of a
  program with C calls follows a run of `CStep` from an `Init` state. `cDrive_of` derives it from
  `CDriveLaws.Statement`, which blocks it.
- `Comp.X64.CRun.Statement` — Millipede/Link/CCallSound.lean — that the selected code runs as the
  source does under some source environment, each C call collapsed into its one event. `cRun_of`
  derives it from `CDrive.Statement` and the proved `cEnv`, so `CDriveLaws.Statement` blocks it.
- `Comp.X64.CCallSound.Statement` — Millipede/Link/CCall.lean — that a program compiled with C calls
  on x64 Linux runs as its source under the C-ABI conformance `CAbi`, its trace related to the
  source's by `CCollapse`. `ccallSound_of_laws` derives it from `CDriveLaws.Statement`, which
  blocks it.
- `Httpd.Amplify.Statement` — Examples/Httpd/Amplify.lean — that the server takes at most 10,000
  steps per byte moved and 10,000 per extern call under `X64.costModel`, counting its own steps and the
  kernel's declared cost of each call. `Program.amplification_of_potential` reduces it to a bound
  on each reactor step with a potential on the root, and `findEnd`, `decAt`, `parseReqLine`,
  `routeAt`, `InBuf.compact` and `InBuf.fill` have contracts by the bytes they examine or move
  (Examples/Httpd/FindCost.lean, ReqCost.lean, FillCost.lean). Open: the contract of `classify`,
  the bound on each step from the root, and a tighter bound on `parseHeaders`, which charges 13,317
  steps per byte of the header block (Examples/Httpd/HeadersCost.lean), so these contracts support
  about 15,000 steps per byte where 10,000 are needed. That charge is 6,151 steps for each byte of a
  line, three passes of a search and one of a comparison, plus a third of the line's constant of
  19,738 steps, since a line takes at least three bytes. Most of that constant is the extra run of its loop
  that each of the line's seven searches is charged, because a loop's cost counts its last test of
  the condition as a whole iteration. Checked after every step of four runs by `#guard`
  in Tests/HttpdAmplify.lean, which stay within 10,000 steps per byte moved and 10,000 per call,
  the kernel's declared work included.
- That compiled programs meet the two hypotheses of `X64.abi_align` (Millipede/Target/X64/AbiAlign.lean),
  that every called function that makes a call or a call of a C function contains `ret` and that the
  bottom activation has the parity `X64.BotParity` gives (`main` without `ret`, a function entered
  from outside with `ret`), is proved for a module compiled on its own (`Comp.X64.Part.calleesReturn`,
  `Comp.X64.Part.mainParity`) but not for a program compiled as a whole, because `RegAlloc.Lock`
  relates the allocated program to its source by its runs only, so `rsp` alignment at its calls and
  C calls holds only through those hypotheses.
- A module whose imports do not all resolve to exports of the modules before it, or that imports a
  function returning more than two words or whose entry its module's potentials do not certify,
  which `moduleOf` does not export, is outside `Comp.X64.link_sound_compiled`
  (Millipede/Link/EntryTrace.lean). Its corollary `Comp.X64.link_sound_image`
  (Millipede/Link/LinkImage.lean) is stated for the image `Mod.linkImage` returns and derives
  every fact of the link, including the options each module was compiled under, from the link's
  own checks and run.

## Still refused by `compile` (open)

`compile` refuses each of the following with an error that names it, so `compile_sound` is not
affected.
- A reference to a pair of elements is refused when it is used other than through its fields.
- A `&mut` borrow body or reference callee is refused when it does not hand back its references
  in place, which only Core terms written by hand can do.
- A `&mut` argument through a `Slots` cell is refused when the cell is not reached by certified
  fields and is written back after another `&mut` argument on the same root.
- A slice view is refused when it is used whole other than by passing it on.
- A place with a selector under a slice or a pair is refused, which only hand-written Core has.
- An extern call that writes is refused unless its output buffer is exactly one mutable slice.
- `compile` refuses a call of a C function (`mp extern c`), because Millipede's linker resolves
  no symbol outside the program; `Compile.objectC`, which `mpc --object` runs, compiles the program to an object for
  the system linker on x64 Linux, and nothing is proved of that object's run, because the machine
  model has no step that runs a C function and records its event, as `syscall` does for a system
  call. Arm64, RV64 and module-by-module compiles refuse C calls. A C function that returns two
  words is refused by `mp extern`, because an event records one result word.
- On arm64, a frame of 2,096,640 slots or more, data more than 4 GiB from the code, and a
  constant `write` buffer of 2^32 bytes or more are refused. On x64 the frame limit is 2^24 slots.

Other refusals follow from the design or a resource limit: terms the borrow checker rejects,
building blocks without a certificate, forms outside the language, the limits of the 64-bit
targets and of the cost model, externs other than `write`, `read` and `exit`, and brands for
each arena value.

## Not built

Each of the following is described in the design or a plan and does not exist in the code.

The arm64, RV64, Windows and macOS backends are out of the default build and gate: their
soundness theorems, proofs, tests and gate stages are in the library `MillipedeOther`, which
`scripts/check-all.sh` builds and which may fail to build. Bringing a target back means moving it
to the standard convention as x64 is, with its laws restated over a `prep` that may refuse, its
mutant and differential stages green under the recalibrated cost model, and its module
compilation where x64 has one, and then moving its modules, tests and stages from `MillipedeOther`
and the `other` stages of scripts/check/run-tests.sh back into `Millipede`, `Tests` and the gate.

Calls by signature: `Exp.call` and `Exp.callRef` over an `FMem` of the environment `fnSigs` have a meaning, a safety
condition and a cost from `FEnv` and `CostEnv`, but `Exp.stackBytes` counts nothing for them and the lowering of a
term does not accept them. `mp def f` emits `f.lexp`, which calls by signature, next to `f.exp`, but only
`f.close_eq` and `f.lexp_named` are stated of it: its meaning, safety, `wfOk`, flows and costs are stated of
`f.exp`. The driver's entry of an `mp program` gives the frontend the library program `p.libProg`
(`Compile.frontL`, Millipede/Top/Compile.lean). The frontend closes each call by signature to a call that carries its
callee's closed body and lowers through the table of the library's closure, so each library function is lowered
once per key of its call sites and each call of it becomes a call of that function; `Compile.frontL_eq` proves the
result equal to the frontend's on `p`. The lowering of a call still reads the callee's closed body for the layout
of its parameters and result. A program over a library (`LibProgram`, Millipede/Core/LibProgram.lean) compiles
through its closed program, and its stack and step bounds are the closed program's. Inlining reads a
callee's body from the library and proves meaning, safety and steps (`Exp.inlineL`, Millipede/Opt/LibInline.lean),
but these gaps remain over libraries:
- no stack measure of a library exists, so inlining a call by signature has no stack theorem; it admits only bodies
  that `inlFits` accepts;
- a `callRef` by signature is not inlined;
- `fold`, `dce`, `strength` and `shortc`, the analyser (Millipede/Analysis/) and the flow checks (Millipede/Flow/)
  are defined at `fnSigs = []` only, so they do not run on a body that calls by signature;
- `FLib.cost` of an inlined library is not proved pointwise at most the original's, which needs `Exp.cost` monotone
  in its cost environment; each inlined body is proved to take no more steps (`inlineBody_steps`);
- `BodyMap` and `Exp.mapCalls` rewrite the bodies that `callB` carries and go with it.

Surface and tooling:
- x64's standard convention, `Compile.Options.abi`, passes word parameters in System V order
  except that the fourth is in `r10`, not `rcx`, which is the selector's scratch register, and the
  address of the callee's memory region after them; it keeps no frame record and does not align
  `rsp`, because `rbp` is a preserved location, and `r15` is reserved and holds no location. arm64's standard convention under
  the same option passes arguments likewise in the registers of its first six caller-saved
  locations, `x4 … x7, x10, x11`, not in `x0 … x5`, and keeps `x30` in the frame's top word rather
  than a frame record `x29, x30`, because the default location map is unchanged; `x28` is reserved
  and `x18` and `x29` hold no location. The macOS and Windows backends call under the caller-saves convention whatever the option
  says. RV64's standard convention passes arguments likewise in the registers of its
  first six caller-saved locations, `t5, t6, a4 … a7`, not in `a0 … a5`, and keeps `ra` in the
  frame's top word rather than a frame record `ra, s0`; `s11` and `s0` are reserved under the
  option. A result of more than `maxRet` words has no laws under the standard convention. Module
  compilation under the option puts no zeros at any function's entry, and RV64 has no module compilation. When
  the selector refuses an allocation, `compile` refuses the program.
- On arm64, programs of the differential suite, `addClamp` and `mEnumArr` among them, select
  under the standard convention to more instructions per reactor step than `A64.costModel` charges, with
  the Core passes off or on, so `compile` refuses them; the arm64 stages of
  `scripts/check/differential-a64.sh` and `scripts/check/opt-compare.sh` run under `MP_ABI=0` until the cost
  model is calibrated again (`scripts/agent/kappa.lean`).
- Three sources of sizes are not checked against `Word.max`: a size variable of a generic
  definition, which becomes a literal, the length of an array type `Arr T n`, and the symbolic
  bound of a loop over sizes. Literals, the checked primitives, conversions and `for` counters with
  a numeral bound are checked (Tests/Usize.lean).
- `f.SafeGoal` assumes well-formed arguments (`hwf : Env.wf env`, stated when `simp` turns it
  into a bound by `Word.max`) and states the obligations with `Exp.safeWf`. `mp def` proves
  `f.wfOk : f.exp.WfOk` by `simp`, citing each callee's `wfOk`, and `mp program` derives `p.safe`
  by `Program.safe_of_invWf` from `init.wfOk` and `step.wfOk`. In a definition generic over sizes,
  `f.wfOk` assumes the comparisons of sizes that `simp` and `omega` cannot show for every size,
  such as `n ≤ Word.max + 1` for a loop that runs `n` times, and a caller proves them at its
  instance. A function gets no `wfOk` when a callee has none, and then a program that reaches it
  gets no `p.safe`; the analyser's partial
  certification is skipped for a term that calls a function, because `Exp.safe_of_relax` is
  stated for `Exp.safe` only (Millipede/Meta/Elab.lean, Millipede/Meta/Program.lean).
- A program with an `invariant` is proved safe for one width only when its invariant goals hold
  without the width, because `p.inv_init` and `p.inv_step` are stated without a hypothesis about
  `Word.max`. So a `step` with `requires Word.max = 2^64 - 1` gets `p.safe64` only in a program
  without an invariant (Millipede/Meta/Program.lean, Tests/Widths.lean).
- A module unit of `#mp_emit_modules` does not record the widths of its program, so `mpc --module`
  does not refuse a program proved safe for 64-bit sizes alone; the unit file of `#mp_emit` does
  (Millipede/Top/Modules.lean, Millipede/Object/Module.lean).
- `a == b` on two enum variables runs the `match` on `a` before one test of `b`. One comparison of
  the two tags needs a charge that depends on the tags, because Flat's ticks are fixed when the
  program is compiled and must equal Core's steps. A value of 2 bytes, such as `Cls` in
  Examples/Httpd, is not kept in frame slots, because Flat loads and stores only 1 or 8 bytes.
- The kernel's check of a function's normal-form equation grows as the size of the body times its
  depth, and takes about 20 s at eighty jumping statements (Tests/LongBodies.lean has 32). A
  generic definition's `wf` is still decided by the first checker for each instance.
- The commands `#mp_asm` and `#mp_bytes` do not exist.
- The `Usage` record of the design is not built: `Exp.exec` returns a value, a world and steps; frame depth is the static `Exp.stack`.
- `inline` definitions with block parameters are not built, because no client needed one.
- Contracts about events: `p.reach` is not derived for an effectful `init` whose contract is not about events.
- `mp format`'s step from the text to the description and `T.toVal` is trusted. A reader of one
  field does not read a union's tag or an element of a repetition. The step bounds of
  `mp format steps` count steps under `CostModel.ones` and hold only when each byte string and
  repetition has as many cells as its bound.
- A program not made by `mp program` or `mp_entry%` has no library of named functions, so it is
  lowered and optimised with each callee's body at every call site. Inside a generic definition, a
  call whose argument is neither a natural number nor closed has no key for that argument in its
  site's name, and when two instances then share a name `mp program` builds no library, so the
  frontend lowers every call of that program at its site (Tests/LibClash.lean). After `inline` without a following
  `fold`, a program in which `fold` would change an inlined body's call sites is lowered at each.
- A generic function is lowered only at the instances the program reaches, so a client that reaches
  a new instance recompiles the module that defines the function. The link of modules leaves out the
  functions that the entry does not reach, but it keeps the constant buffers of every function of a
  module, so a program linked from modules holds buffers it never reads.
- There is no label polymorphism: a function whose signature declares labels may be called only with
  arguments at most those labels, and one that declares none is checked again through its body in
  its own module and cited at the policy's top label, `f.flowsTop`, from another module.
  `f.flowsTop` exists only when every parameter's label type is an enumeration or a pair of them. A
  call of a function checked under another policy or under none, such as `Slice.reverse`, checks the
  callee's body again, so its caller imports the callee's module with `import all`
  (Examples/Httpd/Decimal.lean). An `if` statement that hands back a structure raises each of its
  fields by the label of its condition.
- The HTTP server in Examples/Httpd/ has no refinement theorem. `classify` and the router have no
  contract about their result, and the responder and the buffer operations have contracts about
  bounds only. The machine of Millipede/Format/Serve.lean does not describe the server, because it
  reads the whole input before it answers and writes each response in one call.
- Whether an endorsement's reason and cited theorem justify trusting its results is not checked,
  only that they are given, that the theorem mentions the endorser or a function it calls.
- Constant time is a statement about the source: nothing relates the steps of `Exp.exec` to the
  instructions or memory accesses of the compiled code, the refusal of secret indices and divisors
  has no theorem, and `mp flow program` has no constant-time mode.
- Images pad their headers and each text and read-only segment to a page in the file, because the
  loader models need page-aligned file offsets and segment addresses.
- Only constructors of 64 bytes or more with one large argument in memory, or a fill with a
  literal whose element divides 8 bytes, are written by loops; a literal atom, a second large
  argument and other copies are one store per word, and the root's zeros are stored by `init`
  rather than taken from the zero-filled data region.
- In `do` blocks, `return` inside a loop needs a result type that is not linear and has a
  default, two or more large variables written in a joined statement are copied, and Lean's
  `for … invariant`, `while`, `repeat`, `try` and `←` are refused.
- Capability classes are sets of extern symbols and tokens cannot be split, generic definitions
  get no `f.noCalls`, and no handle has a transition to a sum of states.

Optimisation:
- Constant propagation and check elimination by the analyser are not built, because the analyser
  needs `e.LoopsOk`, which `compile` cannot decide.
- Common-subexpression elimination is not built, because no opportunity was measured.
- Inlining does not apply to callees that write or borrow a value parameter, nor to a call whose
  reference arguments are other than one `&mut` reference to a value that is not a view.
- `r11` holds no location, because qemu does not destroy it at `syscall`, so no test could catch
  a location kept in it.

Modules and brands:
- `main` gets no zeros when it starts with a conditional jump or is called, so `Live.entryIn`
  fails for such a `main` that reads a slot before writing it. `Live.entryIn` allows `main` the
  same argument locations as every other function, although nothing passes `main` arguments.
- The analyser and the stack, cost and footprint figures exist only for closed definitions.
- `compile` decides `Program.wf` of code over an implementation variable per instance.
- An implementation variable that unification does not find must be named at the call, as in
  `f (A := impl) …`.
- `mp prove` of a generic program's invariant goals is not supported, so its invariant comes from
  the contracts of `init` and `step`.
- Interfaces state no relations of cost or size between operations, and there is no syntax for
  the footprint of each arena.
- `#mp_report` lists a generic client's interface operations, not the functions behind them.
- Keys are branded by the type of their arena, not by the arena value, so two arenas of one type
  share a key type.
- A generic function over an implementation variable has no `f.wf`, so a closed caller of it in
  another module is checked by evaluating the implementation's operations, which reads their bodies
  (Tests/Generic.lean and Tests/Differential/GenericFuncs.lean import the arenas with `import all`).
- The cost proofs of Examples/Httpd/ read the bodies of the functions they bound, so they import
  those functions' modules with `import all` and an edit of a body there rebuilds them. A bound by
  the static cost also reads the bodies of the callees, except those of Examples/Httpd/Bytes.lean,
  whose costs under `X64.costModel` Bytes.lean states as numbers. Examples/Httpd/ServeCost.lean therefore
  imports the modules of the responder, the router, the decimal writer, the output buffer and the
  request line with `import all` for the static cost of `serveDec`.
- The static cost of a parser generated by `mp format` reads the bodies of the library's parsers,
  so a module that bounds the cost of a generated parser imports `Millipede.Format` modules with
  `import all` (Tests/FormatGen.lean, Tests/FormatKV.lean).
<!-- doc-check: off -->
- The exported value of a sealed type, such as the `Inhabited` instances of `Cap`, `Pool.Key` and
  the log of Tests/Log.lean and the body of `Cap.mint`, uses the type's private constructor, and so
  does the code that `deriving Data` adds, so each sets `backward.privateInPublic` locally.
<!-- doc-check: on -->

Contracts and quantities:
- `f.safe` and `f.spec` are two proofs, where obligations.md asks for one `vcgen` run.
- `exactTo` and `cmp` across scales are not built, the casts `KiB n` and `q.val` are not listed by
  `#mp_report`, a unit cannot have a scale given by a size parameter, and the only carrier is `U64`.
- The listing of wrapping operators covers indices and slice bounds only, not loop bounds, conversions
  of quantities, or flows through fields and arguments, and `scripts/check/audit.sh` does not check it.

Values that stay in memory, which is sound and costs only code size:
- A field smaller than a word, which shares a word with other fields, keeps its variable in
  memory, and so does a `case` with a renumbered rest, which only hand-written splits use.
- Only owned one-word scalars and references of one address are passed as words. Owned parameters
  of several words, references passed as two addresses, and parameters beyond the first
  `FR - REXT` or past the six argument words are copied into the callee's region.
- The accumulator of a loop body with carried variables goes through memory, and the body's value
  goes to slots after the loop variables' and is moved one word at a time.
- The binders of borrow continuations and of a reference call's result stay in memory.

## Automation limits

Each of the following is provable but not proved automatically.
- Under a contract about events, the automatic attempt finds a loop's invariant only when the
  contract is `events = t` with `t` naming the loop's bound (Tests/EnsuresEvents.lean, `putEach`),
  and `mp_auto` reports a wrong invariant as the goal `False` rather than at the invariant.
  `mp_auto` on obligations fails on a caller of a function with a contract about events, because
  `grind` rejects that contract's `post` (Millipede/Meta/Auto.lean).
- The analyser reads only `requires` on word parameters, not bounds on fields of reference
  parameters or a callee's `ensures`. It does not handle `Slots` cells, `put` and `take`, or a
  callee's `requires`, widens bytes twice, loses growth through an inner loop, and relates by one
  comparison.
- Automatic loop invariants are only the postcondition and then `True` for a contract, and
  `requires`, `ensures` and both for obligations. Other invariants are written by hand, and
  loops are matched to invariants by position.
- `Exp.LoopsOk`, a hypothesis of the analyser, is proved for each definition by `rfl`, not decided.
- With `mp.autoSafe false` the analyser does not run.
- `inBase_def` does not fire on a variable of type `Q u`, so specifications state it as `UInt64`.
- In a proof by hand, the goals of `vcgen` have anonymous hypotheses, which the messages of the
  automatic attempts name.
- A contract's predicates are unfolded only when they are defined in the current file or tagged
  `@[mp_auto]`.
- When `p.safe` was not generated, `example : p.Safe := p.safe` fails with Lean's own message
  "Invalid field `safe`", and only the info of `mp program` above it names what is missing.
- There is no `#mp_explain` of a goal, and an `mp def` cannot take a string, so a function that
  chooses among messages chooses at each extern call.
- The automatic attempt at a function's obligations can find a proof that unfolds a loop over a large
  array, which the kernel does not check within `mp.autoSafe.kernelHeartbeats`; the obligations are
  then left for `mp prove` (Tests/Overflow.lean, `fillOff`). The attempt's own cost grows with the
  variables in scope, and a long function can exceed `mp.autoSafe.maxHeartbeats`, which the message
  names (Tests/AutoHints.lean). A function that chains many calls of callees with contracts is proved
  by `mp_auto_calls` after plain `mp_auto` fails (Tests/AutoScale.lean).

## Redundancy kept

The following duplication is kept on purpose, except the first two, which are to be merged.
- `A64.MacLib.Fixed` in Millipede/Target/A64/MacLib.lean duplicates `Load.Fixed` of
  Millipede/Object/LoadExt.lean, which the macOS proofs do not use yet.
- `Lin.Chain` in Millipede/Compile/Lin.lean is `Sel.BChain` of Millipede/Target/SelFrame.lean
  with `main` at the bottom. Merging them edits Lin.lean, which another stream owns.

- `Flat.LoopG` in LowerLoop.lean is generic although it has one instance, because the generic
  statements are shorter.
- `Comp.X64.drive` in Millipede/Link/CDrive.lean repeats the backend's driver behind
  `Sel.select_lower_sound` for x64 and a step relation. The backend's driver runs Lin's step,
  which is a function, and serves every ISA, so it cannot be derived from `drive`, and a driver
  general in both would edit the shared Millipede/Target/SelSim.lean.
- Each ISA proves for itself the laws of its operations, branches, calls and entry sequence, and
  everything else of selection, the call and return cases among it, is shared in Millipede/Target/.
- `scripts/check/differential.sh` and `scripts/check/differential-a64.sh` share only `scripts/check/difflib.sh`.
- `IfaceOp.declare` in `Meta/Iface.lean` defines an interface operation's `req` from the
  structure's `_req` field, beside the one `mp def` defines from its `requires` clause.
- The key-value server keeps its own machine, trace, simulation and read loop in
  Tests/KVSpec.lean, Tests/KVRefine.lean and Tests/FormatKVSrv.lean, which repeat those of
  Millipede/Format/Serve.lean, because its machine is stated over the abstract store.
