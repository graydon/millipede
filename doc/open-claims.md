# Open claims

This file lists what is stated but not proved, what the compiler refuses, what is not built, what
the automation cannot do, and the redundancy kept on purpose.

## Open statements

An open statement is a `def X.Statement : Prop` with no proof, listed on a line of the form
`- \`X.Statement\` — file — what blocks it`. `scripts/check/audit.sh` accepts such a definition only when
a theorem proves it or when it is listed here.
- `X64.runNested.Statement` — Millipede/Target/X64/SelectCall.lean — that every Lin state an
  x64-selected program reaches under its machine run's stack oracle has nested blocks: the
  simulation gives it for related states, and a Lin state after the machine halts is not related.
- `Mod.foldCheck_complete.Statement` — Millipede/Object/ModuleSound.lean — that the check of the
  modules' numbering accepts every split the driver makes: proving that each module's function,
  renumbered through the private copies, the module's own numbering and the combined layout, is
  the linearized function needs the order of a module's functions and the name maps of the split
  and the copies to be proved correct. `Mod.foldCheck_entry` proves the entry function's part.
- `CompileAccepts.Statement` — Millipede/Top/Accept.lean — that the default `compile` accepts
  `revchunks`: the kernel does not finish the budget potential `Sel.potential` (20 minutes).
  Checked by `#guard` in Tests/Witness.lean.
- `Httpd.Amplify.Statement` — Examples/Httpd/Amplify.lean — that the server takes at most 10,000
  steps per byte moved and 10,000 per extern call under `X64.costModel`, counting its own steps and the
  kernel's declared cost of each call. `Program.amplification_of_potential` reduces it to a bound
  on each reactor step with a potential on the root, and `findEnd`, `decAt`, `parseReqLine`,
  `routeAt`, `InBuf.compact` and `InBuf.fill` have contracts by the bytes they examine or move
  (Examples/Httpd/FindCost.lean, ReqCost.lean, FillCost.lean). Open: the contract of `classify`,
  the bound on each step from the root, and a tighter bound on `parseHeaders`, which charges 13,317
  steps per byte of the header block (Examples/Httpd/HeadersCost.lean), so these contracts support
  about 15,000 steps per byte where 10,000 are needed. Most of the charge is the extra run of its
  loop that each of a line's seven searches pays, because a loop's cost counts its last test of the
  condition as a whole iteration. Four runs stay within both bounds, checked after every step by
  `#guard` in Tests/HttpdAmplify.lean.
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

## Frozen until design B is in place

The library `MillipedeLink` holds the proofs of `Millipede/Link` about modules linked with each
other and with C. It is frozen until the calling convention of design B is in place, so
`scripts/check.sh` does not build it and `scripts/check/audit.sh` counts neither its theorems as
proofs nor its statements as open. Its statements are listed here with their files, the open ones
with what blocks them. The library also builds Millipede/Target/X64/AbiExt.lean and AbiFoot.lean, the run of a
function entered from outside the program, which only the Link proofs use. AbiExt and the
Windows start (Millipede/Target/X64/WinInit.lean) still state the frame size without the data block
that `X64.frameBytes_eq` now counts. The Link files that read the stack bound or the call
convention, Millipede/Link/EntryStack.lean, CallSym.lean, CDriveProof.lean, LinkShape.lean,
OpenLin.lean, ModuleOf.lean and SrcStack.lean (`callBytesH`), are not ported to frames that hold a
data block or to the stack oracle of the machine run, and are ported with the rest of the library.
The C-call proof there does not yet cover a C function that writes an out-buffer lying in a stack
block, which Lin allows for any live block.
- `Comp.X64.CRun.Statement` — Millipede/Link/CCallSound.lean — proved in the frozen library.
- `Comp.X64.CDrive.Statement` — Millipede/Link/CCallSound.lean — proved in the frozen library.
- `Comp.X64.CEnv.Statement` — Millipede/Link/CCallSound.lean — proved in the frozen library.
- `Comp.X64.CallSym.Statement` — Millipede/Link/CallSym.lean — proved in the frozen library.
- `Comp.X64.SelectAbi.Statement` — Millipede/Link/X64Link.lean — proved in the frozen library.
- `Comp.X64.ExportCore.Statement` — Millipede/Link/SrcLink.lean — proved in the frozen library.
- `Comp.X64.ExportCost.Statement` — Millipede/Link/SrcLink.lean — proved in the frozen library.
- `Comp.X64.CCallSim.Statement` — Millipede/Link/CCallSim.lean — proved in the frozen library.
- `Comp.X64.OpenAbi.Statement` — Millipede/Link/ModuleOf.lean — proved in the frozen library.
- `Comp.X64.ExportStack.Statement` — Millipede/Link/SrcBound.lean — proved in the frozen library.
- `Comp.X64.CCallSound.Statement` — Millipede/Link/CCall.lean — proved in the frozen library.
- `Comp.X64.EntryMachine.Statement` — Millipede/Link/LinkEntry.lean — proved in the frozen library.
- `Comp.X64.CDriveLaws.Statement` — Millipede/Link/CDrive.lean — proved in the frozen library.
- `Comp.X64.srcPreDom` — Millipede/Link/SrcOpenLower.lean — asks `FnTable.Coh` of the added
  functions, which no Bool check decides, because a Core call site holds its callee's `requires`
  as a proposition, so `Exp` has no decidable equality.
- `Comp.X64.EntryCalls.Statement` — Millipede/Link/SrcMain.lean — that the entry module of a
  safe program's split, whose imports meet their contracts, calls each import on its precondition
  at every step of its open run, which never ends. `entryCalls_of_coh` proves it from one fact that
  nothing gives: the optimized program's `init` and `step` call each added function with that
  function's body (`Exp.Coh`). The Core passes rewrite the bodies of called functions, so a body in
  the optimized program can differ from the added function of its name, and the driver's checks
  compare only their lowered code.
- `Comp.X64.LinkModules.Statement` — Millipede/Link/LinkModules.lean — that modules compiled one at
  a time, each from its own source, linked into an x64 Linux ELF file give the conclusion of
  `compile_sound` for the entry module's source program. Each import meets its whole contract from
  its exporter's own compile, stack and cost included, and two steps block the statement. The entry
  module's calls of imports meet their preconditions only given the fact that
  `Comp.X64.EntryCalls.Statement` lacks. The trace and the file's stack and step bounds are proved
  only through the lock of the linked program to the linearization of one whole source program,
  which the entry module's source alone does not have.
- The per-pass stack lemmas of Millipede/Link/SrcStack.lean (`needsOpen_le_of_shrinks` and the
  `*_shrinks` lemmas) repeat the per-function steps of the whole-program stack lemmas in
  Millipede/RegAlloc (`stackBytes_le_of`, `Passed.stackBytes_le`, `stackBytes_le`), which stay
  separate because restating those as corollaries rebuilds the whole library and its other targets.
- A module refuses a call that passes reference arguments to a function of another module
  (`Mod.openImpsNamed`, Millipede/Top/Modules.lean), because `srcPreDom` covers imports whose
  parameters are all words kept in frame slots. Passing references across modules as C pointers,
  round 1 of the design-B stack model, lifts it.

## Still refused by `compile` (open)

`compile` refuses each of the following with an error that names it, so `compile_sound` is not
affected.
- A call that needs more than six argument words, counting its parameters and the hidden result
  pointer of a result larger than two words, is refused, as the lowering never passes arguments on the stack.
- A borrow of two places, the Core term `Exp.borrowMut2` (Millipede/Core/Exp.lean), is refused by
  `Exp.memOk` unless its place is two elements `p[i], p[j]` of a contiguous array or a view, because
  the lowering takes the two addresses from that place's address code.
- A module compiled on its own refuses a function whose stack, with each import counted at the
  stack its signature records, exceeds `Mod.maxStack`, 2^47 bytes (Millipede/Object/Module.lean),
  because an export's contract answers only from a placement of its blocks, which exists only for a
  stack that fits below the top of the address space.
- A module split refuses a function whose result type has padding, such as a struct of a byte and a
  word, or whose result type the function table does not give (`Mod.split`,
  Millipede/Top/Modules.lean), because the padding bytes of a result may differ between stack
  placements and an export's contract needs results that are their encoding.
  `Mod.split_firstPadded` states that a successful split has neither. A result type without
  padding is `Data.Canonical`, so its value fixes its words, when it is `Ty.Built`
  (`Ty.Built.canonical_of_padFree`, Millipede/Core/Data.lean); a type with a hand-written
  `Data` instance need not be, because the universe of `Data` instances is open, and nothing
  records that the result type of an `mp def` is `Ty.Built`, so an S8 theorem about the result
  words assumes `Data.Canonical` of the result type.
- A `&mut` borrow body or reference callee is refused when it does not hand back its references
  in place, which only Core terms written by hand can do.
- A `&mut` argument through a `Slots` cell is refused when the cell is not reached by certified
  fields and is written back after another `&mut` argument on the same root.
- A slice view is refused when it is used whole other than by passing it on.
- A place with a selector under a slice or a pair is refused, which only hand-written Core has.
- An extern call that writes is refused unless its output is exactly one mutable slice or, for a C
  function, exactly one `&mut UInt64` parameter that receives the second result word.
- `compile` refuses a call of a C function (`mp extern c`), because Millipede's linker resolves
  no symbol outside the program; `Compile.objectC`, which `mpc --object` runs, compiles the program to an object for
  the system linker on x64 Linux, whose run is proved sound under an assumption about what the
  system linker and the loader do. Arm64, RV64 and module-by-module compiles refuse C calls. A C function that returns two
  words declares its second word as a `&mut UInt64` parameter, and the result type
  `(UInt64 × UInt64)` is refused because Core binds one result word. The x64 selector accepts such
  a call only when the address of the second word's place is in a preserved register and the call
  has no output slice, and an event does not record the second word, so a trace shows a two-word
  call's first word only. A constant buffer of
  2^64 bytes or more passed to a C function is refused, because its length must fit a word.
- On arm64, a frame of 2,096,640 slots or more, data more than 4 GiB from the code, and a
  constant `write` buffer of 2^32 bytes or more are refused. On x64 the frame limit is 2^24 slots.

Other refusals follow from the design or a resource limit: terms the borrow checker rejects,
building blocks without a certificate, forms outside the language, the limits of the 64-bit
targets and of the cost model, externs other than `write`, `read` and `exit`, and brands for
each arena value.

## Not built

Each of the following is described in the design or a plan and does not exist in the code.

The test of the call count seeds the bug in `Blocks.push`, not in a mutant
Lin step.

A callee that returns through a hidden result pointer computes the result in its own memory and
copies it through the pointer when it returns, where the plan has it compute the result straight
into the caller's destination.

The arm64, RV64, Windows and macOS backends are out of the default build and gate: their
soundness theorems, proofs, tests and gate stages are in the library `MillipedeOther`, which
`scripts/check-all.sh` builds and which may fail to build. Bringing a target back means moving it
to the standard convention as x64 is, with its laws restated over a `prep` that may refuse, its
mutant and differential stages green under the recalibrated cost model, and its module
compilation where x64 has one, and then moving its modules, tests and stages from `MillipedeOther`
and the `other` stages of scripts/check/run-tests.sh back into `Millipede`, `Tests` and the gate.

Calls by signature: `Exp.call` and `Exp.callRef` over an `FMem` of the environment `fnSigs` have a
meaning, a safety condition and a cost, but `Exp.stackBytes` counts nothing for them and the
lowering of a term does not accept them. `mp def f` emits `f.lexp`, which calls by signature, next
to `f.exp`, but only `f.close_eq` and `f.lexp_named` are stated of it. The lowering of a call still
reads the callee's closed body for the layout of its parameters and result, and a program over a
library (`LibProgram`, Millipede/Core/LibProgram.lean) compiles through its closed program, so its
stack and step bounds are the closed program's. Over libraries these gaps remain:
- no stack measure of a library exists, so inlining a call by signature has no stack theorem; it admits only bodies
  that `inlFits` accepts;
- a `callRef` by signature is not inlined;
- `fold`, `dce`, `strength` and `shortc`, the analyser (Millipede/Analysis/) and the flow checks (Millipede/Flow/)
  are defined at `fnSigs = []` only, so they do not run on a body that calls by signature;
- `FLib.cost` of an inlined library is not proved pointwise at most the original's, which needs `Exp.cost` monotone
  in its cost environment; each inlined body is proved to take no more steps (`inlineBody_steps`);
- `BodyMap` and `Exp.mapCalls` rewrite the bodies that `callB` carries and go with it.

Surface and tooling:
- On arm64, programs of the differential suite, `addClamp` and `mEnumArr` among them, select
  under the standard convention to more instructions per reactor step than `A64.costModel` charges, with
  the Core passes off or on, so `compile` refuses them, until the cost model is calibrated again
  (`scripts/agent/kappa.lean`).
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
  argument and other copies are one store per word.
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
  `FR - REXT` or past the six argument words are kept in memory.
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

The following duplication is kept on purpose, except the first item, which is to be merged.
- `A64.MacLib.Fixed` in Millipede/Target/A64/MacLib.lean duplicates `Load.Fixed` of
  Millipede/Object/LoadExt.lean, which the macOS proofs do not use yet.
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
