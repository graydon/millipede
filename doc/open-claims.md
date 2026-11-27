# Open claims

This file lists what is stated but not proved, what the compiler refuses, what is not built, what
the automation cannot do, and the redundancy kept on purpose.

## Open statements

An open statement is a `def X.Statement : Prop` with no proof, listed on a line of the form
`- \`X.Statement\` — file — what blocks it`. `scripts/audit.sh` accepts such a definition only when
a theorem proves it or when it is listed here.
- `CompileAccepts.Statement` — Millipede/Top/Accept.lean — that the default `compile` accepts
  `revchunks`: the kernel does not finish the budget potential `Sel.potential` (20 minutes).
  Checked by `#guard` in Tests/Witness.lean.
- `X64Windows.Sound.Statement` — Millipede/Top/Platforms.lean — `compile_sound` for x64 Windows, for oracles whose result words are below `2^63` or `2^64 - 1` and programs whose data region is shorter than `2^31` bytes; the unrestricted statement is false because the routine returns `2^64 - 1` for every failure (Tests/Platforms.lean, `statusTrace`): not proved that a call of the routine `mp_win_sys` through the model of `kernel32.dll` satisfies the shared system-call law `Sel.Ops.SysCall`, which needs the routine as an extra function of the selector, the `kernel32.dll` model in `Conv.sys`, and a stack-pointer window below `sp` for the shadow space, which the law does not yet allow; nor that the start sequence leaves the loader model's registers, nor the loader start for `Pe.loadSys`. Tested by scripts/win-check.sh.
- `A64MacOS.Sound.Statement` — Millipede/Top/Platforms.lean — `compile_sound` for arm64 macOS. `A64.MacLib.sound` proves it from the two statements below.
- `A64.MacLib.SysCall.Statement` — Millipede/Top/Platforms.lean — `RegAlloc.A64Reg.PlatOk (A64.MacLib.plat {})`: the run of `bl mp_mac_sys` through the routine and the model of libSystem as `Sel.Ops.SysCall` requires. Blocked by the run of the routine from memory: the entry stretch (the stores into `mp_mac_save`, the GOT address `gotAt`, the slot load), then `go_fileIo` through `trap_agree` with `A64.MacLib.Scr`, block 0, `go_error`, block 1 with a read of the 4-byte `errno` after `writeWord` and the round trip of `-v` for an error word, the restores, and the exit path through block 2 and `go_exit`. The pieces are in Millipede/Target/A64/MacLibRun.lean (`go_leg`, `trap_agree`, `go_fileIo`, `go_error`, `go_exit`).
- `A64.MacLib.Init.Statement` — Millipede/Top/Platforms.lean — the loader state of `A64.MacLib.fmt_load_write` for a linked image satisfies `RegAlloc.A64Reg.InitP (A64.MacLib.plat {})`. Blocked by `A64.Init` for an image with the system segments after its own (the GOT at `lastEnd`, `libPage`, `libData`), by `startAt` of the linked image, and by the GOT address: `lastEnd` of the image is `A64.MacLib.gotAt` of the address of `mp_mac_end`, the last bss region.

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
- On arm64, a frame of 2,096,640 slots or more, data more than 4 GiB from the code, and a
  constant `write` buffer of 2^32 bytes or more are refused. On x64 the frame limit is 2^24 slots.

Some refusals are not gaps but the design or a resource limit. They are terms the borrow checker
rejects, building blocks without a certificate, forms outside the language, the limits of the
64-bit targets and of the cost model, externs other than `write`, `read` and `exit`, and brands
for each arena value.

## Not built

Each of the following is described in the design or a plan and does not exist in the code.

Surface and tooling:
- Three sources of sizes are not checked against `Word.max`. A size variable `n` of a generic
  definition becomes the literal `UInt64.ofNat n` without a check, the length of an array type
  `Arr T n`, which bounds every slice length and index taken from it, is not checked below `2^32`,
  and a loop over sizes whose bound is symbolic is not checked below `2^32` when it is defined.
  Literals, the checked primitives, conversions, `for` counters with a numeral bound and the
  results of externs, which are words, are checked (Millipede/Meta/Elab.lean, Tests/Usize.lean).
- A proof does not know that a size parameter or a size field is at most `Word.max`, because a
  size is a 64-bit word in Lean. A function whose result grows with a size parameter bounds it in
  its `requires`, as `mid` in Tests/Usize.lean does with `hi ≤ Word.max`.
- `mp program` proves the program's safety once, for the opaque `Word.max`. It does not prove it
  once per value of `Word.max` or record the proved widths in the unit file, so a function that
  `requires Word.max = 2^64 - 1` cannot be called from a program.
- `a == b` on two enum variables runs the `match` on `a` before one test of `b`. One comparison of
  the two tags needs a charge that depends on the tags, because Flat's ticks are fixed when the
  program is compiled and must equal Core's steps. A value of 2 bytes, such as `Cls` in
  Examples/Httpd, is not kept in frame slots, because Flat loads and stores only 1 or 8 bytes.
- The kernel's check of a function's normal-form equation grows as the size of the body times its
  depth, and takes about 20 s at eighty jumping statements (Tests/LongBodies.lean has 32). A
  generic definition's `wf` is still decided by the first checker for each instance.
- The commands `#mp_asm` and `#mp_bytes` do not exist.
- The `Usage` record of the design is not built: `Exp.exec` returns a value, a world and steps; frame depth is the static `Exp.stack`.
- There is no configuration for continuous integration, and `scripts/check.sh` is run by hand.
- `inline` definitions with block parameters are not built, because no client needed one.
- Contracts about events: `p.reach` is not derived for an effectful `init` whose contract is not about events.
- `mp format`'s step from the text to the description and `T.toVal` is trusted. A reader of one
  field does not read a union's tag or an element of a repetition. The step bounds of
  `mp format steps` count steps under `CostModel.ones` and hold only when each byte string and
  repetition has as many cells as its bound.
- A program without a table of named functions, which is one not made by `mp program` or
  `mp_entry%`, is lowered and optimised with each callee's body at every call site, so its
  frontend's time grows with the call tree. Inside a generic definition, a call whose argument is
  neither a natural number nor closed, such as an implementation of an interface passed on, has
  no key for that argument in its site's name, so instances of the caller that differ only there
  share the name; `mp program` leaves such a name out of the table and the frontend lowers it at
  each call site. That a table name carries one body is checked by `mp program` and proved by the
  kernel's check of `p.coh`, not proved of the naming. After `inline` without a following `fold`, a program
  in which `fold` would change the call sites of an inlined body is lowered at each call site. The
  kernel's checks of `p.distinct` and `p.coh` grow linearly in the number of functions, about 5 ms
  each for names of sixty characters, 3 ms of it in `p.distinct` and 2 ms in `p.coh`.
- A generic function is lowered only at the instances the program reaches, so a client that reaches
  a new instance recompiles the module that defines the function. The link of modules leaves out
  the functions that the entry does not reach, but it keeps the constant buffers of every function
  of a module, so a program linked from modules holds buffers it never reads.
- There is no label polymorphism: a function whose signature declares labels may be called only
  with arguments at most those labels, and one that declares none is checked again through its
  body in its own module and cited at the policy's top label, `f.flowsTop`, from another module.
  `f.flowsTop` exists only when every parameter's label type is an enumeration or a pair of them.
  A call of a function checked under another policy or under none, such as `Slice.reverse`,
  checks the callee's body again, so its caller imports the callee's module with `import all`
  (Examples/Httpd/Decimal.lean). An `if`
  statement that hands back a structure raises each of its fields by the label of its condition.
- The HTTP server in Examples/Httpd/ has no refinement theorem. Its request-line and header
  parsers are proved against the specification, but `classify` and the router have no contract
  about their result, and the responder and the buffer operations have contracts about bounds
  only, none about the bytes they produce or the calls they make. The machine of Millipede/Format/Serve.lean does not describe the server either,
  because that machine reads the whole input into 256 bytes before it answers and writes each
  response in one call, while the server reads and answers in turn over 1024 bytes, writes a
  response over several steps when a write is short and writes a log line to descriptor 2. Its
  proved stack bound is five to six times the stack it uses and its proved step bound over
  300,000 times the instructions of its largest step.
- Whether an endorsement's reason and cited theorem justify trusting its results is not checked.
  The checker checks that they are given, that the theorem is proved and mentions the endorser or
  a function it calls, and that the endorsement lowers a label.
- Constant time is a statement about the source: nothing relates the steps of `Exp.exec` to the
  instructions or memory accesses of the compiled code, the refusal of secret indices and divisors
  has no theorem, and `mp flow program` has no constant-time mode.
- Images pad their headers and each text and read-only segment to a page in the file, 64 KiB on
  arm64 and 4 KiB on x64: the loader model needs page-aligned file offsets and segment addresses,
  and a layout with segments inside pages, as `ld`'s, needs a model whose mapped pages hold the
  file's neighbouring bytes.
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
- Analyser-driven constant propagation and check elimination: the analyser needs `e.LoopsOk`, which `compile` cannot decide.
- Common-subexpression elimination is not built, because no opportunity was measured.
- Inlining does not apply to callees that write or borrow a parameter, nor to `callRef`.
- `r11` holds no location, because qemu does not destroy it at `syscall`, so the differential suite could not test it.

Modules and brands:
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
  another module is checked by evaluating the implementation's operations, which reads their
  bodies (Tests/Generic.lean and Tests/Differential/GenericFuncs.lean import the arenas with
  `import all`).
- The cost proofs of Examples/Httpd/ walk the bodies of the functions of Examples/Httpd/Bytes.lean,
  so they import it with `import all`, and an edit of a body there rebuilds the five modules of the
  cost proofs in turn, about 450 of the 470 s that `lake build` then takes. A cost contract that
  callers cite without the callee's body would leave only the program's module and its step bound.
- A proof that unfolds the normal form `f` in `f`'s own module, as the proof of a contract does,
  makes Lean add `f`'s equation lemmas to the module's public part, and their statements hold the
  body, so an edit of the body of such a function rebuilds the modules that import it.
- The static cost of a parser generated by `mp format` reads the bodies of the library's parsers,
  so a module that bounds the cost of a generated parser imports `Millipede.Format` modules with
  `import all` (Tests/FormatGen.lean, Tests/FormatKV.lean).
- The exported value of a sealed type, such as the `Inhabited` instances of `Cap`, `Pool.Key` and
  the log of Tests/Log.lean and the body of `Cap.mint`, uses the type's private constructor, and so
  does the code that `deriving Data` adds, so each sets `backward.privateInPublic` locally.

Contracts and quantities:
- `f.safe` and `f.spec` are two proofs, where obligations.md asks for one `vcgen` run.
- `exactTo` and `cmp` across scales are not built.
- The casts `KiB n` and `q.val` are not listed by `#mp_report`, a unit cannot have a scale given
  by a size parameter, and the only carrier is `U64`.
- The listing of wrapping operators covers indices and slice bounds only, not loop bounds,
  conversions of quantities, or flows through fields and arguments, and `scripts/audit.sh` does
  not check it.

Values that stay in memory, which is sound and costs only code size:
- A field smaller than a word, which shares a word with other fields, keeps its variable in memory.
- A `case` with a renumbered rest keeps its value in memory, which only hand-written splits use.
- Only scalar parameters of one word are passed as words. Parameters of several words, and those
  beyond the first `FR - REXT`, are copied into the callee's region.
- The accumulator of a loop body with carried variables goes through memory.
- A loop body's value goes to slots after the loop variables' and is moved one word at a time.
- The binders of borrow continuations and of a reference call's result stay in memory.

## Automation limits

Each of the following is provable but not proved automatically.
- Under a contract about events, the automatic attempt finds a loop's invariant only when the
  contract is `events = t` with `t` naming the loop's bound (Tests/EnsuresEvents.lean, `putEach`),
  and `mp_auto` reports a wrong invariant as the goal `False` rather than at the invariant.
  `mp_auto` on obligations passes the `post` of a callee's contract about events to `grind`,
  which rejects it, so it fails on such a caller (`mp_safe` and the automatic attempt leave it
  out). Both are in Millipede/Meta/Auto.lean.
- The analyser does not read bounds on fields of reference parameters or a callee's `ensures`,
  only `requires` on word parameters.
- The analyser does not handle `Slots` cells, `put` and `take`, or a callee's `requires`.
- The analyser widens bytes twice, loses growth through an inner loop, and relates by one comparison.
- Automatic loop invariants are only the postcondition and then `True` for a contract, and
  `requires`, `ensures` and both for obligations. Other invariants are written by hand, and
  loops are matched to invariants by position.
- `Exp.LoopsOk`, a hypothesis of the analyser, is proved for each definition by `rfl`, not decided.
- With `mp.autoSafe false` the analyser does not run.
- `inBase_def` does not fire on a variable of type `Q u`, so specifications state it as `UInt64`.
- In a proof by hand, the goals of `vcgen` have anonymous hypotheses, which the messages of the
  automatic attempts name.
- No simp lemma covers `&&` or `||` with a call on the right, a case that was not reproduced.
- A contract's predicates are unfolded only when they are defined in the current file or tagged
  `@[mp_auto]`.
- `Bump`'s proofs pass the `BumpInv` lemmas to `mp_auto` by hand, to keep them out of other calls.
- When `p.safe` was not generated, `example : p.Safe := p.safe` fails with Lean's own message
  "Invalid field `safe`", and only the info of `mp program` above it names what is missing.
- There is no `#mp_explain` of a goal, and an `mp def` cannot take a string, so a function that
  chooses among messages chooses at each extern call.
- The automatic attempt at a function's obligations can find a proof that unfolds a loop over a
  large array, which the kernel does not check within `mp.autoSafe.kernelHeartbeats`; the
  obligations are then left for `mp prove` (Tests/Overflow.lean, `fillOff`). The attempt's own
  cost grows with the variables in scope, and a long function can exceed
  `mp.autoSafe.maxHeartbeats`, which the message names (Tests/AutoHints.lean). A function that
  chains many calls of callees with contracts is proved after plain `mp_auto` fails, by
  `mp_auto_calls`, which proves a chain of forty calls within the default budget
  (Tests/AutoScale.lean). The normal form
  is checked at a cost independent of the loop bounds (Tests/LoopBounds.lean).

## Redundancy kept

The following duplication is kept on purpose.
- `Flat.LoopG` in LowerLoop.lean is generic although it has one instance, because the generic
  statements are shorter.
- Each ISA proves for itself the laws of its operations and branches, arm64's `jz` by `cbz`, and
  the entry sequence, in Millipede/Target/X64/, Millipede/Target/RV64/, Millipede/Target/A64/ and
  Millipede/RegAlloc/, and everything else of selection is shared in Millipede/Target/. The
  selectors build their call and return blocks with the shared builders of Target/SelCode.lean,
  Target/SelCall.lean proves the call and return cases once from an ISA's `CallOps.Laws`, and each
  ISA proves its call laws, in X64/CallLaws.lean, RV64/CallLaws.lean and RegAlloc/A64CallLaws.lean.
- `IfaceOp.declare` in `Meta/Iface.lean` defines an interface operation's `req` from the
  structure's `_req` field, beside the one `mp def` defines from its `requires` clause.
- `scripts/differential.sh` and `scripts/differential-a64.sh` share only `scripts/difflib.sh`.
- The key-value server keeps its own machine, trace, simulation and read loop in
  Tests/KVSpec.lean, Tests/KVRefine.lean and Tests/FormatKVSrv.lean, which repeat those of
  Millipede/Format/Serve.lean, because its machine is stated over the abstract store.
