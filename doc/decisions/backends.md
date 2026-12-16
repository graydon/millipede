# Backends, object formats and systems

These notes cover the shared backend layer, optimiser passes over Lin, each target's choices,
object formats, operating systems, and how a result passed through a hidden pointer is called. The
standing rules on targets and on the trusted models are in `doc/decisions.md`, under "Targets" and
"Trust".

## The shared layer

- `Millipede/Backend/` holds the toolchain and target records, `Backend/Toolchain.lean`; the branch
  pass and register allocation over any register file a `RegConv` describes; the frame layout
  `Backend.Frame`; the assembled function `Backend.AsmOut` and its placement, `Backend.emitModule`;
  the form table of a 32-bit encoding, `Backend.FormTable.find?_eq`; the frame of a target whose
  save slots serve only system calls; the system-call model `Backend.SyscallAbi.perform`; and a
  function's bytes patched as the linker patches them, `Backend.patchedBytes`. x86-64 keeps its own
  patching of a 32-bit relative field.
- The frame layout is shared because x86-64 and AArch64 both keep a 16-byte record of the caller's
  frame pointer and return address at the top of the frame, callee-saved registers below it, and
  everything else addressed from the stack pointer.
- Selection is written once, `Backend.SelKit.select`, and each target gives a `SelKit`: moves, frame
  convention, the code of a binary operation, address, load, store, conditional jump, system-call
  setup, prologue head and epilogue. What selection must achieve is stated once,
  `Backend.SelTarget.SelectCorrect`; a target proves `SelTarget.Laws` and `SelTarget.Patterns`, and
  `Backend.select_correct` proves the rest. `SelTarget.OneStep` speaks only of plain instructions,
  because RISC-V takes a long branch in two steps.
- Selection refuses a function whose frame and parameter words reach `2^63` bytes, because beyond
  that the caller's stack words wrap onto the callee's spill slots. `Millipede.Tests.RV64` checks
  it.
- An object format, `ObjectFormat` of `Object/Format.lean`, is the writer and reader of relocatable
  files, the linker, the writer of executables and the loader model. `ObjectFormat.Verified` is what
  each proves: reading back an object gives it, the loader starts a linked image in
  `Loader.Loaded.ofImage`, and the stack is placed as `Loader.StackPlaced` says. ELF, Mach-O and PE
  are proved by `elf_verified`, `macho_verified` and `pe_verified`. Shared parts are the
  little-endian fields and string tables of `Object/Bytes.lean`, segment placement of
  `Object/Image.lean`, and the linker and loader state of `Object/Loader.lean`.
- The linker refuses an object for another machine than its own. Relocation kinds are shared, and
  `call26` and `jal` patch the whole instruction word.
- An operating system, `Os` of `Backend/Os.lean`, is how a system call is made, the entry symbol,
  and the functions every executable imports. The calls a program may make are the same on every
  system, by their x86-64 Linux numbers. A system with a table of service functions has each system
  call turned into a call by `Backend.callServices` before register allocation, and refuses a number
  its table lacks. The loader's stack is `ObjectFormat.stackResidue` above a multiple of 16: 8 on
  Windows, which calls the entry, and 0 elsewhere.
- An executable that imports functions from shared libraries is linked by `Linker.linkImports`,
  which puts first an object of thunks, one per import, each jumping through a word of `.data` the
  system's loader fills. The machine model treats a call that reaches a thunk as a call of the
  function it names, so the thunks' code and the system's loader are trusted.

## The optimiser

- The optimiser's passes run over Lin between the branch pass and allocation, one function at a
  time, as `Backend.passes` lists them for the target's `RegConv`, and `Toolchain.optReport`
  reports what each target's passes do. A pass is an `Opt.Pass`: its rewriting of the code and its
  trust, a theorem or a checker with a theorem, so adding a pass is one entry of the list, and
  `Opt.optimise_keeps` covers the list. A pass whose output its checker refuses, or that drops a
  tick or grows the code without leave, is skipped for that function and never fails the compile.
- `Backend.runFn` takes the width of the target's words, 64 on every target built, and the passes
  compute at it, so constant folding evaluates wrapping, shifts, comparisons and the signed
  operations as the semantics does at that width. `Backend.runFn_sound` holds for every positive
  width, of the code the backend gives at that width.
- Constant folding is proved rather than validated: its rewriting is a function of facts
  computed from the old code, its proof is a step-by-step simulation, and the facts it assumes at
  labels are checked by `ConstFold.hintsOk`. The module is 731 lines with its proofs. It keeps facts across a label only when every
  jump to the label comes before it, which covers the join of an `if`; at a loop's head it keeps
  none.
- A slot is replaced by its constant only below `ConstFold.substLimit`, 2048, which AArch64 and
  RISC-V encode in the instruction, so a large constant stays in its register and is not
  materialised at each use. Allocation already drops a `mov` or `bin` whose slot is dead, so the
  pass leaves dead definitions to it.
- Measured with `set_option mp.optReport true` and `scripts/bench.sh`: ChaCha20's double round is
  still 407 instructions against 305 from `gcc -O1`, as before the pass. In X25519,
  `k[keyLen - 1]` now computes its index 31 when the module compiles, and the address is still an
  `add` of the base and 31, which addressing by base and offset would remove. A check of such
  an index against a constant length folds into `jmp` or `tick 0`.
- Costs: `Backend/Pipeline/Opt.lean` elaborates in 2 s and `ConstFold.lean` in 7 s. `mp unit` of
  CtA, with the report, takes 32 s in all.

## Copies and register allocation

- Copy propagation, `propagateCopies` of `Backend/Pipeline/CopyProp.lean`, is a proved pass of the
  optimiser. Its analysis is unproved and a proved check, `checkCopies`, accepts its copies before
  the pass uses them, so the proof is a lockstep simulation, `propagateCopies_keeps`. The analysis
  is one forward pass that assumes nothing at a label a later jump reaches, so a copy reaches a
  join of an `if` and not a loop's head. It keeps at most 32 copies before an instruction, so its
  time is linear in the code. The pass leaves the moves in place and allocation drops the dead ones.
- Measured on 2026-12-15, before the change and after it with OF's constant folding merged:
  ChaCha20's double round stays at 407 instructions. Its 32 Lin moves were already coalesced by
  the allocator before this work, and its excess over gcc's 305 is elsewhere: 32 rotations of four
  instructions where gcc has one `rol`, 64 32-bit masks `mov %eXX,%eXX`, and the results of the
  first four quarter rounds stored to the frame and loaded back, 48 stores, 48 loads and 40 `lea`.
- Most of the register-to-register moves that remain are the copies a two-address instruction
  needs when its first operand stays live, the moves into argument registers at a call, and the
  traffic through `r11` of a spilled slot. The allocator now prefers the register a call or a
  return passes a slot in, and the location of an operand an operation reads into its destination.
  When colouring in slot order spills, it also tries the spills that a colouring by weighted uses
  per live instruction picks, and keeps whichever spills less weight. On x86-64, instructions per
  function: Poly1305's `polyBlock` 263 to 192, `polyFinish` 176 to 164, BLAKE2s's `mix` 139 to 102,
  `hashInto` 204 to 172, `loadBlock` 120 to 109; the Poly1305 module 798 to 684 and BLAKE2s 2882 to
  2787. Copy propagation alone gave 5 and 10 of these. The LZ4 decoder's functions lose one to
  three each.
- Choosing the spills by priority for every function made functions with no spill longer, because
  slot order follows the code and puts a slot's hints before it. Hence the two colourings and the
  choice by weight.

## The targets

- On x86-64 the high word of a product is `mul r11` with the left operand in `rax`, and the pattern
  moves it from `rdx` to `r11`. Like a division it keeps `rax` and `rdx` in their save slots when
  they are live, `wideStart` and `wideRestore`, but it has no branch. `mulx` would need BMI2, which
  the target does not assume.
- A signed division on x86-64 is `cqo` and `idiv`. `idiv` faults on the quotient that overflows,
  `-2^63 / -1`, which Flat defines, so `signFix` first multiplies the dividend and the divisor by
  -1 when the divisor is -1, making it a division by 1. AArch64 has `sdiv`, with the remainder by
  `msub`, and neither faults; RISC-V has `div` and `rem`, whose result for a zero divisor is fixed
  up by the divisor's `sltu` with zero, as for the unsigned division. An arithmetic right shift is
  `sar`, `asrv` and `sra`, and a signed comparison `setl`/`setle`, `cset` with `lt`/`le`, and
  `slt`, with `sle` as the negation of the swapped `slt` on RISC-V.
- The calling-convention test passes `Int64` as C's `long`, `UInt32` as `unsigned` and `Int32` as
  `int`, and the trampolines leave garbage above a 32-bit result where the convention allows it.
  `Lower` sign-extends 32-bit scalar arguments passed to C calls, matching the RISC-V LP64
  convention for both `Int32` and `UInt32`, and sign-extends 32-bit scalar returns in `emitReturn`
  across 64-bit targets, where x86-64 and AArch64 ignore the upper bits. `Flat.Stmt.call` and
  `Lin.Instr.call` carry whether a call targets C, keeping Millipede calls and system-call
  whole-word events unchanged while `ArgHolds` tracks the sign-extended form for C calls and
  `resultWordsFor` tracks the sign-extended return word. A 32-bit value from C is sign-extended or
  masked by the caller from its low bits, so its upper bits do not matter on any target. The test
  suite verifies values of `2^31` or more and negative `Int32` values in both directions, including
  stack arguments and full 64-bit register checks on RISC-V, and the seed `missing-sext` catches
  missing sign extension in both directions.
- On x86-64 a system call's fourth argument goes in `r10`, which a parallel move may not name, so
  `syscallSetup` moves into `rax`, `rdi`, `rsi`, `rdx`, `rcx`, `r8` and `r9` and then copies `rcx`
  to `r10`.
- AArch64 Linux keeps `x16` and `x17` as scratch registers and `x30` as a third inside one pattern;
  `x18` is never allocated. A system call saves each register it overwrites that is live after it;
  saving every such register regardless of liveness gets stuck on an undefined register. Every frame
  word is addressed from `sp` with the scaled 12-bit offset, so a frame over 32760 bytes is refused,
  and a function longer than one MiB, the reach of `b.cond`, is refused. An address not in a
  register is built in `x16` with the offset in `x17`. The reactor zeroes every register first, and
  the model is stuck on reading an undefined one. Segments are aligned to 4 KiB, which a kernel with
  64 KiB pages refuses. AArch64 and RISC-V Linux share the kernel's generic system-call table,
  `Backend.genericNumber`, and record events under the x86-64 numbers.
- RISC-V 64 Linux is RV64IM without compressed instructions, LP64, soft-float ELF. It keeps `t5` and
  `t6` as scratch and `t4` for frame words beyond a 12-bit offset, so no frame is refused for size;
  `gp` and `tp` are never allocated. A call is `jal ra`, which reaches 1 MiB, and the linker refuses
  further; `auipc` and `jalr` reach further but are two instructions under one relocation. A
  function shorter than 4 KiB has single conditional branches, and a longer one inverts every branch
  over a `j`, so the assembler stays one pass. `divu` and `remu` by zero are corrected to Lin's 0 by
  multiplying with `sltu`. The model does not check `sp`'s alignment, which Linux does not fault on.
- arm64 macOS reuses the AArch64 backend with Mach-O. macOS has no stable system-call interface, so
  `Os.macos` calls libSystem's `_read`, `_write`, `__exit` and `_exit`, imported from
  `libSystem.B.dylib`, and dyld calls the reactor through `LC_MAIN`. `A64.macosStep` is the trusted
  model of those entry points. The writer gives no code signature, so an executable must be signed
  with `codesign -s -` before it runs. No macOS machine runs the tests; `scripts/test-macho.sh`
  checks the files with the LLVM tools. Mach-O keeps the addend of `ARM64_RELOC_UNSIGNED` in the
  patched word and has no single arm64 relocation for `pc32`. The writer spells names as bytes,
  since proofs cannot compute the bytes of a string.
- x86-64 Windows reuses the x86-64 backend with COFF and PE32+. Every program links a runtime,
  `__mp_read`, `__mp_write` and `__mp_exit`, which take System V arguments and call kernel32's
  `ReadFile`, `WriteFile` or `ExitProcess` on `GetStdHandle(-10 - fd)`; `exit_group` is refused.
  `X64.windowsStep` is the trusted model of kernel32's entry points. Its standard handles come from
  `LoadConfig.stdHandles`, so a theorem holds for every choice of them, and the loader refuses
  handles that are not three distinct ones. The runtime is trusted until `X64.RuntimeCall.Statement`
  is proved. A read or write count takes 32 bits, so a run matches its source only while each asks
  for fewer than `2^32` bytes. Calls between Millipede functions keep System V, so only the runtime
  makes Win64 calls; calling C needs the Win64 convention in selection.
- A PE executable is `DYNAMIC_BASE` and `HIGH_ENTROPY_VA` with no base relocations, since a linked
  image holds no absolute address. It reserves and commits the same 1 MiB of stack, so frames need
  no probes, and the loader model refuses a configuration whose stack is larger than that. Each
  import has its own descriptor, and the loader model takes the thunk of the import whose word is
  `n` bytes into the import table to be the code `n` bytes into the first section, as Millipede's
  linker places it, which puts that placement in the trusted model.
- A call of a libSystem function or of the Windows runtime counts as a call of C in `Driver.bounds`,
  so such programs that make system calls have no stack or step bound. Declaring the service
  functions with bounds would give them back.

## Results through a hidden pointer

- On the Linux targets and macOS, a function whose result goes through a hidden pointer takes and
  passes it as the platform's C convention does. The kind of a function is a `Bool`, whether its
  result is hidden: `Lin.Fn` records its own in `hiddenResult` and the symbols it calls at a hidden
  signature in `hiddenCalls`, Millipede and C alike. A `Bool` keeps `SelTarget` free of Core's
  types.
- `RegConv.argRegs` gives the argument registers of each kind from the optional `hiddenArgs`. x86-64
  has none, since System V passes the pointer first and returns it in `rax` as the word convention
  does. RISC-V passes it as the first word, so the kind changes no register. AArch64 names `x8` and
  then `x0` to `x7`.
- `SelTarget.ArgsAt`, `EntryOk`, `Realises` and `RealisesWithin` take the kind, and a callee's
  realisation is at the kind its caller's `hiddenCalls` gives. `hiddenAt` says the list matches the
  machine's C entries only on a target with `hiddenArgs`. Every call at a hidden signature on such a
  target uses `selectCallHidden`, which copies no result and passes words past the registers on the
  stack. The reactor enters `init` and `step` at the word kind.
- `scripts/test-abi.sh` runs calls in both directions on AArch64 and RISC-V, with the seed
  `hidden-pointer`. Its `abi_enter` keeps the caller's registers in static memory so that a
  Millipede function called from C finds its stack arguments where C put them.

## Addressing by base, index and scale

- `Backend.fuseIndex`, in `Backend/Pipeline/IndexAddr.lean`, turns a load or store through `t`
  into Lin's `loadIdx` or `storeIdx` of a base, an index and a scale when the instructions
  immediately before it are `u := index * 2^scale; t := base + u`, with a scale of 0 to 3, or
  `t := base + u`. Keeping those two instructions preserves instruction indices and labels. The
  pass is proved by `fuseIndexFn_runs`, because no label falls between the address computation and
  the access, so execution reaches the access only through them, and the invariant `Inv` tracks
  the words they wrote.
- The pass runs in `Backend.passes` as `fuseIndexPass` after dead-store elimination for any target
  whose `RegConv` sets `indexed`. x86-64 and AArch64 both set it. On x86-64, selection reads
  `[base + index * 2^scale + disp]` in one instruction, stores a word in a register there in one
  instruction, and uses `lea` and a store when the word is an immediate or in a spill slot. On
  AArch64, selection reads or writes `[base, index, lsl #k]` in one instruction `ldrIdx` or
  `strIdx` when `offset` is zero, the scale is zero or matches the width, and a store's word is in
  a register, and computes the address into `x16` with `addrIdx` otherwise. RISC-V refuses the
  indexed forms in selection, so its laws hold vacuously and the pass does not run on it.
- Lowering is unchanged because a pass after it keeps lowering's proofs as they are, whereas
  emitting the form in lowering would change `Lower.Sim.found_index` and every target's selection
  at once.
- A dead sum `t` alone would leave its product `u` behind if every dropped instruction's reads had
  to be live. `AllocCheck` exempts a dead definition that allocation drops, which keeps
  `AllocCheck.sound` without a new argument, and the allocator computes liveness after removing
  dead definitions, adding one liveness pass per function.
- Measured on x86-64 with `scripts/bench.sh`, `crc32` runs at 1.11 times `gcc -O1`, `fnvUpdate` at
  0.94, `isqrt` at 1.35 and `doubleRound` at 1.52, and the double round stays at 407 instructions
  against 305 from `gcc -O1`. One-instruction register stores leave zero `lea` instructions over
  SIB operands in `Blake2s`, `Aead` and `Poly1305` and one in `Lz4Encode`, alongside 11, 16, 1 and 6
  SIB stores and 46, 17, 5 and 8 SIB loads; `Examples.Basic` has 211 instructions and `Udp` 864.
  On AArch64, enabling `indexed` drops `Basic` from 208 to 199 instructions, `Udp` from 1117 to
  1113, `Blake2s` from 2026 to 1910, `Aead` from 1866 to 1810, `Lz4Encode` from 834 to 816 and
  `Poly1305` from 731 to 723, emitting 46, 17, 8 and 5 `ldrIdx` and 11, 16, 6 and 1 `strIdx`
  instructions in the last four. `mp emit` takes 1.37 s on `Basic`, 1.49 s on `Wg`, 1.56 s on
  `Blake2s` and 1.57 s on `Aead`, and `SelPatternsIdx.lean` and `SelOkIdx.lean` elaborate in 1.0 s
  and 5.7 s.
- Shorter selected code lowers declared costs, which `Driver` takes from the length of the
  selected code, so `Udp.crc32` declares `2^30` and `Tests/Programs/CostCalls.lean` reflects the
  smaller cost.

## Strength reduction of loop addresses

- `Strength.reduceCode` of `Backend/Pipeline/Strength.lean` finds a loop from a `jmp` back to a
  label whose only entry falls into that label and which calls nothing. Its basic induction slots
  are the slots it writes only by `i := i + c`. An address `u := i * k; t := base + u`, or
  `t := base + i` for bytes, whose base the loop does not write and whose slot `t` is read only
  after it in the same block is computed once before the label, stepped by `c * k` before each step
  of `i`, and its multiply and add in the loop become `tick 0`, which selects to nothing. Before
  each entry to the loop one or two instructions are added, so a run is longer by at most two
  instructions for each entry to a loop and never longer otherwise.
- The pass is validated by `Strength.check`, which lines the new code up with the old by `unpad`,
  putting `tick 0` in the old code where an instruction was inserted, and `padded_keeps` proves that
  padding keeps what a function returns. It then compares the padded code with the new index by
  index under a dataflow of the slots whose words may differ and facts
  `dst = base + (idx + add) * scale` of each run, so a dropped instruction's slot agrees again
  when a fact of the new run gives it the word the old run computes.
- `Strength.check_sound` proves that whatever the checker accepts returns what the function
  returns. The pass runs in `Backend.passes` when `RegConv.indexed` is false, which covers AArch64
  and RISC-V, since on x86-64 `fuseIndexPass` uses indexed loads and stores instead.
- Measured on RISC-V with `set_option mp.optReport true`: each reduced address costs one or two
  Lin instructions once before its loop and saves one or two on every iteration. `Basic`'s
  `checksum` goes from 49 to 50 Lin instructions, `countAbove` 41 to 42, `CodecB`'s `codecInit` 54
  to 55, `sumBack` 58 to 60, `SumAdler`'s `adlerUpdate` 63 to 64 and `SumFnv`'s `fnvUpdate` 40 to
  41, while `Lz4Decode`'s `takeToken`, `takeLitLength` and `takeOffsetLow` stay unchanged because
  their loops step a cursor rather than an index; the checker refuses none.
- Elaboration cost: `Pad.lean` takes 1.9 s, `StrengthCheck.lean` 1.0 s, `StrengthSound.lean` 3.6 s
  and `Strength.lean` 1.0 s, or 7.5 s together. `scripts/bench.sh` times x86-64, where the pass does
  not run.
- Reducing a derived `u := i * k` that is not an address is not enabled; the checker already allows
  it as a fact without a base.

## Loop-invariant code motion

- `Backend.Licm.licmCode` in `Backend/Pipeline/Licm.lean` hoists pure instructions `mov`, `bin`
  and `frameAddr` out of loops into the preheader before the loop header label. It runs in
  `Backend.passes` after dead-store elimination and before indexed addressing, so an invariant
  address leaves its loop once while a loop-variant index stays in place for fusion.
- `Licm.findLoops` pairs each label with the latest jump targeting it and processes intervals from
  shortest to longest so an instruction hoisted from an inner loop can hoist again from an enclosing
  loop. A fixpoint planner proposes a boolean mask per loop, and `LicmCheck.checkStep` in
  `Backend/Pipeline/LicmCheck.lean` validates each step and falls back to the unchanged code on
  refusal.
- `checkStep` requires a valid liveness table checked by `checkLiveValid`, disjoint loop labels,
  no jump from outside the loop into the loop, no `call` inside the loop and a kept instruction at
  the loop's end. Every hoisted destination must be dead at the loop header and written nowhere else
  in the loop, and every hoisted operand must be invariant in the loop or defined earlier in the
  hoisted prefix.
- Loops with a `call` stay untouched because `Lin.step` allows calls to clobber unmentioned slots,
  and slots live at the header stay inside to preserve zero-iteration runs.
- `LicmSound.checkStep_keeps` and `LicmSound.checkStep_ranked` in `Backend/Pipeline/LicmSound.lean`
  prove that every accepted hoist preserves function returns, `Lin.Ranked`, code length and nonzero
  ticks. Together the three modules add 2,115 source lines under `Backend` in `scripts/loc.sh` and
  elaborate in 3.91 s, 18.77 s and 1.01 s.
- Measured on x86-64 on 2026-12-16 before and after the pass with `scripts/bench.sh`, ChaCha20's
  double round stays at 407 instructions against 305 from `gcc -O1` and the microbenchmarks stay
  within run noise, with `kindOf` hoisting its array `frameAddr` at 4.05 times `gcc -O1` against
  4.26 before. `mp emit` on `Wg`, `Field25519`, `Blake2s`, `Deflate` and `Lz4` measures 1.91 s,
  1.79 s, 1.73 s, 1.79 s and 1.65 s against 1.85 s, 1.73 s, 1.66 s, 1.64 s and 1.66 s before.

## Loop unrolling

- Constant-bound loop unrolling runs over Lin, in `Backend/Pipeline/UnrollCore.lean`,
  `Backend/Pipeline/UnrollStep.lean` and `Backend/Pipeline/Unroll.lean`. Running on Lin lets the
  first `ConstFold` expose computed loop bounds before unrolling and lets a second `ConstFold`,
  `CopyProp`, `DeadStore` and `fuseIndex` fold counter expressions and drop dead moves per
  iteration. All five targets benefit from one implementation while `Compile/` and `Link/` proofs
  stay untouched (`Link/*` equates `parts.rewritten` directly with `Inline.module`, and
  `Flat.Stmt.loop` has de Bruijn depths without explicit constant bounds).
- `unrollCode` matches lowered `for` and `wordLoop` patterns (`mov bound hi`, `mov counter lo`,
  `lHead`, `ult` guard, body, `counter += 1`, `jmp lHead`, `lExit`) after `Branch`, skips loops
  whose body contains `.call` instructions or inner backward jumps, duplicates the body for each
  iteration `k` from `0` to `hi - lo - 1` with `.mov counter (lo + k)` and freshly renamed internal
  labels, and enforces explicit caps (`maxTripCount = 16`, `maxBodyInstrs = 64`,
  `maxLoopExpanded = 640`, `maxTotalGrowth = 1024`).
- `Unroll.pass` is validated rather than directly proved: `checkUnroll` checks isolation, label
  freshness and iteration shape, and `Unroll.checkUnroll_sound` proves by a whole-loop simulation
  `Rel` that accepted code satisfies `Opt.Keeps` and preserves exact charged `tick` cost.
  `Opt.Pass` carries `keepsTicks : Bool := true` and `maxGrowth : Option Nat := none`, so unrolling
  sets `keepsTicks := false` to permit duplicating or dropping syntactic `tick` instructions and
  enforces `maxGrowth := some 1024` in `Pass.result`.
- Modules stay concise and fast to elaborate: `UnrollCore.lean` (438 lines, 4.89 s),
  `UnrollStep.lean` (708 lines, 1.94 s) and `Unroll.lean` (632 lines, 1.73 s).
- Measured on x86-64 with `scripts/bench.sh`: `kindOf` drops from 11.52 ns to 5.77 ns (ratio 4.34
  to 2.13), `capped` from 13.86 ns to 7.64 ns (ratio 2.23 to 1.22) and `checksum` from 341.09 ns to
  302.25 ns (ratio 4.25 to 3.55); `isqrt` runs 225.04 ns against 209.44 ns, `countAbove` 163.56 ns
  against 163.96 ns, `crc32` 207.34 us against 200.55 us, `fnvUpdate` 96.86 us against 97.62 us
  and `doubleRound` 49.59 ns against 49.15 ns.
- Measured by `objdump -d` on x86-64: ChaCha20 `doubleRoundStep` stays at 407 instructions (against
  305 from `gcc -O1`, having no loop), `Basic.checksum` unrolls from 58 instructions to 400,
  `CtA.addWords` from 30 to 190, `Aead.keyWords` from 46 to 229, `Aead.nonceWords` from 46 to 89,
  `CtA.chachaBlock` from 52 to 153 and `CtA.doubleRounds` from 145 to 182 (expanding fixed array
  copies and initializations while leaving the `.call`-bearing outer `doubleRoundStep` loop
  rolled). `mp emit` on the larger examples takes 1.50 s to 1.76 s (against 1.55 s to 1.67 s
  before). Library size from `scripts/loc.sh` increases from 84,504 to 86,092 lines (`Backend`
  10,031 to 11,619; tests 9,427 to 9,519).
>>>>>>> worktree-agent-unroll
