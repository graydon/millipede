# The compiler, the link and the headline

These notes cover the checks of the compile, the inliner, the scalar operations, `lower` and its
memory model, the link, and the premises of the headline theorems. `doc/PROOFS.md` describes the proofs themselves.

## Checks of the compile and the link

- `linkUnits` refuses a symbol that two units declare, as `ld` refuses a duplicate definition,
  because the linker resolves a symbol to its first definition while the source meanings take the
  last.
- A unit lists the C functions its module calls. `linkUnits` refuses one that a unit declares and
  one that no object defines or gives an address. The compile refuses an object that defines a
  global symbol its unit does not declare, so the linker tells Millipede's code from C's by the
  declarations alone. The list is kept beside the object, out of the public part of a module, so a
  body edit that adds a call of C rebuilds no importer.
- The compile runs the type checker, the borrow checker and the check of call signatures again after
  the inliner, and checks each body an imported declaration publishes before substituting it,
  because `lower` assumes the checks of what it lowers.
- `Driver.checkCodeCalls` refuses code that calls a function its Core term does not call, other than
  a system's service functions. `Driver.checkPublishedCalls` refuses a published body that calls a
  function no import declares. `Driver.checkDataAlign` refuses a data block whose alignment does not
  divide 16. Each check carries a fact that would otherwise need a proof about every case of
  `lower`, at the cost of one pass over a list.
- `Check.typeOf` refuses an array length or an enum tag that does not fit a word, since such a value
  does not encode, and `lower` refuses an enum constructor whose tag does not fit a word.
- Each toolchain says by `Toolchain.syscallAgrees` whether its model of a system call agrees with
  Core's view of it at a signature, and the compile refuses a system call that fails. For Linux,
  `Driver.linuxAgrees_sound` proves that the check implies `Lower.SyscallAgrees`.
  `Lower.SyscallAgrees` says the model gives no buffer in `SyscallBuffers.outputs`, which only a C
  call uses, because such a buffer's address would be dropped from the event and the simulation of
  the call would fail.
- `linkUnits` refuses `init` and `step` without bounded stacks when no unit calls C and the system
  takes no service calls, so every program without C has a stack bound and the headline's stack
  property is not vacuous. A program that calls C, and every program on macOS and Windows, links
  without one.

## The inliner

- The substitute copies in and out as a call does: it binds each reference argument and a copy of
  its target, runs the body on parameters that borrow the copies, and writes each exclusive copy
  back in parameter order. So it keeps a call's meaning even when two arguments name one place, and
  its correctness depends only on the callee. A C compiler would pass the pointer through, which
  needs the borrow checker's guarantee about every caller.
- An exclusive slice is passed through rather than copied, as a C compiler passes it, only when it
  comes before every reference parameter, so a callee has at most one. The call writes the slice
  back before any reference, and the substitute writes it in place during the body, so the order
  agrees. A slice after a reference, or a second slice, would end differently when parameters
  overlap. A shared slice is refused, because the call copies it and the substitute would see a
  write through another parameter, and `Inline.Statement` does not assume the checks that refuse
  that alias. A reference to a linear value is not inlined, because Core cannot copy its target.
- `eval_embed` of `Compile/InlineFrame.lean` places the callee's frame on the caller's cells, and
  maps the slice's window onto the run of the caller's array it names. `Embed.Fine` asks that no
  value name the window's cell whole.
- `Inline.Call.Statement` asks of the inlined function, as of its callees, that it give back no
  reference when passed none, because the substitute runs the body higher in the store and such a
  reference would come back moved. Callees give this by their declarations. The statement also
  assumes that a function's arguments hold no reference, because Core's evaluator follows a slice
  held in a variable of an array type, so the substitute would read another cell than the call. The
  link derives that from the arguments' encodings, as a C compiler relies on the types it is passed.
- `Inline.Premises` asks each `inline` callee to pass the checks with the signatures of its own
  module, since that is what its published body was checked against.
- The inliner substitutes once. Substituting to a fixpoint would make `Decl.inlineBody` differ from
  the function whose meaning the link gives its symbol, or make the premises cover callees of
  callees, either of which costs several hundred lines of proof.

## Scalar operations

- The wide product is one binary operation, `mulHi`, the high word of the unsigned product of two
  words, beside `*%`, which gives the low word. A result of two words would need a new kind of Core
  term and a pair through every pass, while a second operation on the same operands costs one
  instruction on AArch64 and RISC-V and one `mul` on x86-64. `mulHi` is total, so it carries no
  obligation, and `lower` gives it Flat's `mulhu`.
- `mulHi` applies to `UInt64` only. A byte's product would need its own pattern for a high byte,
  and a size's high word would depend on the width of a word.

- Flat has the signed operations `sdiv`, `srem`, `sar`, `slt` and `sle`, and `lower` picks them
  for an `Int64`, so signedness goes no further than the choice of operation. Like the unsigned
  division, `sdiv` and `srem` give 0 for a zero divisor, and they wrap where the quotient overflows,
  as `BitVec.sdiv` does; Core's obligation rules both out, and each backend only has to not fault.
- The branch pass does not fuse a signed comparison into a branch, since Lin's comparisons are
  unsigned; the comparison is materialised and the branch tests the result.
- The soundness of the translation for `Int64` is `binK_some_i64` in
  `Millipede/Translate/SoundScalar.lean`, and for the conversions `unK_conv` and `unK_convW`; the
  generic case analysis of `binK_some` over an `Int64` ran for minutes, so it has its own lemma.

## Selection on x86-64

- A multiplication, a division or a remainder by an immediate power of two `2^k` is selected as a
  shift left, a shift right or a mask of `k` bits, as a C compiler selects it, because `div` takes
  tens of cycles and the pattern of a division saves and restores `rax` and `rdx`. `powerOfTwo`
  in `Target/X64/Kit.lean` recognises the immediate, and `eval_powerOfTwo` in `SelOk.lean` proves
  the three equal to Lin's operations.
- A pattern computes in the destination's register when it can, `inPlace`, rather than in `r11`
  followed by a move. An ALU operation, a multiplication, a shift by an immediate, a comparison's
  `setcc` and a mask all do. `selectQuick` swaps the operands of a commutative operation whose right
  operand is the destination's register, so that a rotate written as two shifts and an or is five
  instructions.
- A mask of `0xffffffff` is the 32-bit move `movRR32`, which zero-extends, because the immediate
  does not fit an ALU instruction's sign-extended 32 bits. A multiplication by `2^k` on the left is
  a shift of the right operand. `quick_runs` proves each of `selectQuick`'s patterns.
- An inline callee that returns a structure zeroes the structure's slot and then stores every
  field. `Backend.dropDeadStores` drops the zeroing stores before register allocation, as
  `doc/PROOFS.md` describes.
- A literal index into an array in memory is an offset past the array's address, as a field is,
  in `Compile/Lower.lean`'s `resolvePlace`, and `found_index` in `LowerSimPlace.lean` proves the
  case as `found_field` proves a field's. ChaCha20's double round over an `Arr UInt64 16` state
  took 497 instructions, because each `s[k]` computed `k * 8` and an addition into a register of
  its own, and now takes 401, where the flat structure of `Ct.State` takes 407: a state indexed by
  constants no longer needs to be a structure.

With these, `Ct.doubleRoundStep` is 407 instructions, of which 193 are `mov`, and the same C
compiled by `gcc -O1`, 64-bit words masked as the source masks them, is 305; `scripts/bench.sh`
prints both counts.

### Open costs of the backend

Of the 401 instructions of the double round over an array, 40 are `lea` and 96 load or store. The
16 loads and 16 stores of the state are the caller's memory, which C also reads and writes once
each. The other 64 move the eight quarter rounds' structures through the frame: each is stored
field by field and read back field by field, through an address that a `lea` computed for that
one use, while a C compiler keeps them in registers. The following changes reduce those costs, in
order of gain per line of proof:

1. Frame-relative operands. A use of a variable that lives in the frame puts its address into a
   fresh slot with `frameAddr` and then loads or stores through the slot, so each of the 40 `lea`
   serves one access, where `[rsp + off]` does it in the access. This is not local to lowering
   and selection. Flat's `Loc.mem` and Lin's `load` and `store` name the address by a slot, so
   selection sees the `frameAddr` and the access as two instructions that allocation may have put
   in different registers, and `target.Patterns` states one instruction at a time. It needs a
   frame-relative load and store in Flat and Lin, which `resolvePlace` emits for a variable in the
   frame, carried through `Linearize`, the branch pass, `dropDeadStores` and `checkAlloc`, and
   selected on all three targets with their lemmas: about 300 lines, most of them in the targets'
   selection proofs. The same forms with an index, `[base + index * scale]`, would save three
   instructions per byte of a CRC loop.
2. Scalar replacement of aggregates. A local structure or a small array whose every use is a field
   or a literal index, and whose address is never taken, needs no frame bytes: each field can be
   a slot of its own, which the allocator then places. For the double round this removes the 64
   loads and stores of the quarter rounds and the 40 `lea` with them, to about 300 instructions,
   `gcc -O1`'s count. The pass belongs in lowering, where the type says where each field is: a
   variable's home becomes a run of slots, and the lowering simulation's cells, which now hold a
   variable in one slot, in a pair or in memory, gain a structure held in slots, which
   `found_field` and `found_index` resolve into, and which a copy, a borrow or a call refuses or
   spills to memory first. This touches `LowerSimPlace`, `LowerSimCopy` and `LowerSimInv`, which
   hold about 12,800 lines together, and needs a run of the swept modules' stored statements. Doing
   it in Lin instead would need a proof that no other address reaches the bytes, which lowering has
   from the borrow checker for free. More values in slots raise the allocator's pressure: after the
   four column rounds all sixteen of their words are live, against 12 allocatable registers, so
   about four spill, far fewer accesses than 64.
3. Register allocation of the state. The allocator, `Backend/RegAlloc.lean` checked
   by `checkAlloc`, colours slots and spills, and the double round spills nothing because its
   frame holds the eight quarter rounds' structures. The state stays in memory because
   `doubleRounds` holds it in a local `State` and passes it by reference to `doubleRoundStep`,
   ten calls that each load and store all sixteen words. Keeping it in registers across the loop
   needs the call inlined and then scalar replacement applied to the local, and sixteen live words
   exceed x86-64's 12 allocatable registers, so some spill. The gain is at most the 32 loads and
   stores of each double round, and no new allocator is needed.
4. Loops. A loop's test is a compare and a conditional jump over an unconditional jump, and a
   test whose result the branch pass cannot fuse is a `setcc` and a `test`.

AArch64 and RISC-V compute in the destination's register; a mask of the low half and a
shift by an immediate there need new instructions in each model and encoder.

## `lower` and the memory model

- An extern call's event holds word arguments and slice lengths, never addresses. Buffers travel as
  the bytes read and written, because addresses depend on where the stack sits and traces must not.
- A function's data block exists from entry to return, as in CompCert. Its starting bytes are what
  the stack held, and selection's statement chooses Lin's bytes there to equal the machine's rather
  than zeroing the block. After a call, caller-saved locations hold `junk` indexed by a call
  counter.
- No byte of the machine is undefined in a compiled program, because selected code pushes only
  defined registers; selection's invariant states this globally.
- A narrow argument is masked at the callee's entry and a narrow C result after the call, as gcc
  does. A lowered function returns a narrow result zero-extended, a convention of Millipede's own,
  and a C result word is compared on its value bytes only.
- A loop counter, a parameter and a `match` payload are not writable, so the simulation keeps their
  slots, which is how a counter survives its body.
- `Lower.Realises` speaks only of argument words below `2 ^ bits`, because two calls whose words
  differ by `2 ^ bits` reach a Flat callee as one call.
- A hidden result pointer points at a fresh buffer copied into the destination after the call.
- The borrow checker refuses assigning a reference, a reference that outlives its variable, an
  assignment nested in a value, and reading a reference twice out of a pair; each closed a hole in
  the inliner's or lowering's statements.
- A destination that stands for a place has a type that holds no reference, and when it is nowhere
  it is a whole variable of `Unit`. The lowering proof finds a path's home only when each index is
  below its array's length.
- A fresh destination's bytes must lie in the data block only when there are some, because a value
  of no bytes may sit just past a block that ends at the top of memory. A function's entry is stuck
  only when a caller's region shares an address with its data block, `enterFrame`, and an empty
  block or region shares none. Every address a call passes ends below `2 ^ bits`, `Lower.callView`
  and `Lower.Premises`, because lowered address arithmetic wraps there and Core's does not.
- `Lower.Premises` assumes the functions a body calls give back no reference when passed none, which
  the borrow checker rests on and which a callee's realisation alone does not give.
- `lower` runs an assignment's right side into a temporary, then resolves the place and copies, as a
  C compiler evaluates `a[i] = f()`. Core resolves the place after the right side, so the proof
  needs no fact that the right side leaves the place's indices alone. The cost is one copy.
- `Lower.Sim.Callees` includes that Flat's oracle is Core's, `Lower.Premises.sameOracle`, without
  which a system call's events would differ.

## The premises of the headline

- `doc/decisions.md`, under "Modularity", states what a function's and a module's theorems assume.
- `Link.UnitSetting` assumes the module's functions have distinct names and its unit calls no C, as
  the link gives by `StepsLinked.distinct` and `Steps.noC`. Without the first, `Driver.compiledFn`
  finds the wrong function; without the second, the stack of a C call is left out of a declaration.
- The program's code is every part of each code segment of the image rather than one piece per
  symbol, so `CodeIn` follows from the loader's mappings alone.
- A symbol publishes `TypeSound.MeaningFits`: given values that fit its parameters, it gives back
  values that fit their types. `MeaningFits.representable` turns this into the representable results
  the canonical environment asks. A `borrow2` of places that hold references passes the checks but
  cannot be kept by a `let`, so the typing invariant asks a term's value to be of its type only when
  the type passes `Check.localTyOk`.
- `Headline.CStatement` is proved for every Linux target, through `Compose.link_run` and a per-run
  `HeadlineRun.CLinked`, so a target without a proof of its C calls keeps `Headline.Statement`.
- `Headline.CStatement` takes the build's table of C addresses, `Build.cAddress`, because one byte
  off gives a different trace. It requires the stack region to hold `Build.codeStack`, the reactor's
  frame and the larger of `init`'s and `step`'s stack, with a C function charged its return address
  by `Driver.cStack`, and `cEntries` refuses two entries at one address.
- `CAssumptions` asks that the C units declare no Millipede function. C functions may come as
  objects linked as units, `mp build … c [objects]`, or at addresses, `LinkOptions.cSymbols`, which
  resolve as exports. `linkUnits` refuses a Millipede symbol at a C function's address, and
  `Build.cAddress_apart` proves the separation from that check. `mp build` has no syntax for C at
  absolute addresses, since nothing places C code at a fixed address of an executable Millipede
  writes; `Tests/CLink.lean` runs such programs on the machine models.

## Backend optimiser

- Passes run on `Lin` over frame slots, one function at a time, in `Backend.runFn` between the
  branch pass and register allocation. Inlining runs on `Core`, and base-index-scale addressing
  extends selection operands. Every pass reads only the current function so compilation stays
  module-at-a-time.
- `Backend/Pipeline/` runs constant folding, branch-comparison folding, copy propagation, move
  coalescing, base-index-scale addressing on x86-64 and AArch64, loop strength reduction on
  RISC-V, intra-module inlining of small private functions, loop-invariant code motion,
  constant-bound loop unrolling, `FrameMem`, `Rotate`, and `Peephole`.
- Each pass is either proved directly or validated by a proved checker, so a refused output falls
  back to the unoptimized function and logs the refusal. Every pass preserves `tick` instructions
  and amounts so declared cost bounds and `LinTicks.Ranked` hold, and no pass increases
  instruction length except inlining and unrolling under explicit size limits.
- Optimiser passes stay within about 600 lines each including their checkers and proofs, elaborate
  in under one minute per module, add under 5% clean-build time in `scripts/build-profile.sh`,
  and slow `mp emit` by at most 10% on the largest example, with code-quality gains checked by
  `scripts/bench.sh` and ChaCha20 double-round instruction counts.
