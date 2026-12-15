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
  the three equal to Lin's operations. Only the right operand is looked at, so `4 * j` is still an
  `imul`. On the AEAD this alone took 9.0 MB/s to 13 MB/s; AArch64 and RISC-V are unchanged.

### Proposed: what the AEAD still pays the backend

The AEAD's source is now word-wise (`examples.md`), and what remains is the backend's. The
quarter rounds of `Ct.doubleRoundStep` take 705 instructions for eight quarter rounds, which need
about 250 at 64 bits and about 100 with 32-bit rotates; 417 of the 705 are `mov`. In order of gain
per line of proof:

1. Two-address selection. A binary operation computes in `r11` and moves the result to its
   destination, so a rotate written as two shifts and an or is eleven instructions where five do.
   Computing in place when the destination is a register and not the right operand removes about
   six instructions per rotate, about 190 of the 705. The change is local to `selectAlu` and
   `selectShift` and their lemmas in `SelOk`.
2. A mask of `0xffffffff` is `mov $0xffffffff, %r10d` and an `and`, because the immediate does
   not fit sign-extended in 32 bits; `mov %e, %e` zero-extends in one instruction, which saves
   64 of the 705. Local to `selectAlu`. With `UInt32`, which INT is adding, the mask disappears from ChaCha20's source.
3. An immediate on the left of `*`: commuting it lets `powerOfTwo` apply to `4 * j`, which costs
   an `imul` per word in `cipherBlock`. Local to `selectBin`.
4. Addressing modes. A slice access computes `base + index` into a register before the load or
   the store, and an index used by both, `i + 1` in `cipherBlock`, is computed twice. Selecting
   `(base, index)` operands for loads and stores is local to selection; reusing the index needs a
   value numbering in Lin, with a simulation proof of its own.
5. An inline callee that returns a structure, such as `quarterRound`, zero-initialises a frame slot
   and then stores every field, four dead stores per quarter round, and its caller loads the fields
   back. A pass that drops a store overwritten before any read, in Lin, would be a small
   simulation proof; scalar replacement of such a local, so its fields live in registers, is the
   start of register allocation.
6. Register allocation. The 16 fields of `State` live in memory, and each quarter round loads and
   stores four of them. Keeping a structure's fields in registers across a loop body needs liveness
   and an allocator with spills, and a proof that the allocation preserves Lin's meaning, the
   largest of these and the one that would bring the block function near a C compiler's. It is not
   started.

Items 1 to 3 are each tens of lines in `Kit.lean` and `SelOk.lean`, on files that INT is changing,
so they wait for INT to land.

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
  `Lower.Statement` was false without the last two.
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
- Three forms of the C statement were false and are fixed in it: it takes the build's table of C
  addresses, `Build.cAddress`, since one byte off gives a different trace; the stack region must
  hold `Build.codeStack`, the reactor's frame and the larger of `init`'s and `step`'s stack, with a
  C function charged its return address, `Driver.cStack`; and `cEntries` refuses two entries at one
  address.
- `CAssumptions` asks that the C units declare no Millipede function. C functions may come as
  objects linked as units, `mp build … c [objects]`, or at addresses, `LinkOptions.cSymbols`, which
  resolve as exports. `linkUnits` refuses a Millipede symbol at a C function's address, and
  `Build.cAddress_apart` proves the separation from that check. `mp build` has no syntax for C at
  absolute addresses, since nothing places C code at a fixed address of an executable Millipede
  writes; `Tests/CLink.lean` runs such programs on the machine models.
