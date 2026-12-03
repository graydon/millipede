# The correctness theorem and what it trusts

Millipede's compiler is proved correct by a theorem about the bytes it writes. This document
states the theorem, explains each of its clauses, and says what the proof assumes. Some parts
of the argument are trusted rather than proved, chiefly the models of the machines and of Linux.
The document lists them and names the test that backs each one.

## The statement

The statement is a Lean proposition about a compiler and a target. It is defined in
Millipede/Top/Statement.lean as follows:

```lean
def CompileSound.Statement (compile : Program → Target → Except String ByteArray)
    (t : Target) : Prop :=
  ∀ (p : Program) (b : ByteArray), compile p t = .ok b → p.Safe →
    ∃ s₀, t.fmt.load b.data.toList = some s₀ ∧
      ∀ oracle : Oracle,
        let m := Machine.run t s₀ oracle
        m.NeverStuck ∧
        TraceEq m.trace (p.events oracle) ∧
        m.StackWithin (p.stackOwn t.frameModel) ∧
        m.StepsWithin (p.events oracle) (fun k => p.stepCost k oracle t.costModel)
```

Three theorems prove it for Millipede's compiler `compile`, with no hypotheses:
`Millipede.compile_sound` at `x64Linux`, `Millipede.compile_sound_arm64` at `arm64Linux` and
`Millipede.compile_sound_rv64` at `rv64Linux`. `Millipede.compileWith_sound` and
`Millipede.compileWith_sound_rv64` prove the statement on the Linux targets for every setting of
the compiler's options, so they also cover code compiled with the optimisation passes or register
allocation turned off. For arm64 macOS, `Millipede.compile_sound_macos` proves it for the default options. For x64
Windows the statement is false, because every failed call returns `2^64 - 1`, and
`Millipede.compile_sound_windows` proves it for the default options and the oracles of
`Oracle.WinResults`, whose result words are below `2^63` or equal to `2^64 - 1`.

## Programs, oracles and traces

A Millipede program is a reactor. It has one persistent value, the root, and two parts: `init`,
which runs once and builds the root, and `step`, which then runs forever and updates the root
each time. One run of `init` or of `step` is a reactor step, and the reactor steps are numbered
from 0, which is `init`. A program stops only when it calls `exit`.

A program affects the world only through extern calls, which are the system calls
`read`, `write` and `exit`. An event is the record of one extern call: its name, its word
arguments, the bytes of the buffers it reads, its result word and the bytes it writes. The trace
of a run is the list of its events in order.

An oracle is a function that answers every extern call, given the events that came before it.
It stands for everything outside the program, such as the operating system and the input. The
statement holds for every oracle, so it covers every answer the environment can give. The oracle
can be read as an adversary that chooses each input byte and each result knowing the events so
far, and the theorem holds whatever it chooses. `p.events oracle k` is the trace of program `p` under the oracle `oracle` after reactor step
`k`.

## Reading the statement

The statement has two premises. The first, `compile p t = .ok b`, says that the compiler
accepted the program `p` for target `t` and produced the bytes `b`. The compiler refuses some
programs with an error message, and nothing is claimed about a refused program. The second,
`p.Safe`, says that every obligation of the program holds on every run under every oracle. An
obligation is a side condition of a partial operation, such as an array index being in range,
and a program's obligations are proved when the program is defined.

The first conclusion is that the bytes load. The target's loader model `t.fmt.load` reads the
ELF file `b` and produces a machine state `s₀`, which is the state of the process just before its
first instruction runs.

The remaining conclusions are about `Machine.run t s₀ oracle`, the run of the target's machine model
from `s₀` with the system calls answered by `oracle`. Each step of the run executes one instruction.
After the program calls `exit`, the machine stays in its final state, so every run is infinite
unless it gets stuck. The run has four properties, which hold for every oracle:

- `m.NeverStuck` says that the machine never gets stuck. It never faults, never meets an
  instruction it cannot decode, and never makes a system call that the model does not support.
- `TraceEq m.trace (p.events oracle)` says that the machine makes the same extern calls as the
  source program, in the same order and with the same data. Both traces grow as their runs
  proceed and may be infinite, so `TraceEq` compares them as limits: every prefix of one is a
  prefix of the other.
- `m.StackWithin (p.stackOwn t.frameModel)` says that the stack pointer never goes more than
  `p.stackOwn t.frameModel` bytes below its initial value. The bound is a number computed from the
  program, and `t.frameModel` is the target's frame model, which gives the bytes of stack that one call
  occupies. The bound also counts every activation's data block, which holds its values in memory,
  and `main`'s block holds the root.
- `m.StepsWithin …` bounds the work of each reactor step. `p.stepCost k oracle t.costModel` is a
  number computed from the source of reactor step `k`, using the target's cost model `t.costModel`,
  which gives the instructions each source construct may take. The machine's work is the
  instructions it executes plus the kernel's declared cost `t.costModel.sys` of each system call it makes,
  a trusted bound that is a function of the call's event. The clause says that the
  machine run can be cut at a sequence of times, one at the end of each reactor step, so that
  at each cut the machine's trace equals the source trace after that reactor step, and the
  work between two cuts is within the bound for that step plus the kernel's declared cost of the
  events added between them. The compiler
  therefore cannot move an event into another reactor step, and it can move work only within
  the bounds. The bound is a worst case, between 3 and 45 times the instructions that the
  registered programs run.

The source trace `p.events oracle` comes from the same meaning of the program that its function
contracts describe. A property of the source trace that is proved for every oracle therefore
also holds of the trace of the compiled code. The properties of source traces proved are
`p.noCalls`, which `mp program` proves for the capability classes a program does not hold, and
the trace specifications of `hello` and `revchunks`, which `hello_behaviour` and
`revProg_behaviour` (Millipede/Top/Behaviour.lean) state for every oracle and carry to the
bytes, and that of the key-value server `kvsrv`, which `kvsrv_answers` (Tests/KVRefine.lean)
states against an abstract key-value store. [limits.md](limits.md) lists them. These theorems hold for any bytes `b` with
`compile p t = .ok b`. That `compile` accepts a program is shown by running it as compiled code.
Lean's kernel checks it only for `exit42` and `hello` (Millipede/Top/Accept.lean), because for
larger programs the instruction-budget check does not evaluate in the kernel in reasonable time.

## What the proof assumes

`compile_sound` depends on Lean's three standard axioms, propext, Classical.choice and
Quot.sound, and on nothing else. `compile_sound_arm64` depends on them and on the axioms that the
tactic `bv_decide` adds for the lemmas it proves. `bv_decide` is used only for lemmas about
encoding and decoding arm64 instructions, in two modules. No other axiom is used, and no proof in the library is left
unfinished with `sorry`. The command `#audit` checks this over the whole library, and
scripts/check/audit.sh prints the axioms each headline theorem depends on and fails if any other
appears.

The compiler checks some properties of a program before it compiles it, and refuses the
program when one fails. It runs the borrow checker, and it checks that every field accessor,
constructor and variant test of a structure or enum carries a proof that it agrees with the
data layout. After instruction selection it checks that the selected code fits the instruction
budget of each reactor step. These checks run inside
`compile`, so a program that fails one is refused and the theorem needs no hypothesis about it.

## What is trusted

The theorem is about models. It says what the machine model does with the bytes, starting from
the state the loader model gives, with system calls handled by the system-call model. Each model
is a Lean definition written to match the real thing, and the match is not proved. The
following parts of the argument are trusted:

- the statement itself, which a reader must check says what they want;
- Lean's kernel, which checks every proof;
- for arm64, the lemmas proved by `bv_decide`, whose proofs are checked by code that Lean compiles rather
  than by the kernel alone;
- Lean's compiler and runtime, because the bytes come from running `compile` as compiled code,
  while the theorem is about `compile` as a Lean function. The compiled code runs array and
  hash-map versions of `hoist`, of the backend's lookups of functions by index, of the allocation
  checker, of the budget check and of the linker's symbol resolution, and it selects instructions
  once for the selection, the budget check and the linker settings, all of which `@[csimp]`
  lemmas prove equal to the list definitions;
- the models of the instruction sets x64, arm64 and RV64, each restricted to the instructions
  Millipede emits;
- the loader models, which say what state a Linux process starts in when it is given an ELF
  file. The model puts the stack at a fixed address, while Linux chooses a random one. Compiled
  code never observes an address, so the difference cannot be seen. The model also gives the
  process the stack the image requests, at most 4 MiB, which Linux grows on demand up to
  `RLIMIT_STACK`, so the theorem assumes a limit of at least 4 MiB and the space of the
  arguments and environment;
- the system-call models, which say where the number and the arguments of a Linux system call
  are found, where the kernel writes the bytes it returns, and which registers it changes;
- the kernel's declared cost of each extern call, `SysCost.std` in Millipede/Extern/SysCost.lean,
  which the work in `StepsWithin` and `Program.Amplification` counts because the machine model
  does not run the kernel. `read` and `write` cost 4,000 instructions plus 1 per byte moved and
  `exit` costs 4,000, and the ledger lists the cost of each extern a program calls.

A system linker that links Millipede's relocatable objects is trusted. For the x64 object of a
program with C calls, the theorem states this trust as an assumption: the system linker and the
loader put the object's code and data at the addresses of their symbols, with no page both
writable and executable, and start the program at its entry with the object's stack, and then the
program runs as its source. For other objects only tests check that the programs a system linker
makes behave like those of Millipede's own linker.

A program with C calls assumes that each C function conforms to the x64 C ABI, and this
assumption is trusted. The linker places each C function outside the program's code, and the
function returns with the stack pointer and the callee-saved registers as they were, or halts when
it does not return. It writes no byte of Millipede's memory but its output buffer and its own
stack, stays within its declared cost and stack, and runs none of the program's code, so it never
calls back into the program.

The link of modules compiled one at a time assumes what a C caller does at an export's entry: the
program is loaded with no page both writable and executable, the instruction pointer is at the
export's symbol, the stack pointer is at the return address, and the stack below it is readable
and writable and lies below 2^47. An export takes and returns words only, and its result type
must have no padding, which the split refuses but no theorem derives. The proof of each module's
contract asks only that the link place the module, with its own functions at distinct addresses
and each defined import running outside its code, which Millipede's linker is proved to do.
The link theorem takes each import to be an export compiled from the Core function that the
importer was compiled against. An export that the Core passes optimised refines that function
when the source program calls each function it reaches with that function's body, which is
proved but which the link theorem does not yet use.
The theorem bounds each reactor step's instructions from above.

What the kernel returns from a system call is not trusted, because the oracle may answer any
call with any result and any bytes, and the theorem holds for every oracle.

Everything else is proved. The elaborator that turns `mp def` into a Core term is not trusted,
because every theorem about the program is about the term it produces and is checked by the
kernel. The optimisation passes, the lowering, the register allocation check, instruction
selection, the assembler, the linker and the ELF writer are all covered by the proof. The register allocator itself is not trusted
either, because its proposal is checked and is not used when the check fails.

## Evidence beyond proofs

Each trusted model is backed by tests that compare it with the real thing. Each of the scripts
below except scripts/targets/x64-encode-check.sh is shown to catch seeded bugs, either with a
`--selftest` option or with corrupted inputs. The table names the tests for each trusted part.

| trusted part | x64 | arm64 |
|---|---|---|
| instruction-set model | scripts/targets/cosim.sh runs random instruction sequences, with every addressing form the selector emits, on the host's x64 processor and compares the registers, flags and memory with the model | scripts/targets/a64-cosim.sh runs random instruction sequences under `qemu-aarch64`, some with system calls, and compares the registers, flags, memory, faults, output and exit code with the model |
| instruction encodings | scripts/targets/x64-encode-check.sh checks that GNU objdump reads the bytes as the model does | scripts/targets/a64-encode-check.sh checks the bytes against `llvm-mc` and objdump |
| loader model | scripts/targets/elf-check.sh checks files with `readelf`, runs them natively and under `qemu-x86_64`, and checks that corrupted files are refused | scripts/targets/a64-elf-check.sh checks files with `readelf`, `eu-elflint`, ld.lld and GNU ld; scripts/targets/loader-a64.sh compares the model's initial state with that of `qemu-aarch64` under gdb |
| PE32+ loader model and the model of kernel32.dll | scripts/targets/pe-check.sh compares files with `llvm-readobj` and with files made by `lld-link`, runs them under wine, and checks that corrupted files are refused; no file has run on Windows, and wine accepts files that Windows refuses | none |
| Mach-O loader model and the macOS system-call model | none | scripts/targets/macho-check.sh checks files with `llvm-readobj`, `llvm-otool`, `llvm-objdump`, an independent Python checker that recomputes the signature, and ld64.lld, and checks that corrupted files are refused; the three good files ran as expected on an arm64 Mac once, by hand |
| system linker on Millipede's relocatable objects, not modelled | scripts/targets/elfrel-check.sh links three programs with GNU ld and ld.lld, runs them natively and compares them with Millipede's own executables; the files are checked with `readelf`, `llvm-readobj`, an independent Python reader and the section flags GNU as gives | the same with GNU ld and ld.lld, run under `qemu-aarch64`; a C object calls into Millipede code and a hand-made object calls a C function on both machines |
| system-call model | scripts/check/mpc-check.sh and scripts/check/differential.sh run compiled programs natively | `MP_TARGET=arm64-linux scripts/check/mpc-check.sh` and scripts/check/differential-a64.sh run compiled programs under `qemu-aarch64` |
| Lean's compiler | the differential suites compare compiled functions with independent reference implementations | the same suites, compiled for arm64 |

The host is an x86_64 Linux machine, so arm64 code runs under the emulator `qemu-aarch64` rather
than on arm64 hardware. The arm64 models are therefore compared with qemu, which is itself a model
of the processor and of Linux and does not check the alignment of `sp`. The x64 models are
compared with real hardware and a real kernel.

One further test runs the whole pipeline. Tests/Top.lean compiles a set of example programs for
both targets, loads the bytes with the loader model, runs the machine model, and checks the
trace, the instruction count and the stack depth against the source. The checkers that refuse
programs have negative tests under `#guard_msgs`, which show each refusal and its message.
scripts/check/bound-check.sh compares the instruction and stack bounds of two registered programs with
their runs under `qemu-x86_64` and `qemu-aarch64`, which execute the bytes independently of the
models.

Every compiled image comes with an assumption ledger, a text file that `mpc` and `#mp_compile` write next
to the image as `<file>.ledger.txt`. `mpc` cannot check a proof, so it trusts that a unit file was
written by `#mp_emit`, which requires the program's safety proof. It names the program and its extern calls, the target and its
models, the theorem that covers the bytes, the stack and instruction bounds as numbers, and the
trusted parts with the evidence for each. Tests/Ledger.lean checks that every script and test
file the ledger names exists, and that the ledger of each target names that target's
co-simulation, encoder check and model run.

## Limits

[limits.md](limits.md) states in one place what the theorem does not say, including the class of
programs it covers, how far the bounds are from measured runs, what the tests of the models reach
and what capability tokens add.

## Planned

The design calls for extern bindings, which let a program call C functions whose behaviour is
described by a model, and for tests that run random call sequences against the real functions.
It also calls for a red-team exercise, in which agents given the ledger, the models and the
binaries try to produce behaviour that the theorem forbids. Neither exists yet.
See [../open-claims.md](../open-claims.md) and [deviations.md](deviations.md).

## Where this lives

| item | location |
|---|---|
| `CompileSound.Statement` | Millipede/Top/Statement.lean |
| `compile_sound`, `compile_sound_of_backend` | Millipede/Top/Sound.lean |
| `compile_sound_arm64`, `compileWith_sound` | Millipede/Top/SoundA64.lean |
| `Machine.run`, `NeverStuck`, `StackWithin`, `StepsWithin` | Millipede/Target/Target.lean |
| `TraceEq` | Millipede/Compile/Sem.lean |
| `Oracle`, `Event` | Millipede/Extern/Oracle.lean |
| `Program`, `Program.Safe`, `Program.stackOwn` | Millipede/Core/Program.lean |
| `#audit` | Millipede/Meta/Audit.lean |
| the ledger | Millipede/Top/Ledger.lean |
