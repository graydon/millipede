# Status

The headline theorem is stated as `Millipede.Link.Headline.Statement`, and for x86-64 Linux
`Millipede.Link.Compose.x64_headline` proves it with no open claim, and
`Millipede.Link.Compose.x64_cheadline` proves its form for programs that call C,
`Millipede.Link.Headline.CStatement`, with none either. `Millipede.Link.Compose.a64_cheadline` and
`Millipede.Link.Compose.rv64_cheadline` prove the form with C for AArch64 and RISC-V 64, resting
also on the axioms `bv_decide` adds. The compiler builds
every stage of DESIGN.md, and the reactor's entry code is `X64.reactorInstrs`, assembled by
Millipede's own assembler.

The compiler works one module at a time. `Millipede.Driver.compileUnit` compiles one module
against the declarations of the functions it imports, `Millipede.Core.Decl`, and gives a
`CompiledUnit`, the module's object and the declarations of its exports.
`Millipede.Link.linkUnits` links units, reading their objects and interfaces only, and takes the
program's stack and step bounds from the declarations of `init` and `step`. The source meaning of
a program is extended one module at a time by `Millipede.Link.moduleEnv`, and
`Millipede.Link.Separate` relates the two. `scripts/test-e2e.sh` compiles four Core programs,
one of them of three modules, to executables, links each with Millipede's linker and with
`gcc -nostdlib`, runs them on the host and compares their exit status and output with the
source's behaviour in `Millipede/Tests/E2EPrograms.lean`. The same file checks that an edit of a
body that keeps the module's declarations leaves an importer's object byte-identical, and that a
call at a signature other than its declaration's is refused.

## Targets

The compiler builds for five targets, x86-64 Linux, AArch64 Linux, RISC-V 64 Linux, arm64 macOS
and x86-64 Windows, from the same Core modules, each module compiled on its own for the target `Millipede.toolchainNamed?`
names. The backend's generic layer in `Millipede/Backend/` holds the toolchain record, register
allocation, the frame layout, the parallel move, the form table of a 32-bit encoding, the Linux
system-call model and the placement of functions in an object, and each target gives its
registers, selector pieces, encoder and models. Selection is proved once for every target,
`Millipede.Backend.select_correct`, from each target's laws and patterns. The headline theorem is
proved for x86-64, AArch64 and RISC-V 64 (`Millipede.Link.Compose.x64_headline`,
`Millipede.Link.Compose.a64_headline` and `Millipede.Link.Compose.rv64_headline`). For AArch64 and RISC-V the encoder is proved inverse to the decoder by
`Millipede.A64.decode_encode` and `Millipede.RV64.decode_encode`, selection by
`Millipede.A64.select_correct` and `Millipede.RV64.select_correct`, and `scripts/test-a64.sh` and
`scripts/test-rv64.sh` run the programs of the end-to-end test under qemu against their x86-64
runs and compare the encoder with an external assembler.

Each target's files come from an object format, `Millipede.ObjectFormat`, whose writers, reader
and loader model are proved to fit together by `ObjectFormat.Verified`: ELF by
`Millipede.ObjectFormat.elf_verified`, Mach-O by `Millipede.ObjectFormat.macho_verified` and
PE/COFF by `Millipede.ObjectFormat.pe_verified`. Each target's system calls come from an
operating system, `Millipede.Os`, which takes them at the trap instruction on Linux and through
libSystem on macOS and kernel32 on Windows. `scripts/test-pe.sh` runs the Windows executables
under wine, and `scripts/test-macho.sh` checks the macOS files with the LLVM tools and `ld64.lld`,
since no macOS machine runs here. The Windows runtime's calls of kernel32 are the open claim
`Millipede.X64.RuntimeCall.Statement` of `doc/claims/object.md`.

## Open assumptions of the headline

`Compose.x64_headline`, `Compose.a64_headline` and `Compose.rv64_headline` prove the headline for
x86-64, AArch64 and RISC-V 64 Linux and rest on no open claim; `doc/claims/link.md` lists what the
headline does not yet cover. The claims of the passes are proved: `Millipede.Inline.Statement`,
that the inliner keeps the meaning of every function, by `Millipede.Inline.statement`, and
`Millipede.Lower.Statement`, that `lower` keeps the meaning of each function it accepts and
charges at most `Millipede.Lower.tickBound` units of cost, by `Millipede.Lower.statement`. That
the code of a function takes at most the instructions its declaration bounds a call by, when its
callees keep theirs, is proved by `Millipede.Link.FnBuild.coreWithin`, and the runs of the machine
model in `Millipede/Tests/E2EPrograms.lean` check the bound on examples. That the link and the
loader place each module's code at its symbols' addresses, give its symbols the signatures, stacks
and costs of their declarations, and place the reactor's code at the entry is proved by
`Millipede.Link.programBuilt`. That a function that passes the checks gives back what fits its
signature, `Millipede.TypeSound.MeaningFits`, and no reference when passed none, when its callees
do, is proved by `Millipede.TypeSound.fn_fits` and `Millipede.TypeSound.fn_refFree`.

The composition from these is proved. `Millipede.Link.UnitBuild.realises` is the theorem of one
module: each of its functions realises its symbol's declaration, as
`Millipede.Link.ProgramCode.Realises` says, when the declarations the module is compiled against
realise theirs. A symbol realises its declaration when its code realises its meaning in the
canonical call environment, `Millipede.Link.canonicalCalls`, within its declared stack and cost,
and its Core meaning gives back what fits its signature and no reference and only appends
events. The step for one function, `Millipede.Link.FnBuild.realises`, assumes this of the symbols
the function calls and nothing else of the program, and joins `Millipede.Inline.statement`,
`Millipede.Link.FnBuild.coreWithin`, which rests on `Millipede.Lower.statement` and the target's
`Millipede.Backend.select_correct_within`, `Millipede.TypeSound.fn_fits` and
`Millipede.TypeSound.fn_refFree`.
`Millipede.Link.canonical_realises` and `Millipede.Link.realisesCore_canonical` show that the
canonical environment realises the Core meanings a caller assumes and is realised by the code of
each callee, because every outcome that represents a Core result agrees with the canonical one
where a caller can see, by `Millipede.Link.represents_agree`.

`Millipede.Link.realise_steps` composes the theorems of the modules in link order, each module's
conclusions discharging the premises of the modules that import it. `Millipede.Link.unitBuilt`
proves that the compile of each module gives the build that theorem takes: each function compiled
from the inliner's output and placed at its symbol's address with the stack and cost of its
declaration, in the setting the link and the loader give. What a module's theorem assumes of its
own symbols the link gives. `Millipede.Link.Separate.steps` proves that each
function's symbol means the function in the program's meanings, because `linkUnits` refuses a
symbol that two units declare and each function calls only functions before it.
`Millipede.Link.Steps.noC` proves that no unit of a linked program calls C, because `linkUnits`
refuses a C function that no object defines or that a unit declares, and the object of a
compiled unit defines only what the unit declares. `Millipede.Link.UnitBuild.fnFacts` gives each
function the checks `lower` assumes, which the compile runs again after the inliner, and the
agreement of each of its system calls with the model, which `Millipede.Driver.linuxAgrees_sound`
proves from the compile's check. `Millipede.Link.programBuilt` proves that the link and the
loader give the setting: `Millipede.Link.LoadedLink.fn_placed` places each function of each unit's
object, and the reactor's, at its symbol's address, patched as the selector's proof assumes.
`Millipede.Link.reactorCode_holds` gives from these the code of `init` and `step` that
`Millipede.Link.reactorSim` needs to prove that the machine simulates the source reactor. The
reactor's own code is proved on the machine model: `Millipede.X64.prologue_state` runs the
prologue of `X64.reactorInstrs`, `Millipede.X64.reactor_enter` runs a call into the callee's
entry, and
`Millipede.Link.stepN_events` shows that the process ends at the first event that ends it, as the
source reactor cuts a call's events.

The passes from Flat to the machine carry no open claim: `Millipede.X64.select_correct` proves
that the selected and assembled code of a Lin function realises the function's Lin meaning on the
machine, C and system calls included, and `Millipede.Link.flat_realises` joins it with
`Millipede.Linearize.correct` and `Millipede.Backend.runFn_sound`. On each target the machine's
call of a C function is Core's extern call of it, by `Millipede.Link.Compose.x64_ccall`,
`Millipede.Link.Compose.a64_ccall` and `Millipede.Link.Compose.rv64_ccall`. A call through
`extern c` of a C function whose result goes through a hidden pointer follows AAPCS64 and the
RISC-V convention on those targets, by `Millipede.A64.hccall_step` and `Millipede.RV64.hccall_step`.

## Gaps

The step bound is a generous bound against denial of service rather than a count. Each
function's declared cost is `Driver.costFactor` times twice the length of its selected code, plus
the declared cost of each callee called outside a loop once and of each callee called in a loop
once for each unit of cost the function charges, by `Lin.callBound`, rounded up to a power of
two. The factor is one more than the steps of Lin a run may take, `Lin.tickSpan` of the
allocated code for each of the `Lower.tickBound` units of cost the run charges and one span
more. The compile of a module refuses it when some cycle of a function's allocated code charges
no cost, or when its selected code is longer than the cost model allows for one pass over its
body. Declared costs add along a chain of calls, and multiply only where a loop calls a function.
The link adds the reactor's own instructions
to the costs of `init` and `step` and rounds up to a power of two. A declared stack is the
function's frame and the largest declared stack of its callees, not rounded. A C function declares
its cost and its stack, which are trusted, with `mp extern c`, and a function that calls one that
declares both is bounded by them. A function that
calls a C function that declares less, directly or through a callee, has a declaration marked unbounded, and a program whose
`init` or `step` is unbounded has no stack or step bound. On Linux, whose programs make their
system calls themselves, the link refuses such a program when no unit calls C, because the
headline needs the stack bound to show that the stack fits the loader's region. The headline for
programs that call C places an entry of each C function in the machine, whose call is one step, so
it says nothing of the C code's own instructions. The headlines cover programs whose modules each
define only generic functions or none, and whose instances `Separate` lists as compiles in the
units of their generic functions, with the cost of each instance the open claim
`Millipede.Link.InstanceCost.Statement`. The link refuses a symbol two units declare, a C function that no object
defines or that a unit declares, a root whose starting value is not written as zero bytes or
which cannot pass by reference, and an image whose numbers do not fit an ELF executable's
fields.

`Core.Exp.loop` takes its static bound `limit` as a number, so a loop over the elements of a
slice, bounded by the slice's length at run time, has `sizeMax` as its static bound and a cost
bound that is a multiple of `sizeMax`. Cost bounds linear in the size of an input are blocked for
the same reason.

A generic function is compiled once for each instance a program calls, by
`Millipede.Driver.withInstances` at the link, from the body the unit of its module holds, and
`Millipede.Driver.compileInstance_ok` shows that a compiled instance has the symbol and signature
its declaration gives, a stack within its declared stack, and a cost under the cost model,
`Driver.modelCost`, within its declared cost. The cost of its code in machine steps is not
checked against that declaration. `Millipede.Link.Separate` lists the unit of each instance as a
compile of its own, `Millipede.Link.CompileStep.Compiles.inst`, after the unit of its generic
function and the units of the instances it calls, and `Millipede.Link.realise_steps` gives every
function that is not generic code that realises its declaration, the functions of instances
among them, when each instance's code costs at most its declaration, which is the open claim
`Millipede.Link.InstanceCost.Statement`. That claim holds of some instances and not of others,
because the declaration of a generic function bounds its cost under the cost model and not from
code, so the headline covers a program with instances only when the claim holds of each of them;
`Millipede/Tests/Programs/GenericHeadline.lean` computes it for the programs `generic` and
`stack`, where it fails for the instances of `generic` and for three of the six of `stack`. A
module that defines generic functions and functions that are not generic is not covered, and
neither is a function that is not generic calling an instance its own module defines. The Core
statements of a generic function hold for every value of its parameters, and its callers cite
them at the instance they call, as `Millipede/Tests/MetaGeneric.lean` checks. The evidence of the
compiled instances is `Millipede/Tests/Generic.lean`, which runs such a program on the machine
model, and the programs `generic` and `stack` of `scripts/test-multimodule.sh`.

## Checks

`scripts/gate.sh` builds the library and its tests, runs every `scripts/test-*.sh`, runs the
audit and records the line counts of `scripts/loc.sh`. `scripts/audit.sh` fails on `sorry`,
`admit`, `axiom`, `native_decide` and on `bv_decide` outside a target's encoding lemmas. It also
fails on a claim missing from `doc/claims`, and on a change of the axioms that
`Millipede/Tests/Axioms.lean` records for the theorems the headline rests on.
