# Targets

Millipede compiles for five targets, x64 Linux, arm64 Linux, RV64 Linux, x64 Windows and arm64
macOS. A
target is a Lean value of type `Target` that bundles an instruction-set model, a model of the
system calls on that instruction set, an executable format with its loader model, a cost model
and a frame model. The
compiler and its proofs are written once for every target, so this document describes only what
each target supplies.

A program reaches the system only through three system calls, `read`, `write` and `exit`. The three Linux targets
produce static ELF executables that call the kernel directly and use no C library and no dynamic
linking. The Windows target writes a PE32+ console image and the macOS target a Mach-O
executable, and each reaches the system through a routine that the compiler adds to the
program.

## ISA models

An instruction-set model, or ISA model, gives an instruction type, a register file, an encoder,
a decoder, and the effect of executing one instruction. One machine step fetches the bytes at the
program counter from executable memory, decodes them and executes the instruction. A step that
cannot decode its bytes, or that faults, leaves the machine stuck.

Each model covers only the instructions that the compiler emits. Any other byte sequence fails to
decode. The correctness theorem shows that compiled code never gets stuck, so it never reaches an
instruction outside the model, and an instruction left out of the model cannot make the theorem
false. Only a mistake in what is modelled can.

The x64 model has the 16 general registers, the instruction pointer `rip`, and the flags CF, ZF,
SF and OF. Its instructions are 64-bit moves, loads and stores, byte loads and stores, `lea`,
`add`, `sub`, `and`, `or`, `xor`, `cmp`, `imul`, `div`, shifts by `cl`, `setcc`, `movzx`, the
conditional and unconditional jumps, `call`, `ret`, `push`, `pop` and `syscall`. A memory operand
is a base, optionally plus an index (scale 1), with a 32-bit displacement, or relative to `rip`;
a data access is `[r15 + a + off]`, and every function's entry puts the data region's address
into `r15` by `lea r15, [rip + mp_mem]`. Stores of immediates
(`mov qword [m], imm32`, `mov byte [m], imm8`) and `op r, imm32` take sign-extended 32-bit values. `div` faults when
the divisor is zero, and an access to a non-canonical address faults. Where Intel leaves a flag
undefined the model makes a fixed choice, and compiled code never reads such a flag.

The arm64 model has the registers `x0` to `x30`, the stack pointer, the program counter and the
flags N, Z, C and V. Every instruction is one 32-bit word. The subset has `movz`, `movn` and
`movk` for constants, addition and subtraction, the logical operations, multiply-add, division,
shifts and bit-field moves, conditional selects, loads and stores of every width, `adr` and
`adrp`, the branches `b`, `bl`, `b.cond` and `cbz`, `ret` and `svc`. Division by zero gives zero.
A load or store based on `sp` faults when `sp` is not a multiple of 16, as Linux enables that
check for user code. Every function's entry sets `x29` to the data region's address
(`adrp`, `add`), nothing else writes it, and a load or store of the data region is `[x29, a]` or
`add x16, a, #off; [x29, x16]`.

The RV64 model has the registers
`x0` to `x31` and the program counter and no flags, where `x0` reads as zero and ignores writes.
Every instruction is one 32-bit word, since the compressed extension C is left out. The subset
has `lui`, `auipc`, the register and immediate arithmetic, logical, shift and comparison
operations of RV64I, `addiw`, the multiplications and divisions of the M extension, loads and
stores of every width, `jal`, `jalr`, the six conditional branches and `ecall`. Division by zero
gives all ones for `div` and `divu` and the dividend for `rem` and `remu`. A misaligned load or
store succeeds, because Linux completes such accesses for user code, while a jump to an address
that is not a multiple of 4 faults. Its Linux model takes the call number in `a7`, the arguments
in `a0` to `a5` and returns the result in `a0`, with the numbers of arm64, and its ELF files have
the machine `EM_RISCV` and pages of 4 KiB. The selector makes an extern call one `ecall` with its number in `a7` and its
arguments in `a0` to `a2`, and a one-byte `read` reads into the destination slot, which the code
after the call sets to all ones unless the call returned 1.

An RV32 model is built for a future 32-bit RISC-V target, which has no selector yet. Its
instructions are those of the RV64 model without `addiw`, the doubleword accesses and `lwu`, and a
shift by an immediate takes an amount below 32. These instructions have the same words on both
machines, so RV32 encodes and decodes through the RV64 codec and only adds a check that the
decoded instruction exists on RV32. It has 32-bit registers, which the shared ISA interface reads
zero-extended to 64 bits, and it computes addresses modulo 2³². The base configuration RV32E has
only the registers `x0` to `x15`, so an instruction that names `x16` to `x31` neither encodes nor
decodes there. Its Linux model, on RV32I only, takes the call number in `a7`, the arguments in
`a0` to `a5` and returns the result in `a0`, with the numbers of RV64 and 94 for `exit_group`, and
its ELF files are 32-bit with the machine `EM_RISCV`, header flags 0 for the soft-float ABI and
pages of 4 KiB.

A Thumb-2 model of ARMv7-M is built for a future 32-bit Cortex-M target, which has no selector
yet. It has sixteen 32-bit registers, with `sp` as `r13` and `lr` as `r14`, the program counter
and the flags N, Z, C and V, and the shared ISA interface reads each register zero-extended to 64
bits. The subset has the modified-immediate and register forms of `and`, `orr`, `eor`, `add`,
`sub` and `rsb`, `addw` and `subw`, `mov`, `movw` and `movt`, shifts by an immediate and by a
register, `cmp` and `cmn`, `mul`, `udiv` and `sdiv`, loads and stores of bytes, halfwords and
words, `b`, `b<c>`, `bl`, `bx` and `svc #0`. The encoder emits the 32-bit form of every
instruction except `bx` and `svc`, while the decoder also reads the common 16-bit forms. Division
by zero gives 0, which is what the processor does while its trap on division by zero is clear,
so the model assumes that the trap is off. Its Linux model follows the EABI, which takes the call number in `r7`, the
arguments in `r0` to `r6` and returns the result in `r0`, and its ELF files are 32-bit with the
machine `EM_ARM` and pages of 4 KiB.

An i386 model of 32-bit x86 is built for a future target, which has no selector yet. It has the
eight 32-bit registers `eax` to `edi`, the instruction pointer `eip` and the flags CF, ZF, SF and
OF, and it reads each register zero-extended to 64 bits, as the Thumb-2 model does. The subset
has 32-bit moves, loads and stores, zero-extending byte and word loads, byte and word stores,
`lea`, `add`, `or`, `adc`, `sbb`, `and`, `sub`, `xor` and `cmp` with a register, a 32-bit
immediate or a memory operand, `imul` with two or three operands, `mul` and `div` on `edx:eax`,
shifts by an immediate and by `cl`, `setcc`, `movzx`, `jcc` and `jmp` with 8-bit and 32-bit
displacements, `call`, `ret`, `push`, `pop` and `int 0x80`. A memory operand is a base with a
32-bit displacement, a base plus a scaled index with a 32-bit displacement, or an absolute
address. A byte-register operand names `al` to `bl` or `ah` to `bh`, as on the processor. A shift
count is taken modulo 32. `div` faults when the divisor is zero or the quotient does not fit in
32 bits, which the processor reports as a divide error. Where Intel leaves a flag undefined the
model follows `qemu-i386`. Its Linux model takes the call number in `eax`, the arguments in
`ebx`, `ecx` and `edx` and returns the result in `eax`, and its ELF files are 32-bit with the
machine `EM_386` and pages of 4 KiB.

A model of the Motorola 68020 is built for a future big-endian 32-bit target, which has no
selector yet. It models the 68020 rather than the 68000 because the 68020 has 32-bit
multiplication and division, 32-bit branch displacements and a scaled index register. It has
eight data registers, eight address registers with `sp` as `a7`, the program counter and the
condition codes X, N, Z, V and C. The subset has `move` of bytes, words and longs, `movea`,
`moveq` and `lea`, the long forms of `add`, `sub`, `and`, `or`, `eor` and `cmp` with a data
register as destination and their immediate forms, `addq` and `subq`, `addx` and `subx`, `neg`,
`not`, `swap`, the shifts `lsl`, `lsr` and `asr` and the rotations `rol` and `ror`, `mulu.l`,
`muls.l` and `divu.l`, `ext` and `extb`, `tst`, `s<c>`, `bra`, `b<c>`, `bsr`, `jsr`, `jmp`, `rts`,
`link`, `unlk` and `trap #0`. An operand is a data or address register, an address register
holding the address, an address register plus a 16-bit displacement, an address register plus
an 8-bit displacement and a scaled index register, an absolute address or an immediate. The
machine is big-endian, so its loads and stores reverse the byte order of `Memory`'s
little-endian words, and a selector for it will have to reverse every multi-byte value of the
little-endian Core layout. Division by zero raises an exception, which the model treats as a
fault. Its Linux model takes the call number in `d0` and the arguments in `d1` to `d5`, and
returns the result in `d0`, and its ELF files are 32-bit and big-endian with the machine
`EM_68K` and pages of 4 KiB.

Each model proves the same laws. Decoding an encoded instruction gives the instruction back with
its length. An instruction other than the system call changes only the registers and memory
bytes it names, and leaves the world unchanged. Instruction fetch reads only executable memory,
and a store needs writable memory. Some lemmas about the bits of encodings are proved with the
tactic `bv_decide`, which the project allows nowhere else.

## ABI models

The system-call model of a target says how a program asks the kernel for a system call. It reads
the call number and the arguments from registers, reads the bytes of any buffer the call takes
from memory, passes the call to the oracle, writes the bytes the oracle returns into the output
buffer, and writes the result word back. A call with an unknown number, or a buffer the program
cannot read, leaves the machine stuck. After `exit` the machine stays where it is.

The three Linux targets differ only in where these things are.

| | x64 Linux | arm64 Linux | RV64 Linux |
|---|---|---|---|
| instruction | `syscall` | `svc #0` | `ecall` |
| call number | `rax`: `read` 0, `write` 1, `exit` 60 | `x8`: `read` 63, `write` 64, `exit` 93 | `a7`: `read` 63, `write` 64, `exit` 93 |
| arguments | `rdi`, `rsi`, `rdx` | `x0`, `x1`, `x2` | `a0`, `a1`, `a2` |
| result | `rax` | `x0` | `a0` |
| registers changed | `rax`, and `rcx` and `r11` by the instruction | `x0` only | `a0` only |

At process entry every register is zero except the stack pointer. The stack lies below a fixed
address, `0x7ffffffff000` on x64, `0x7fffff0000` on arm64 and `0x3ffffff000` on RV64, which is
the end of the smallest RISC-V user address space less one page. Linux places the stack at a random
address, but compiled code never observes an address, so the model's fixed choice cannot be
seen.

The x64 Windows target selects every program as for x64 Linux and then replaces each
system-call instruction by a call of a routine, so selection, register allocation and the budget
check are those of Linux. Windows has no stable system-call numbers, so each `syscall` becomes
`call mp_win_sys`. That routine takes the Linux number and arguments and calls `ExitProcess`,
`GetStdHandle`, `WriteFile` or `ReadFile` of kernel32.dll through the import address table by the
Windows x64 calling convention, and it returns the count on success and `2^64 - 1` on any failure.

The arm64 macOS target selects every program with the arm64 register selector on a platform whose
system call is `bl mp_mac_sys`, so register allocation and the shape of every other block are
those of Linux. The routine calls libSystem's `write`, `read`, `_exit` and `__error` through a
global offset table that dyld fills from bind opcodes, so the images contain no system-call
instruction. The table lies in a segment `__DATA_CONST` after the program's segments, which dyld
makes read-only after binding. The routine keeps the registers that the selector uses across a
call in the static region `mp_mac_save`, so `sp` does not move, and it turns a result of `-1`
into the negated `errno` without a branch, so it returns the Linux result word in every case. Its
loader model maps a page of arm64 model functions where the table points, and these make the
Linux calls and set a model `errno`. Both the Windows and the macOS images start with a sequence
that sets every register but the stack pointer to zero and then jumps to `main`.

## The internal calling convention

Calls between Millipede functions use a convention of Millipede's own, which is the same in
shape on both instruction sets. A function with a frame of `F` slots reserves its frame on entry, and slot
`x` is the word at `sp + 8x`. On x64 the return address lies just above the frame. On arm64 the
frame also holds the saved link register `x30`, and its size is rounded up to a multiple of 16
bytes, or of 4 KiB from 510 slots on, so that one instruction can reserve it.

To call a function with a frame of `G` slots, the caller writes the arguments and zeros directly
into the words that will be the callee's frame, then calls it. It writes only the words of the
callee's locations that are live at the callee's entry, since the callee writes the others before
it reads them. The callee's return loads the
returned words into registers and frees the frame, and the caller stores them into its own
locations. x64 returns up to eight words in `rax`, `rcx`, `rdx`, `rsi`, `rdi`, `r8`, `r9` and
`r10`. arm64 returns up to fourteen in `x0` to `x13`.

A register location is a frame slot that register allocation has placed in a machine register.
The preserved ones are `rbx`, `rbp` and `r12` to `r14` on x64 and `x19` to `x28` on arm64, which
nothing else uses, and they are saved through the callee's frame. The caller-saved ones are
`r8`, `r9`, `r10`, `rdi`, `rsi` and `rdx` on x64 and `x4` to `x7`, `x10` to `x14`, `x8` and
`x0` to `x3` on arm64. A call destroys them all; an extern call destroys `rdi rsi rdx` on x64 (its
arguments) and `x8`, `x0` to `x2` on arm64 (its number, arguments and result); a division
destroys `rdx` and a remainder `rdi rsi rdx` on x64. Each holds only values live across no
instruction that destroys it (`Live.clobOk` over the clobber set `cls`). A `ret` loads the
result registers, the caller moves the results into their locations and a `write` or `read` of a
buffer sets its argument registers each by one parallel move (`Sel.PMove.seq`, through `r11` or
`rcx` on x64 and `x16` or `x17` on arm64), so an operand may sit in any argument or result register
and a result may stay in the register it arrives in.
They are never saved, so they have no frame word: slot `x` of a frame is its word `x - c`
(`Sel.frameW`). A
callee's caller-saved locations receive their arguments in registers, by a parallel move
through a temporary (`rax`, `x9`). With caller-saved locations a function returns at most five
words on x64 and four on arm64. Before a call, the
caller stores each register the callee may use into the matching word of the callee's frame,
which the callee leaves free for this purpose, and the callee's return restores them. The caller
skips a register whose value is dead after the call, unless the register belongs to a deeper
activation or holds an argument; the restore of a skipped register loads a value nobody reads. A frame
therefore does not grow when registers are used, and the stack bound is no larger with registers
than without: the linker reserves `P.stackBytes (φ.words k c)`, which charges each frame only its
words, and register allocation compares frames in words (`RegAlloc.frameOk`). The scratch
registers every block uses hold no location (x64 `rax rcx`, arm64 `x9`, `x15` to `x17`), nor does
`r11`, which `syscall` destroys on hardware but not under qemu. The register `x18`
is never used, because Apple platforms reserve it.

## Cost and frame models

Each target supplies a cost model `κ`, which gives the number of instructions allowed for each
kind of source construct, and a frame model `φ`, which gives the bytes of stack occupied by a
call with `w` frame slots. On x64 a frame takes `8(w + 1)` bytes, the slots and the return
address. On arm64 it takes the slots and the saved `x30`, rounded as described above. The
compiler checks each program's selected code against `κ`, and the frame model enters the stack
bound by a theorem. Both are described in [resources.md](resources.md).

## Object formats and loaders

A format has a writer, which turns a linked image into the bytes of a file, and a loader model,
which says what the operating system does with such a file. Three formats are built. Static
ELF64 is the format of the Linux targets, PE32+ that of x64 Windows, and Mach-O that of arm64
macOS. The ELF
writer emits an ELF header, one `PT_LOAD` program header per segment, and a `PT_GNU_STACK`
header whose size is the stack the program needs and whose flags make the stack readable,
writable and not executable. The file has no section headers.

The loader model is a Lean function from bytes to the initial machine state. It is stricter than
the kernel, because it accepts only files of the shape the writer produces, and for such a file it
gives the memory the kernel would map: the bytes of each segment followed by zeros, with page
permissions from the segment's flags, a stack of the requested size below the stack top, and
the entry registers. Each format proves two laws. The writer refuses an image that is not
valid, and loading the written bytes gives exactly the image's initial state.

An image has up to three segments, each with one set of permissions: code that is readable and
executable, constants that are only readable, and the static data that is readable and writable.
No page is both writable and executable, so code never changes. The text starts at `0x400000` on
both Linux targets. x64 lays out segments in pages of 4 KiB. arm64 lays them out in pages of 64 KiB
and pads each code and constant segment in the file to a whole page, so that kernels with 4, 16
or 64 KiB pages all map the same bytes. The writable segment comes last, and its trailing zeros
are left out of the file, since every kernel fills them with zeros.

A PE32+ file is a console executable whose image base is the page before the first segment, so
the segments must follow each other without a gap from there, and the base must be a multiple of
64 KiB. Windows has no stable system-call numbers, so the writer adds a read-only import section
after the last segment that imports a fixed list of functions from one DLL. The loader fills the
import address table of that section with the address of each function. The file has no base
relocations because the code is position-independent, and its stack reserve equals its commit,
so the whole stack is mapped when the program starts.

The PE loader model checks every header field. The varying ones, which are the entry point, the
image base, the image and header sizes, the stack size, the section table, and the import and
import address table directories, are checked against the sections and imports the model reads.
The fixed ones, which include the machine, the PE32+ magic, the section and file alignment, the
console subsystem, the DLL characteristics and the empty data directories, must hold exactly the
values the writer writes, so the laws alone cannot show that those values are right. Tests
compare them with the offsets of the PE/COFF specification and with files that lld-link makes.
The model ignores the section names, the hints of the import names and the bytes of the import
address table in the file, because Windows ignores them too. `load` leaves the headers and the
import section unmapped, so it gives exactly the image's initial state, and a second model also
maps them and fills the address table, with each slot proved to hold its function's address on a
read-only page. No file has run on Windows. The files run under wine, whose loader accepts files
that Windows refuses, so a run under wine shows only that the code does what it should.

The Mach-O format is a position-independent executable for arm64 macOS. macOS runs no fully static
executable, so the file names dyld as its dynamic linker and imports libSystem, and its bind
opcodes bind the slots of the offset table to the functions the program calls. The writer puts the header in a page of its
own and each segment in whole 16 KiB pages above a 4 GiB `__PAGEZERO`, and it ends the file with an
ad-hoc code signature that holds the SHA-256 hash of every 4 KiB page before it. `LC_MAIN` gives the
entry point and a stack size that adds 512 KiB for dyld and the arguments to what the image asks
for.

The Mach-O loader model accepts only files of exactly this shape. It checks the header, the order
and contents of the load commands, each segment's protections, alignment, file range and single
section, the entry point inside `__TEXT`, and the signature, whose page hashes it recomputes from
the file's bytes. It is stricter than macOS, which checks a page's hash only when the page is
first touched and runs a file with a trailing byte after the signature. The model ignores the
contents of `LC_UUID` and of the header page after the commands, and it places the program at the
addresses in the file, while macOS slides it. The good files ran as expected on an arm64 Mac.
Corrupted files with a recomputed signature were run there too. macOS refused those with a wrong
magic, processor type, dyld path, command count, PIE flag, `__PAGEZERO` size, data alignment or
overlap, or text file offset, and a file with too small a stack crashed. It ran files with a
section outside its segment, a wrong `sizeofcmds`, an executable read-only segment or a writable
text segment, all of which the model refuses.

Every target that runs on Linux can also write its object as an ELF64 relocatable object, a `.o`
file that a system linker links with other objects. The file holds the object's sections, with
code as `SHT_PROGBITS` that is allocated and executable and zero-initialised data as
`SHT_NOBITS`, a symbol table with the local symbols first, an undefined global symbol for every
name that a relocation uses and the object does not define, and one `SHT_RELA` section for the
relocations of each section. Each relocation kind has the type of the processor supplement:
`pc32` is `R_X86_64_PC32` or `R_AARCH64_PREL32`, `abs64` is `R_X86_64_64` or `R_AARCH64_ABS64`,
and the arm64 fixups are `CALL26`, `CONDBR19`, `ADR_PREL_LO21`, `ADR_PREL_PG_HI21`,
`ADD_ABS_LO12_NC` and the `LDST` forms of `ABS_LO12_NC`. A section's name must fit its kind,
such as `.text` or `.text.hot` for code, because a system linker places a section by its name.

A reader model, written from the gABI and the processor supplements, turns such a file back into
an object, and it refuses most objects that a C compiler makes, whose relocations name section
symbols. It reads the file the writer made as the original object with its local symbols listed
first, and that order does not change what Millipede's linker does, so linking the objects read
back from the files gives the same image as linking the originals. The object of a program is
the one its executable is linked from, which is proved. What a system linker does with the file
is not modelled and no theorem covers a program it links. Tests link the objects of three
programs with GNU ld and ld.lld on both machines and compare the programs' behaviour with
Millipede's own executables, and they link Millipede code with C objects. Compiled code cannot
call C or be called from C yet, because its calling convention differs from C's, so only the
entry symbol can be called from C.

## Adding a target

Another target needs a `Target` value and a backend. The target needs an ISA model with its
laws, a system-call model, a format with its laws, a cost model and a frame model. The backend
needs a selector that gives the block of each Lin instruction and the entry sequence of each
function, a proof that each block simulates its Lin instruction, the instruction counts that
the budget check uses, an assembler with its laws, and linker settings. Nothing before
instruction selection changes. Once the backend proves its laws, the shared composition gives
the correctness theorem for the new target.

## Planned

The design calls for the C calling conventions of each platform, calls to and from C, and
relocatable objects for a system linker. ELF relocatable objects are built for the two Linux
targets, with no driver option that writes them. See [../roadmap.md](../roadmap.md) and
[deviations.md](deviations.md).

## Where this lives

| item | location |
|---|---|
| `Target`, `Machine.run` | Millipede/Target/Target.lean |
| `Isa`, `Isa.Laws` | Millipede/Target/Isa.lean |
| `Abi`, `Abi.linux` | Millipede/Target/Abi.lean |
| x64: `X64.isa`, `X64.linux`, `X64.κ`, `X64.φ`, selection | Millipede/Target/X64/ |
| arm64: `A64.isa`, `A64.linux`, `A64.κ`, `A64.φ` | Millipede/Target/A64/ |
| arm64 selector with register locations | Millipede/RegAlloc/A64Reg.lean |
| RV64: `RV64.isa`, `RV64.laws`, `RV64.linux` | Millipede/Target/RV64/ |
| RV32: `RV32.isa`, `RV32.laws`, `RV32.linux`; ELF32: `Elf.rv32Linux` | Millipede/Target/RV32/, Millipede/Object/Elf/Elf32.lean |
| Thumb-2: `Thumb.isa`, `Thumb.laws`, `Thumb.linux`; ELF32: `Elf.armLinux` | Millipede/Target/Thumb/, Millipede/Object/Elf/Elf32.lean |
| i386: `X86.isa`, `X86.laws`, `X86.linux`; ELF32: `Elf.i386Linux` | Millipede/Target/X86/, Millipede/Object/Elf/Elf32.lean |
| 68020: `M68k.isa`, `M68k.laws`, `M68k.linux`; big-endian ELF32: `Elf.m68kLinux` | Millipede/Target/M68k/, Millipede/Object/Elf/Elf32.lean |
| RV64 backend: `RV64.κ`, `RV64.Select.selectFb`, `RV64.Select.init_of_link` | Millipede/Target/RV64/Backend.lean, Init.lean |
| `x64Linux`, `arm64Linux`, `rv64Linux`, `x64Windows`, `arm64MacOS`, `backends` | Millipede/Top/Compile.lean |
| x64 Windows: `X64.Win.windows`, `mp_win_sys` | Millipede/Target/X64/Windows.lean |
| arm64 macOS: `A64.MacLib.macos`, `A64.MacLib.plat`, `mp_mac_sys`, the start sequence | Millipede/Target/A64/MacLib.lean, MacOS.lean |
| `Format`, ELF writer and loader model | Millipede/Object/Format.lean, Millipede/Object/Elf/ |
| PE32+ writer and loader model, `Pe.win64` | Millipede/Object/Pe/ |
| Mach-O writer, loader model and SHA-256 | Millipede/Object/MachO/ |
| `Image`, `link` | Millipede/Object/Image.lean, Link.lean |
| ELF relocatable objects, `Compile.objects` | Millipede/Object/ElfRel/ |
