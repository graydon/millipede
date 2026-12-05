# Targets

Millipede has one target, x64 Linux. A target is a Lean value of type `Target` that bundles an instruction-set model, a model of
the system calls on that instruction set, an executable format with its loader model, a cost model
and a frame model. The compiler and its proofs are written once for every target, so this
document describes only what each target supplies.

## ISA models

An instruction-set model, or ISA model, gives an instruction type, a register file, an encoder,
a decoder, and the effect of executing one instruction. One machine step fetches the bytes at the
program counter from executable memory, decodes them and executes the instruction. A step that cannot decode its bytes, or that faults, leaves the machine stuck.

Each model covers only the instructions that the compiler emits, and any other byte sequence fails
to decode. The correctness theorem shows that compiled code never gets stuck, so an instruction
left out of the model cannot make the theorem false. Only a mistake in what is modelled can.

The x64 model has the 16 general registers, the instruction pointer `rip`, and the flags CF, ZF,
SF and OF. Its instructions are 64-bit and byte moves, loads and stores, `lea`, the
arithmetic and logical operations with `cmp`, `imul` and `div`, shifts by `cl`, `setcc`, `movzx`,
jumps, `call`, `ret`, `push`, `pop` and `syscall`. A memory operand
is a base, optionally plus an index (scale 1), with a 32-bit displacement, or relative to `rip`; a
Lin address is the machine address, so a data access is `[a + off]`, and the base of the running
function's data block is `lea x, [rsp + off]`. Immediates of 32 bits are sign-extended. `div` faults when the divisor is zero,
and an access to a non-canonical address faults. Where Intel leaves a flag undefined the model
makes a fixed choice, and compiled code never reads such a flag.

The model proves these laws. Decoding an encoded instruction gives the instruction back with
its length. An instruction other than the system call changes only the registers and memory
bytes it names, and leaves the world unchanged. Instruction fetch reads only executable memory,
and a store needs writable memory. 

## ABI models

The system-call model of a target says how a program asks the kernel for a system call. It reads
the call number and the arguments from registers, reads the bytes of any buffer the call takes
from memory, passes the call to the oracle, writes the bytes the oracle returns into the output
buffer, and writes the result word back. A call with an unknown number, or a buffer the program
cannot read, leaves the machine stuck. After `exit` the machine stays where it is.

The instruction is `syscall`, the call number is in `rax` (`read` 0, `write` 1, `exit` 60), the
arguments are in `rdi`, `rsi` and `rdx`, the result is in `rax`, and the instruction changes `rax`, `rcx` and `r11`.

At process entry every register is zero except the stack pointer. The stack lies below a fixed
address, `0x7ffffffff000`. Linux places the stack at a random
address, but compiled code never observes one, so the fixed choice cannot be seen.

## The internal calling convention

Calls between Millipede functions use a convention of Millipede's own, which has the same shape
on every instruction set. A function with a frame of `F` slots reserves its frame on entry, and
slot `x` is the word at `sp + 8x`. The return address lies just above the frame.

To call a function with a frame of `G` slots, the caller writes the arguments and zeros directly
into the words that will be the callee's frame, then calls it. It writes only the words of the
callee's locations that are live at the callee's entry, since the callee writes the others before
it reads them. The callee's return loads the returned words into registers and frees the frame,
and the caller stores them into its own locations. x64 returns up to eight words in `rax`, `rcx`,
`rdx`, `rsi`, `rdi`, `r8`, `r9` and `r10`. The
lowering returns at most two words this way and passes a larger result through a hidden result
pointer.

A register location is a frame slot that register allocation has placed in a machine register. The
preserved ones are `rbx` and `r12` to `r15` on x64, which
nothing else uses, and they are saved through the callee's frame. The caller-saved ones are `r8`,
`r9`, `rcx`, `rdi`, `rsi` and `rdx`. A call destroys every
caller-saved register. An extern call destroys its number,
argument and result registers, which are `rcx rdi rsi rdx` on x64, where `syscall` overwrites
`rcx`, and a shift
destroys `rcx`, which holds its count, a division `rdx` and a remainder `rdi rsi rdx`.
Each caller-saved register holds only values live across no instruction that destroys it. A `ret`
loads the result registers, the caller moves the results into their locations and a `write` or
`read` of a buffer sets its argument registers each by one parallel move. Caller-saved locations are never saved, so they have no frame
word, and a callee's caller-saved locations receive their arguments in registers. With
caller-saved locations a function returns at most five words. Before a call, the caller
stores each register the callee may use into the matching word of the callee's frame, which the
callee leaves free for this purpose, and the callee's return restores them. The caller skips a
register whose value is dead after the call, unless the register belongs to a deeper activation or
holds an argument. A frame therefore does not grow when registers are used, so the stack bound is
no larger with registers than without. The scratch registers that every block uses, `rax r10`, hold no location, and neither does `r11`, which `syscall` destroys on
hardware but not under qemu.

Calls use the standard C convention. The allocator
places word parameter `j` of a function, for `j < 6`, in the `j`-th integer argument register of
the C convention, which is `rdi rsi rdx rcx r8 r9`. A function computes the base of its data block from `rsp`, so no argument
word carries it. The caller
passes in its register each word the callee reads at entry and receives the results in `rax`,
`rdx`, `rcx`, `rsi`, `rdi`, `r8`, `r9` and `r10`. The callee saves into its own frame the preserved registers its code writes and
restores them before it returns. Every function, `main` included, also keeps a frame
record, as a C compiler does with frame pointers: its entry is `push rbp; mov rbp, rsp` before the
`sub rsp` of its frame, and its return pops `rbp` just before `ret`. So `rbp` holds no location,
and the word it points at holds the caller's `rbp` with the return address above it, which is the
chain that a debugger or a profiler walks, across separately compiled modules and C code alike.

The fourth word parameter is in `r10` instead of `rcx`, which is the selector's scratch
register, and a frame is rounded so that its words, the saved `rbp` and the return address are an
even number of words, which keeps `rsp` a multiple of 16 at every call. A result of more than `maxRet` words has no
laws under the standard convention. When the selector refuses an allocation,
the compiler refuses the program.

## Cost and frame models

Each target supplies a cost model `costModel`, which gives the number of instructions allowed for each
kind of source construct, and a frame model `frameModel`, which gives the bytes of stack occupied by a
call with `w` frame slots, such as `8(w + 3)` on x64 for the slots, the saved frame pointer, the
return address and a word that the standard convention may add so that `rsp` is a multiple of 16
at every call. The
compiler checks each program's selected code against `costModel`, and the frame model enters the stack
bound by a theorem. Both are described in [resources.md](resources.md).

## Object formats and loaders

A format has a writer, which turns a linked image into the bytes of a file, and a loader model,
which says what the operating system does with such a file. Static ELF64 is the format of
x64 Linux. The ELF64 writer emits an ELF header, one `PT_LOAD` program
header per segment, and a `PT_GNU_STACK` header whose size is the stack the program needs and
whose flags make the stack readable, writable and not executable. The file has no section headers.

The loader model is a Lean function from bytes to the initial machine state. It accepts only files
of the shape the writer produces, and for such a file it gives the memory the kernel would map: the
bytes of each segment followed by zeros, with page permissions from the segment's flags, a stack
of the requested size below the stack top, and the entry registers. Each format proves two laws: the writer refuses an invalid image, and loading the written bytes
gives exactly the image's initial state.

An image has up to three segments: code that is readable and executable, constants that are only
readable, and the static data that is readable and writable. No page is both writable and
executable, so code never changes. The text starts at `0x400000`, and segments lie in pages of 4 KiB. The writable segment comes last, and its trailing zeros are left out of the file.

The x64 Linux target can also write its object as an ELF64 relocatable object, a `.o`
file that a system linker links with other objects. The file holds the object's sections, with
code as `SHT_PROGBITS` that is allocated and executable and zero-initialised data as
`SHT_NOBITS`, a symbol table with the local symbols first, an undefined global symbol for every
name that a relocation uses and the object does not define, and one `SHT_RELA` section for the
relocations of each section. Each relocation kind has the type of the processor supplement,
such as `R_X86_64_PC32` for `pc32`, except that an x64
`pc32` field against an undefined symbol has `R_X86_64_PLT32`, as the psABI asks of calls. A
section's name must fit its kind, such as `.text` or `.text.hot` for code, because a system linker places a section by
its name.

A reader model, written from the gABI and the processor supplements, turns such a file back into
an object, and it refuses most objects that a C compiler makes, whose relocations name section
symbols. Linking the objects read back from the files gives the same image as linking the
originals. The object of a program is
the one its executable is linked from, which is proved. What a system linker does with the file
is not modelled, so the one theorem about a system-linked program, for the x64 Linux object of a
program with C calls, assumes what the linker does as the hypothesis `SysLink`. Tests link the objects of three
programs with GNU ld and ld.lld and compare the programs' behaviour with
Millipede's own executables, and they link Millipede code with C objects. C calls a function of
a module compiled for x64 by the function's own code, because every function follows the standard
convention, and the function's object gives that code a second global symbol, `mpc_` followed by
its name. A function gets the symbol when it is not the entry function, has a certified instruction
bound, returns at most two words and reads at entry only word parameters in their argument
registers, and any other function is called only from Millipede code. The link theorem for modules assumes that a C caller enters such a function as the x64 C
ABI asks, with the return address at the stack pointer and a stack below it that fits under
2^47, and its conclusion is the source program's behaviour with each reactor step's
instructions bounded from above. Calls from C into a program
compiled as a whole, calls into C and a driver option that writes relocatable objects are in
[../roadmap.md](../roadmap.md).

## Adding a target

Another target needs a `Target` value and a backend: a selector that gives the block of each Lin
instruction and each function's entry, a proof that each block simulates its Lin instruction, the
counts of the budget check, an assembler with its laws, and linker settings. Once the backend
proves its laws, the shared composition gives the correctness theorem.
