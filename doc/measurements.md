# Measurements

This document holds the figures of the system: code size, instruction counts, bounds against
runs, and proof burden.

How they are produced: `scripts/measure/measure.sh` (static: instruction lines of the executable segment
of the ELF, by objdump; dynamic: instructions executed under `qemu-x86_64
-one-insn-per-tb -d exec`), `scripts/measure/proof-burden.sh` (the classifier of `#mp_report`,
Millipede/Meta/Burden.lean), `scripts/agent/census.lean` (safety proofs; usage in its header), and
`scripts/agent/kappa.lean` (checks and searches the `X64.costModel` and `A64.costModel` weights). The programs measured are the `mpc` instances
(`Examples.registry`, Millipede/Top/Examples.lean), the differential suite's one-case harnesses
(Tests/Differential/) and the cost programs.

## Generated code and instruction counts

The cost models, whose weights design/resources.md explains, are
`X64.costModel` word 32, iter 64, loop 16, prim 36, div 46, mem 28, place 5, ref 40, call 15, ext 18,
ite 11, ctor 14, atom 5, let 4, match 0; `A64.costModel` word 29, iter 59, loop 13, prim 36, div 37,
mem 27, place 5, ref 39, call 18, ext 19, ite 10, ctor 9, atom 5, let 3, match 0, and `RV64.costModel`
has the weights of `A64.costModel` except word 27 and div 39. None of them refuses any program of
scripts/agent/kappa.lean (4,608 compilations each: every program, pass configuration and
register-allocation setting).

## Bounds against measured runs

`BOUND_PROGRAMS="exit42 hello sum ticks readcount pooltally revchunks reqspool reqsbump"
scripts/check/bound-check.sh` runs each registered program on a 40-byte input, x64 natively
and arm64 under qemu: the step bound `p.stepCost` (per target) against the largest step (the most
instructions between the last events of two consecutive reactor steps), and the deepest stack
against `p.stackBytes` and the image's request (`PT_GNU_STACK`).

| program | step bound x64 / arm64 | largest step x64 / arm64 | ratio | stack x64 / arm64 | `p.stackBytes` ratio | image's request x64 / arm64 | ratio |
|---|---:|---:|---:|---:|---:|---:|---:|
| ticks | 132 / 127 | 29 / 33 | 4.6 / 3.8 | 16 / 32 | 10 / 5.0 | 24 / 32 | 1.5 / 1.0 |
| readcount | 132 / 127 | 41 / 34 | 3.2 / 3.7 | 48 / 64 | 3.3 / 2.5 | 56 / 64 | 1.2 / 1.0 |
| pooltally | 6,119 / 5,747 | 462 / 501 | 13 / 11 | 208 / 256 | 3.9 / 3.3 | 216 / 256 | 1.0 / 1.0 |
| revchunks | 10,060 / 9,365 | 389 / 442 | 26 / 21 | 112 / 144 | 4.9 / 3.9 | 120 / 144 | 1.1 / 1.0 |
| reqspool | 17,320 / 16,200 | 819 / 978 | 21 / 17 | 200 / 240 | 4.2 / 3.6 | 208 / 240 | 1.0 / 1.0 |
| reqsbump | 4,307 / 3,985 | 418 / 544 | 10 / 7.3 | 160 / 192 | 4.1 / 3.5 | 168 / 192 | 1.1 / 1.0 |

`exit42`, `hello` and `sum` finish in `init` (bounds 27, 49, 2,265 against 5, 18, 194 on x64).
scripts/measure/step-measure.py (most instructions between two `read`s or two `write`s): the audit's
`upper` (64-byte buffer, on 4 KiB of random lower-case text) and `kvsrv` (Tests/FormatKVSrv.lean,
five `put`s of 32-byte values and five `get`s):

| program | step bound x64 / arm64 | largest step x64 / arm64 | ratio | stack x64 / arm64 | `p.stackBytes` | image's request x64 / arm64 |
|---|---:|---:|---:|---:|---:|---:|
| upper | 88,022 / 83,867 | 5,946 / 4,908 | 15 / 17 | 136 / 160 | 536 | 144 / 160 |
| kvsrv | 110,465 / 102,660 | 9,810 / 7,849 | 11 / 13 | 256 / 304 | 1,192 | 264 / 304 |

The HTTP server of Examples/Httpd, on three pipelined requests of 18 headers each: `p.stackBytes`
2,600 / 2,656 against a stack of 424 / 496 and a request of 456 / 512; step bound 27,228,940,954 /
26,380,569,755 against a largest step of 85,335 / 87,793, in which the
source takes 1,474,266 steps under `X64.costModel`.

What separates the bounds from the runs: every loop is charged its full count (`upper`'s write
loop 64 times, run once), a branch its dearer arm, and each
weight is the worst case of its construct over every register-allocation setting, which for a
primitive is two operands read through references with allocation off (32 instructions on x64,
against 4 with both in registers); `upper` runs 1,348 primitives a step.

## Against gcc

`scripts/measure/bench.sh` compares the images `mpc` makes with C versions of the same programs in bench/c, which are freestanding, make raw system calls, and are built by gcc at `-O1` and `-O2` for x64 and arm64 and by clang for rv64, because no riscv64 gcc is installed. The programs are `upper`, `revchunks`, `frame` (sources in bench/mp), `kvsrv` and the HTTP server of Examples/Httpd. Every image gives the same standard output, standard error and exit status on every input of bench/corpus, including the inputs of `kvsrv` and the server that arrive one byte per read.

"Executed" is qemu's instruction count; "code" is Millipede's executable segment (arm64 without its page padding) against the `.text` of the C image; "stack" is the stack size in the ledger of the image against the deepest chain of `-fstack-usage` frames, which clang does not provide. The ratio is against `-O1`. The inputs are 64 KiB of lower-case text for `upper`, 4 KiB for `revchunks`, 3,123 bytes of frames, 256 bytes of requests for `kvsrv`, three pipelined requests of 18 headers each (1,570 bytes) for `httpd`, and nine requests of varied methods and headers (412 bytes) for `httpd-mixed`, which shares its image with `httpd`.

| program, target | executed mp | O1 | O2 | mp / O1 | code mp | O1 | mp / O1 | stack mp | O1 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| upper, x64 | 1,136,474 | 649,594 | 599,983 | 1.75 | 919 | 242 | 3.80 | 128 | 24 |
| upper, arm64 | 1,012,095 | 713,079 | 671,194 | 1.42 | 564 | 248 | 2.27 | 128 | 0 |
| upper, rv64 | 939,390 | 583,032 | 578,935 | 1.61 | 540 | 216 | 2.50 | 128 | - |
| revchunks, x64 | 61,992 | 22,806 | 21,528 | 2.72 | 577 | 246 | 2.35 | 112 | 16 |
| revchunks, arm64 | 50,729 | 18,965 | 16,397 | 2.67 | 360 | 196 | 1.84 | 128 | 0 |
| revchunks, rv64 | 45,864 | 19,729 | 18,705 | 2.32 | 348 | 168 | 2.07 | 128 | - |
| frame, x64 | 122,585 | 59,759 | 59,742 | 2.05 | 1,334 | 356 | 3.75 | 56 | 40 |
| frame, arm64 | 122,699 | 62,700 | 59,601 | 1.96 | 932 | 344 | 2.71 | 64 | 0 |
| frame, rv64 | 100,836 | 53,400 | 50,289 | 1.89 | 800 | 368 | 2.17 | 64 | - |
| kvsrv, x64 | 28,805 | 3,573 | 3,247 | 8.06 | 9,527 | 1,088 | 8.76 | 288 | 56 |
| kvsrv, arm64 | 26,771 | 3,610 | 3,349 | 7.42 | 6,300 | 1,064 | 5.92 | 320 | 48 |
| kvsrv, rv64 | 25,139 | 3,528 | 2,598 | 7.13 | 5,728 | 908 | 6.31 | 320 | - |
| httpd, x64 | 218,707 | 60,827 | 64,690 | 3.60 | 41,246 | 4,373 | 9.43 | 528 | 320 |
| httpd, arm64 | 192,602 | 68,447 | 66,090 | 2.81 | 31,016 | 4,352 | 7.13 | 576 | 384 |
| httpd, rv64 | 194,931 | 61,949 | 65,838 | 3.15 | 55,320 | 5,720 | 9.67 | 576 | - |
| httpd-mixed, x64 | 81,854 | 32,049 | 30,289 | 2.55 |  |  |  |  |  |
| httpd-mixed, arm64 | 72,566 | 34,119 | 29,638 | 2.13 |  |  |  |  |  |
| httpd-mixed, rv64 | 76,502 | 30,080 | 31,050 | 2.54 |  |  |  |  |  |

`upper` is 1.4 to 1.8 times `gcc -O1` on executed instructions on x64 and arm64, `frame` 2.0 and 2.1 times, `revchunks` 2.7 times, `httpd` 2.8 to 3.6 times, and `kvsrv` 7.4 and 8.1. On rv64 the ratios are 1.6 to 7.1 against clang. Code is 1.8 to 9.4 times larger than gcc's on x64 and arm64 and 2.1 to 9.7 times larger than clang's on rv64. A call passes an owned one-word scalar argument that its callee never addresses as an argument word, and the callee keeps it in a frame slot. A reference argument of one address is passed the same way, as its address, while the call's argument words, counting the address of the callee's region, stay within the six that the standard conventions pass in registers. Passing references of at most four words this way takes 4.2 % (x64) to 15.1 % (rv64) off `revchunks`. Passing larger ones too takes 5.0 % (arm64) and 5.3 % (rv64) off `upper`, whose loops read a 64 KiB buffer through such a reference, 2.0 % to 2.2 % off `kvsrv` and 1.3 % to 2.8 % off `httpd` and `httpd-mixed` on arm64 and rv64, and adds 1.3 % to x64 `httpd`. Each parameter takes at least one frame slot, which holds the address of a referent, while the referent's bytes in the callee's region stay reserved, so the stack of `kvsrv` is 48 to 64 bytes larger than with large referents in memory, that of `httpd` 16 to 64 bytes and that of x64 `upper` 8 bytes. On arm64 and rv64 a function that makes no call keeps its return address in a register, `x30` or `ra`, which takes 1.9 % (arm64) and 2.1 % (rv64) off `kvsrv`'s count. The script also prints hyperfine's wall-clock for the x64 images, which varies between runs and is dominated by process start.

Calls follow the standard C calling convention, and the table below gives the counts of the same images under the caller-saves convention of `mpc --no-abi`, on the same inputs and with the same output. Word parameters arrive in the C argument registers, `rdi rsi rdx rcx r8 r9` on x64, `x0` to `x5` on arm64 and `a0` to `a5` on RV64. A leaf function that keeps every location in a register and writes no preserved register moves no stack pointer. An x64 frame is rounded by one word when needed so that `rsp` is a multiple of 16 at every call, which changes only the size that the entry subtracts from `rsp`. A parameter copied at its function's entry into a frame slot takes one move, such as `mov %rdi, off(%rsp)` on x64. The standard convention executes fewer instructions on every program and target but `frame`, 3 more on each target, and x64 `httpd`, 0.05 % more.

| program | x64 | x64 `--no-abi` | arm64 | arm64 `--no-abi` | rv64 | rv64 `--no-abi` |
|---|---:|---:|---:|---:|---:|---:|
| upper | 1,136,474 | 1,143,643 | 1,012,095 | 1,085,824 | 939,390 | 1,013,119 |
| revchunks | 61,992 | 64,553 | 50,729 | 54,570 | 45,864 | 49,705 |
| frame | 122,585 | 122,582 | 122,699 | 122,696 | 100,836 | 100,833 |
| kvsrv | 28,805 | 30,123 | 26,771 | 31,610 | 25,139 | 29,868 |
| httpd | 218,707 | 218,609 | 192,602 | 202,746 | 194,931 | 204,043 |
| httpd-mixed | 81,854 | 84,778 | 72,566 | 81,442 | 76,502 | 84,955 |

A compiled function takes its region base as a hidden argument word, which the caller computes with one `lea` before the call, and C calls a module function through an entry stub of two instructions that loads the data region's address. Keeping the base in the reserved register `r15` instead would cost one more instruction at each call, an `add` before and a `sub` after in place of the `lea`, and would save the callee's copy of the base out of its argument register, plus the save and restore of a preserved register when the copy goes to one. Counted on the runs of the table above, with a callee's copy taken to be its first move out of the register that the caller's last instruction before the `call` writes, the change lies between −2,048 and 0 instructions for `upper`, +256 for `revchunks`, 0 for `frame`, −120 and +334 for `kvsrv` and −55 and +357 for `httpd`, at most 1.2 % of any count, so the base stays an argument word.

The C argument registers include registers that other instructions destroy: x64 `rcx` holds a shift's count and `syscall` overwrites it, and arm64 `x0` to `x2` and RV64 `a0` to `a2` carry system-call arguments. A parameter in one of them that is live across such an instruction is copied at its function's entry. Against argument registers that avoid them, x64 `kvsrv` runs 1.3% more instructions, where its fourth parameter is copied out of `rcx`, RV64 `httpd` 1.2% more and every other program at most 0.8% more. The default x64 `upper` runs 0.2% more, because a value its loop keeps across a system call no longer fits a caller-saved register. A function with a loop in which more values are live than there are register locations copies, at its entry, as many of the parameters live in the loop as are too many, those with the fewest uses weighted by loop depth, so that the allocator can keep these copies in frame slots and the loop's temporaries in registers. Without these copies x64 `httpd` runs 14.5% more instructions, because the parameters of its request-parsing loop fill the argument registers for the whole loop.

## Register allocation

`compile` tries the preserved register locations first for every value (the `callerFirst` option),
because on the two high-pressure functions `hpLeaf` and `hpCall` of Tests/Differential/Funcs.lean
that order executes fewer instructions than trying the caller-saved ones first.

Compile time (`differential time`: `compile` of the suite's 170 programs for both targets, compiled code, a loaded 8-core host; ±20%): 5.0–6.6 s, of which the allocator takes 0.35–0.65 s over the 170 programs. The checker is under 0.1 s.

## Proof burden

**Proof burden** (`scripts/measure/proof-burden.sh`):

| | program | contracts | proofs | burden |
|---|---:|---:|---:|---:|
| `Reqs` (Top/Requests.lean, the module) | 23 | 5 | 2 | 0.30× |
| `pooltally` (Top/Tally.lean) | 32 | 10 | 7 | 0.53× |
| the reviewer's reactor (Tests/Reactor.lean) | 38 | 11 | 8 | 0.50× |
| `Bump` module (`#mp_report`) | 70 | 22 | 84 | 1.51× |
| Lib/ByteBuf.lean | 37 | 16 | 54 | 1.89× |

## Safety proofs (census)

`scripts/agent/census.lean` lists every `mp def` of the registry, `Millipede` and `Tests` with how its
`f.safe` was established. Of 1,170 definitions, 504 have no obligations, 235 are proved
automatically (96 with the analyser), 9 by `mp prove … := by mp_auto`, 11 by other proofs by hand,
and 411 have no safety proof. Of these 411, 285 are functions and harness steps of the differential
suite, compiled with `mp.autoSafe false`, and the others are tests of what the automation leaves
open; none is in `Millipede/`. The differential suite therefore runs the compiler on programs
outside the theorem's premise, which a test of the trusted models allows, since every run
exercises the same models whether or not the program's obligations are proved.

## Core passes
Static instructions of the 170 differential functions (register allocation on; x64 then with slot locations), passes off / on: x64 1,025,629 / 821,993 = 1.248, arm64 606,650 / 491,927 = 1.233; the 23 literal-argument harnesses 1.480 / 1.447 (compile-time evaluation of calls), the 147 input-driven ones 401,185 / 400,149 = 1.003 and 1.001. Executed (qemu): revchunks −3.0 % on x64, sLoop −1.2 %, rPlainSum −0.4 % (arm64 at most −0.1 %); pooltally, reqs*, readcount, seven other input-driven harnesses and the cost programs unchanged.
