# Measurements

This document holds the figures of the system: code size, instruction counts, bounds against
runs, and proof burden.

How they are produced: `scripts/measure/measure.sh` (static: instruction lines of the executable segment
of the ELF, by objdump; dynamic: instructions executed under `qemu-x86_64
-one-insn-per-tb -d exec`) and `scripts/agent/census.lean` (safety proofs; usage in its header). The programs measured are the `mpc` instances
(`Examples.registry`, Examples/Top/Examples.lean), the differential suite's one-case harnesses
(Tests/Differential/) and the cost programs.

## Generated code and instruction counts

The cost models, whose weights design/resources.md explains, are
`X64.costModel` word 32, iter 64, loop 16, prim 36, div 46, mem 28, place 5, ref 40, call 15, ext 18,
ite 11, ctor 14, atom 5, let 4, match 0. 

## Bounds against measured runs

`BOUND_PROGRAMS="exit42 hello sum ticks readcount pooltally revchunks reqspool reqsbump"
scripts/check/bound-check.sh` runs each registered program on a 40-byte input, x64 natively:
the step bound `p.stepCost` against the largest step (the most
instructions between the last events of two consecutive reactor steps), and the deepest stack
against `p.stackBytes` and the image's request (`PT_GNU_STACK`). The compiler's stack bound is
`p.stackOwn`, which is looser than `p.stackBytes`, the bound of frames alone, because it also
covers every activation's data block, which holds the values that a separate data region used to
hold, and the stack columns of these tables await a run against it.

| program | step bound x64 | largest step x64 | ratio | stack x64 | `p.stackBytes` ratio | image's request x64 | ratio |
|---|---:|---:|---:|---:|---:|---:|---:|
| ticks | 132 | 29 | 4.6 | 16 | 10 | 24 | 1.5 |
| readcount | 132 | 41 | 3.2 | 48 | 3.3 | 56 | 1.2 |
| pooltally | 6,119 | 462 | 13 | 208 | 3.9 | 216 | 1.0 |
| revchunks | 10,060 | 389 | 26 | 112 | 4.9 | 120 | 1.1 |
| reqspool | 17,320 | 819 | 21 | 200 | 4.2 | 208 | 1.0 |
| reqsbump | 4,307 | 418 | 10 | 160 | 4.1 | 168 | 1.1 |

`exit42`, `hello` and `sum` finish in `init` (bounds 27, 49, 2,265 against 5, 18, 194 on x64).
scripts/measure/step-measure.py (most instructions between two `read`s or two `write`s): the audit's
`upper` (64-byte buffer, on 4 KiB of random lower-case text) and `kvsrv` (Tests/FormatKVSrv.lean,
five `put`s of 32-byte values and five `get`s):

| program | step bound x64 | largest step x64 | ratio | stack x64 | `p.stackBytes` | image's request x64 |
|---|---:|---:|---:|---:|---:|---:|
| upper | 88,022 | 5,946 | 15 | 136 | 536 | 144 |
| kvsrv | 110,465 | 9,810 | 11 | 256 | 1,192 | 264 |

The HTTP server of Examples/Httpd, on three pipelined requests of 18 headers each: `p.stackBytes`
2,600 against a stack of 424 and a request of 456; step bound 27,228,940,954 against a largest step of 85,335, in which the
source takes 1,474,266 steps under `X64.costModel`.

What separates the bounds from the runs: every loop is charged its full count (`upper`'s write
loop 64 times, run once), a branch its dearer arm, and each
weight is the worst case of its construct over every register-allocation setting, which for a
primitive is two operands read through references with allocation off (32 instructions on x64,
against 4 with both in registers); `upper` runs 1,348 primitives a step.

## Against gcc

`scripts/measure/bench.sh` compares the x64 images that the module compiler makes with C versions of the same programs in bench/c, which are freestanding, make raw system calls, and are built by gcc at `-O1` and `-O2`. The programs are `upper`, `revchunks`, `frame` and `kvsrv` (sources in bench/mp, each compiled as one module by `mpc --build`) and the HTTP server of Examples/Httpd, whose modules are compiled by `Mod.build` and linked by Tests/EmitModHttpd.lean. Every image gives the same standard output, standard error and exit status on every input of bench/corpus, including the inputs of `kvsrv` and the server that arrive one byte per read.

"Executed" is the instruction count of qemu, and "code" is the executable segment of the Millipede image against the `.text` of the C image. The ratio is against `-O1`. The inputs are 64 KiB of lower-case text for `upper`, 4 KiB for `revchunks`, 3,123 bytes of frames, 256 bytes of requests for `kvsrv`, three pipelined requests of 18 headers each (1,570 bytes) for `httpd-pipelined`, and nine requests of varied methods and headers (412 bytes) for `httpd-mixed`, which shares its image with `httpd-pipelined`.

| program | executed mp | O1 | O2 | mp / O1 | code mp | O1 | mp / O1 |
|---|---:|---:|---:|---:|---:|---:|---:|
| upper | 1,167,205 | 649,594 | 599,983 | 1.80 | 753 | 242 | 3.11 |
| revchunks | 65,075 | 22,806 | 21,528 | 2.85 | 445 | 246 | 1.81 |
| frame | 182,961 | 59,759 | 59,742 | 3.06 | 1,159 | 356 | 3.26 |
| kvsrv | 32,213 | 3,573 | 3,247 | 9.02 | 8,433 | 1,088 | 7.75 |
| httpd-pipelined | 282,870 | 60,827 | 64,690 | 4.65 | 33,546 | 4,373 | 7.67 |
| httpd-mixed | 105,554 | 32,049 | 30,289 | 3.29 | 33,546 | 4,373 | 7.67 |

The instruction count is 1.8 to 9.0 times that of `gcc -O1` and the code is 1.8 to 7.8 times larger. The worst program, `kvsrv`, spends its hottest loop in a function that reads eight bytes of a slice into a word, from either end. Each iteration tests the loop bound and then the slice bound, tests the direction flag again although it never changes, builds the address in one of two arms, adds the byte into a register other than the accumulator's and copies the sum back, and ends with a `jmp` to the test at the top. The function stores its result into a field of its frame and reloads it before returning.

## Register allocation

The allocator tries the caller-saved register locations first for a value live across no call
and the preserved ones first for every other value, because a function saves and restores each
preserved register it writes.

Compile time (`differential time`: `compile` of the suite's 170 programs for both targets, compiled code, a loaded 8-core host; ±20%): 5.0–6.6 s, of which the allocator takes 0.35–0.65 s over the 170 programs. The checker is under 0.1 s.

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
Static instructions of the 170 differential functions (register allocation on; x64 then with slot locations), passes off / on: x64 1,025,629 / 821,993 = 1.248; the 23 literal-argument harnesses 1.480 / 1.447 (compile-time evaluation of calls), the 147 input-driven ones 401,185 / 400,149 = 1.003 and 1.001. Executed (qemu): revchunks −3.0 % on x64, sLoop −1.2 %, rPlainSum −0.4 %; pooltally, reqs*, readcount, seven other input-driven harnesses and the cost programs unchanged.
