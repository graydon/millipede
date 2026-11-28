# Measurements

This document holds the figures of the system: code size, instruction counts, bounds against
runs, and proof burden.

How they are produced: `scripts/measure.sh` (static: instruction lines of the executable segment
of the ELF, by objdump; dynamic: instructions executed under `qemu-x86_64
-one-insn-per-tb -d exec`), `scripts/proof-burden.sh` (the classifier of `#mp_report`,
Millipede/Meta/Burden.lean), `scripts/census.lean` (safety proofs; usage in its header), and
`scripts/kappa.lean` (checks and searches the `X64.κ` and `A64.κ` weights). The programs measured are the `mpc` instances
(`Examples.registry`, Millipede/Top/Examples.lean), the differential suite's one-case harnesses
(Tests/Differential/) and the cost programs.

## Generated code and instruction counts

The cost models, whose weights design/resources.md explains, are
`X64.κ` word 32, iter 64, loop 16, prim 36, div 46, mem 28, place 5, ref 40, call 15, ext 18,
ite 11, ctor 14, atom 5, let 4, match 0; `A64.κ` word 29, iter 59, loop 13, prim 36, div 37,
mem 27, place 5, ref 39, call 18, ext 19, ite 10, ctor 9, atom 5, let 3, match 0, and `RV64.κ`
has the weights of `A64.κ` except word 27 and div 39. None of them refuses any program of
scripts/kappa.lean (4,608 compilations each: every program, pass configuration and
register-allocation setting).

## Bounds against measured runs

`BOUND_PROGRAMS="exit42 hello sum ticks readcount pooltally revchunks reqspool reqsbump"
scripts/bound-check.sh` runs each registered program on a 40-byte input, x64 natively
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
scripts/step-measure.py (most instructions between two `read`s or two `write`s): the audit's
`upper` (64-byte buffer, on 4 KiB of random lower-case text) and `kvsrv` (Tests/FormatKVSrv.lean,
five `put`s of 32-byte values and five `get`s):

| program | step bound x64 / arm64 | largest step x64 / arm64 | ratio | stack x64 / arm64 | `p.stackBytes` | image's request x64 / arm64 |
|---|---:|---:|---:|---:|---:|---:|
| upper | 88,022 / 83,867 | 5,946 / 4,908 | 15 / 17 | 136 / 160 | 536 | 144 / 160 |
| kvsrv | 110,465 / 102,660 | 9,810 / 7,849 | 11 / 13 | 256 / 304 | 1,192 | 264 / 304 |

The HTTP server of Examples/Httpd, on three pipelined requests of 18 headers each: `p.stackBytes`
2,600 / 2,656 against a stack of 424 / 496 and a request of 456 / 512; step bound 27,228,940,954 /
26,380,569,755 against a largest step of 85,335 / 87,793, in which the
source takes 1,474,266 steps under `X64.κ`.

What separates the bounds from the runs: every loop is charged its full count (`upper`'s write
loop 64 times, run once), a branch its dearer arm, and each
weight is the worst case of its construct over every register-allocation setting, which for a
primitive is two operands read through references with allocation off (32 instructions on x64,
against 4 with both in registers); `upper` runs 1,348 primitives a step.

## Against gcc

`scripts/bench.sh` compares the images `mpc` makes with C versions of the same programs in bench/c, which are freestanding, make raw system calls, and are built by gcc at `-O1` and `-O2` for x64 and arm64 and by clang for rv64, because no riscv64 gcc is installed. The programs are `upper`, `revchunks`, `frame` (sources in bench/mp), `kvsrv` and the HTTP server of Examples/Httpd. Every image gives the same standard output, standard error and exit status on every input of bench/corpus, including the inputs of `kvsrv` and the server that arrive one byte per read.

"Executed" is qemu's instruction count; "code" is Millipede's executable segment (arm64 without its page padding) against the `.text` of the C image; "stack" is the stack size in the ledger of the image against the deepest chain of `-fstack-usage` frames, which clang does not provide. The ratio is against `-O1`. The inputs are 64 KiB of lower-case text for `upper`, 4 KiB for `revchunks`, 3,123 bytes of frames, 256 bytes of requests for `kvsrv`, three pipelined requests of 18 headers each (1,570 bytes) for `httpd`, and nine requests of varied methods and headers (412 bytes) for `httpd-mixed`, which shares its image with `httpd`.

| program, target | executed mp | O1 | O2 | mp / O1 | code mp | O1 | mp / O1 | stack mp | O1 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| upper, x64 | 1,213,276 | 649,594 | 599,983 | 1.87 | 1,008 | 242 | 4.17 | 88 | 24 |
| upper, arm64 | 1,213,260 | 713,079 | 671,194 | 1.70 | 640 | 248 | 2.58 | 112 | 0 |
| upper, rv64 | 1,140,555 | 583,032 | 578,935 | 1.96 | 616 | 216 | 2.85 | 112 | - |
| revchunks, x64 | 70,442 | 22,806 | 21,528 | 3.09 | 711 | 246 | 2.89 | 80 | 16 |
| revchunks, arm64 | 70,698 | 18,965 | 16,397 | 3.73 | 468 | 196 | 2.39 | 96 | 0 |
| revchunks, rv64 | 65,833 | 19,729 | 18,705 | 3.34 | 456 | 168 | 2.71 | 96 | - |
| frame, x64 | 122,790 | 59,759 | 59,742 | 2.05 | 1,344 | 356 | 3.78 | 48 | 40 |
| frame, arm64 | 122,697 | 62,700 | 59,601 | 1.96 | 924 | 344 | 2.69 | 64 | 0 |
| frame, rv64 | 100,834 | 53,400 | 50,289 | 1.89 | 792 | 368 | 2.15 | 64 | - |
| kvsrv, x64 | 33,566 | 3,573 | 3,247 | 9.39 | 11,431 | 1,088 | 10.51 | 208 | 56 |
| kvsrv, arm64 | 35,044 | 3,610 | 3,349 | 9.71 | 7,544 | 1,064 | 7.09 | 256 | 48 |
| kvsrv, rv64 | 33,169 | 3,528 | 2,598 | 9.40 | 6,900 | 908 | 7.60 | 256 | - |
| httpd, x64 | 247,359 | 60,827 | 64,690 | 4.07 | 58,505 | 4,373 | 13.38 | 312 | 320 |
| httpd, arm64 | 231,826 | 68,447 | 66,090 | 3.39 | 41,660 | 4,352 | 9.57 | 384 | 384 |
| httpd, rv64 | 355,626 | 61,949 | 65,838 | 5.74 | 65,052 | 5,720 | 11.37 | 528 | - |
| httpd-mixed, x64 | 93,412 | 32,049 | 30,289 | 2.91 |  |  |  |  |  |
| httpd-mixed, arm64 | 89,469 | 34,119 | 29,638 | 2.62 |  |  |  |  |  |
| httpd-mixed, rv64 | 132,458 | 30,080 | 31,050 | 4.40 |  |  |  |  |  |

`upper` is 1.7 to 1.9 times `gcc -O1` on executed instructions on x64 and arm64, `frame` 2.0 and 2.1 times, `revchunks` and `httpd` 3.1 to 4.1 times, and `kvsrv` 9.4 and 9.7. On rv64 the ratios are 1.9 to 9.4 against clang. Code is 2.4 to 13.4 times larger than gcc's on x64 and arm64 and 2.2 to 11.4 times larger than clang's on rv64. The script also prints hyperfine's wall-clock for the x64 images, which varies between runs and is dominated by process start.

## Register allocation

`compile` tries the preserved register locations first for every value (the `callerFirst` option),
because on the two high-pressure functions `hpLeaf` and `hpCall` of Tests/Differential/Funcs.lean
that order executes fewer instructions than trying the caller-saved ones first.

Compile time (`differential time`: `compile` of the suite's 170 programs for both targets, compiled code, a loaded 8-core host; ±20%): allocation off 5.0–6.6 s, on 5.0–6.6 s; the allocator alone 0.35–0.65 s over the 170 programs. The checker is under 0.1 s.

## Proof burden

**Proof burden** (`scripts/proof-burden.sh`):

| | program | contracts | proofs | burden |
|---|---:|---:|---:|---:|
| `Reqs` (Top/Requests.lean, the module) | 23 | 5 | 2 | 0.30× |
| `pooltally` (Top/Tally.lean) | 32 | 10 | 7 | 0.53× |
| the reviewer's reactor (Tests/Reactor.lean) | 38 | 11 | 8 | 0.50× |
| `Bump` module (`#mp_report`) | 70 | 22 | 84 | 1.51× |
| Lib/ByteBuf.lean | 37 | 16 | 54 | 1.89× |

## Safety proofs (census)

`scripts/census.lean` lists every `mp def` of the registry, `Millipede` and `Tests` with how its
`f.safe` was established. Of 1,170 definitions, 504 have no obligations, 235 are proved
automatically (96 with the analyser), 9 by `mp prove … := by mp_auto`, 11 by other proofs by hand,
and 411 have no safety proof. Of these 411, 285 are functions and harness steps of the differential
suite, compiled with `mp.autoSafe false`, and the others are tests of what the automation leaves
open; none is in `Millipede/`. The differential suite therefore runs the compiler on programs
outside the theorem's premise, which a test of the trusted models allows, since every run
exercises the same models whether or not the program's obligations are proved.

## Core passes
Static instructions of the 170 differential functions (register allocation on; x64 then with slot locations), passes off / on: x64 1,025,629 / 821,993 = 1.248, arm64 606,650 / 491,927 = 1.233; the 23 literal-argument harnesses 1.480 / 1.447 (compile-time evaluation of calls), the 147 input-driven ones 401,185 / 400,149 = 1.003 and 1.001. Executed (qemu): revchunks −3.0 % on x64, sLoop −1.2 %, rPlainSum −0.4 % (arm64 at most −0.1 %); pooltally, reqs*, readcount, seven other input-driven harnesses and the cost programs unchanged.
