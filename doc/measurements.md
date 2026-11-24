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
mem 27, place 5, ref 39, call 18, ext 19, ite 10, ctor 9, atom 5, let 3, match 0. Neither refuses
any program of scripts/kappa.lean (4,536 compilations each: every program, pass configuration and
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

The audit's programs and two of the registry's, written in C (`gcc -O2 -nostdlib -static -s`,
arm64, a direct `svc` loop), on this host. The outputs
are identical. Code is the executable segment without its trailing zeros; for gcc it is `.text`.
Executed instructions are qemu's count. "S6 step 3" adds data-region
addressing, x64 immediates and identity operations as moves (phase-4b-regalloc.md, S5, S6).

| program, input | file x64 / arm64 / gcc | code x64 / arm64 / gcc | executed x64 / arm64 / gcc |
|---|---:|---:|---:|
| upper, 64 KiB, audit | 8,192 / 131,072 / 1,184 | 2,831 / 1,688 / 244 | 4,390,771 / 3,521,845 / 626,305 |
| upper, S6 step 3 | 8,192 / 131,072 | 1,869 / 1,128 | 2,810,704 (4.5×) / 2,203,432 (3.5×) |
| upper with a 64 KiB buffer, audit | 8,192 / 131,072 / 1,184 | 2,889 / 1,792 / 244 | 4,374,438 / 3,577,245 / 596,638 |
| revchunks, 4 KiB, audit | 8,192 / 131,072 / 1,096 | 2,775 / 1,600 / 156 | 334,027 / 278,685 / 21,262 |
| revchunks, S6 step 3 | 8,192 / 131,072 | 1,549 / 904 | 171,094 (8.0×) / 141,911 (6.7×) |
| upper, shared copies, silent jumps, `r15` base | 8,192 / 131,072 | 1,489 / 1,008 | 2,005,114 (3.2×) / 1,642,028 (2.6×) |
| revchunks, the same | 8,192 / 131,072 | 1,142 / 848 | 113,724 (5.3×) / 119,125 (5.6×) |
| upper, branches on comparisons | 8,192 / 131,072 | 1,298 / 940 | 1,069,926 (1.7×) / 1,179,966 (1.9×) |
| revchunks, the same | 8,192 / 131,072 | 1,061 / 816 | 99,640 (4.7×) / 113,235 (5.3×) |
| kvsrv, 244 bytes, audit | 61,440 / 131,072 / 2,040 | 53,610 / 31,376 / 1,032 | 98,662 / 79,850 / 2,494 |
| kvsrv, S6 step 3 | 36,864 / 131,072 | 29,607 / 16,548 | 52,231 (21×) / 45,828 (18×) |
| frame, 3,000 bytes, audit | 16,384 / 196,608 / 2,176 | 6,562 / 3,768 / 296 | 955,580 / 767,968 / 56,603 |

A data load or store is one instruction on x64 (`[r15 + a + off]`, with `r15` set at each entry)
and one or two on arm64 (`[x29, a]`, or `add x16, a, #off; [x29, x16]`); x64 stores immediates and
uses 32-bit ALU immediates directly; `bor x, x, 0` and `mul i, i, 1` select to no code. arm64
files are at least 128 KiB because the loader model lays out 64 KiB pages.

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
