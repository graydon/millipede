# The earlier comparison against gcc

The section "Against gcc" of doc/measurements.md before `scripts/bench.sh` replaced it, kept as it stood. Its figures are of earlier compiler versions, on arm64 and x64 only, and its C programs are not in the tree.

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

