# News

This file is human-written and I'll try to keep it terse.

## 2026-12-11: week 4

New development line started from notes from previous line:

  - Fully modular and C-ABI-style from the get-go
  - Code, proofs and docs written with improved style transfer
  - X86-64, Aarch64, RISC-V 64; target-independent code generation
  - Linux, MacOS, Windows

## 2026-12-05: week 3

Descended into LLM stagnation loop. Loss of coherence. Development line terminated.

## 2026-11-29: week 2

Modularization:
  - Compiler split into Lean modules.
  - User Millipede code also split into separately compiled Lean modules.
  - Split "frontend" Lean code that elaborates/proves each embedded user program off
    from fixed, reusable compiler backend that is compiled once.
  - Soundness theorem preserved when splitting whole program into into modules.
  - Compositional theorem (WIP): linking separately-compiled modules maintains soundness.

Optimization:
  - Inlining, constant folding, DCE, strength reduction, logic & peephole opts.
  - Benchmarking against gcc -O1 codesize target, currently 2-13x larger.
  - New examples: stdio HTTP server, UTF-8 library.
  - Significant speedups in compile times and proof speeds.

Surface language improvements:
  - Char literals, constants, ranges, literal matches, shrink-only mutable cursors.
  - Size type made 32/64-bit-agnostic with both cases handled in portable code.
  - Externs and cost contracts for kernel and C functions.
  - Improved borrow checking, cost contracts, IFC.

Backend improvements:
  - RISC-V 64 backend; ISA models for RISC-V 32, Thumb, i386, m68k.
  - MacOS/MachO/libSystem and Windows/PE/kernel32.
  - C ABI on Linux, WIP elsewhere.

## 2026-11-21: week 1

Initial spike: 
  - Basic language-embedding model proof of concept.
  - Surface language with linearity, simple MVS-style borrows, cost models, IFC,
    contracts, finite execution and memory, etc.
  - Instruction selection for x64 and arm64.
  - Syscall and object file support for linux/ELF.
  - Register allocation through translation validation.
  - First whole-program compiler soundness theorem: compiler preserves trace
    semantics of source, fault freedom and bounded execution.
