# Roadmap

This document lists the work that comes next, each part with the test that ends it. Every part
also ends with `scripts/check.sh` passing and `#audit` clean. What is built is recorded in
[status.md](status.md), and what is unproved or refused in [open-claims.md](open-claims.md).

## Open statements

The soundness of the x64 Windows target and the HTTP server's bound on steps per byte moved are
stated and not proved. [open-claims.md](open-claims.md) lists what each one needs.

## Optimisation

Optimisations keep the correctness theorem unchanged, and each can be turned off so that the
differential tests compare optimised and unoptimised binaries. The following remain:

- keeping slice headers, byte temporaries and the binders of borrows out of memory;
- on arm64, an access to a field without a separate addition of its offset;
- bit-field instructions for fields smaller than a word;
- constant propagation and check elimination driven by the analyser, which wait until the
  analyser's loop condition can be decided.

## The world

Programs reach the operating system through more than three system calls. This needs externs in
the C calling convention, imports, exports, a driver option that writes relocatable objects, and
platform bindings with the portable layer of [design/world.md](design/world.md).

The exit test is one program, a bounded line filter with a specification, that runs from the
same source on x64 Linux, arm64 Linux, arm64 macOS and x64 Windows. A second test is a
crash-recovery invariant proved for a small log.

## Formats and servers

The step bounds of generated format code hold under `CostModel.ones` and are to be carried to
every cost model. The key-value server's refinement is to be stated through the theorem proved
once for servers over generated formats, which gives the point server's trace.

## Global types and relational proofs

Global types, their projection onto local machines, and the composition theorem over a model of
pipes come next, as in [design/protocols.md](design/protocols.md) (Global types), together with
product programs for proofs about two runs.

The exit test is a program of two or three separate processes. Each is compiled from its own
source and proved to refine its projection, and their composition is proved to follow the global
type. A second test is one noninterference proof by product program for a function that the
checker rejects.

## Risks and open questions

The following risks remain:

- Vendors underspecify loaders and system calls. The models therefore cover the narrowest shape
  that works, the world models stay weak, and tests include negative cases.
- Kernel evaluation of `decide` on large terms can be slow, and `native_decide` is not allowed
  anywhere in the library.
- `vcgen` may not yet handle several mutable parameters, oracle state and loop counters together
  well enough.

The following questions are open:

- how global types express recursion and choices that depend on data while projection stays
  useful, and what conditions make asynchronous projection sound;
- how receptiveness and bounded response are stated so that refinements of reactors compose,
  with interface automata as the reference point;
- how expressive format descriptions must be for real protocols before derived code stops being
  competitive with hand-written parsers;
- how amortised bounds and statements that are stable under the environment's changes are
  phrased in `Std.WP`;
- whether `inline` definitions with block parameters are expanded on the surface syntax, which
  is simpler, or on terms, which needs one reusable lemma per definition.
