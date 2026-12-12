# Millipede

## LLM notice

Most of this repo is written by an LLM. If this offends, close the tab and move on.

This readme is written by a human.

## News

Updated 2026-12-11: See [NEWS.md](NEWS.md) for human-written summary of changes. Development is restarting.

## Overview

This is an experiment in trying to answer the question "what should programming languages look like in the LLM era?" Meaning: a time when LLMs are the target program-writing audience, and also the threat model, and also the language implementers. 

Some characteristics:

- Low level, imperative, linear typed with MVS-ish simplified borrows, no panic or UB
- Lots of extra fiddly typing disciplines
    - Finite time & space bounds, no heap
    - Interface/implementation split, with contracts and specs
    - Typestates, session types, unit checking, information flow control, etc. etc.
- Implemented as a deep embedded DSL in Lean 4
    - Each definition elaborated to a Core term
    - Also a Lean function partially evaluated from Core term's denotation and auto-proved equal to it
    - Lean code and proof machinery (vcgen, grind, etc.) used for correctness properties of either object
    - Lean used for anything higher order or polymorphic
    - Core term used for the algorithmic, monomorphic inner programs
    - Proofs about space, time, linearity etc. use Core term
    - Core term compiled independently of normal Lean compilation path
- Verified compilation through a sequence of lowerings with memory refinement and forward simulation proofs relating each layer's semantics. The compiler is written as a Lean function from Core terms to loadable OS object-file bytes: no LLVM or host toolchains are involved.

## Why is any of this good

- Embedding _in_ Lean gets us lots of nice stuff for very cheap
  - Comparatively tiny implementation, Lean 4 is _built_ for extension and eDSL-writing
  - The eDSL inherits Lean's top tier metaprogramming, modularity and general higher-order-programming facilities
  - The eDSL also inherits Lean's top tier correctness-specification and proof facilities, including excellent automation
  - Enables lots of correctness proofs inside the implementation too (eg. the compilation path!)

- Separating out the code representation and giving it a separate compilation path means we can write programs _unlike_ Lean:
  - Explicit in-place mutation, linearity and resource usage, not just optimistic FBIP/CoW stuff with ubiquitous hidden allocations
  - Simple loadable C-ABI objects, not tied to or interacting with the Lean runtime in any way
  - Direct and verified-correct compialtion path (given assumptions & caveats), not using LLVM or any of Lean's pre-LLVM codegen transformations

If you take nothing else from this experiment, I strongly recommend structuring future PLs in this _target design_ space using this _organization_, and specifically Lean 4 as the substrate.

## Ignorance caveat

**I cannot say with high confidence how close to reality any of the above characteristics are.**

This repo wasn't just written by an LLM to save time, but also because I literally couldn't have written it myself. Most of the theorems much less proofs are over my head. I'm trying to understand what is here, and part of this exploration is the question of how to relate to work I'm _guiding_ while not fully understanding what it's doing. I expect this phenomenon to get worse.

I did do the following with the LLM:
  - Asked for, and discussed the implementation of, all of the above characteristics.
  - Had it do random differential testing between several pairs:
    - Core term translations and the Lean functions.
    - Executions and the computed cost models.
    - The machine environment model and qemu emulator / host machine states.
  - Had it do mutation testing at each stage of the lowering.
  - Had it do rounds of skeptical self-review and criticism about proof style, content, vacuity and triviality, etc. from the perspective of a person who believes LLMs only produce useless lies.
  - Read a decent portion of the output for a couple days to convince myself it wasn't all lies.

I know all this has the distinct smell of writing "don't make mistakes" in the prompt, and for that I apologize. It is truly unclear to me how to do QA on something I substantially don't understand. I am trying my best.

I am not providing this as a suggestion for anyone to rush out and use (it's slow and generates bad code) or even necessarily spend any of their precious time on earth trying to review for correctness. I will keep doing that part myself. I offer it more as a sketch, perhaps a provocation to other PL people who know this landscape better than me to try something similar but better, and mainly just a concrete answer to a question I keep getting asked.

## Navigation

### Implementation

- Language reference: [doc/REFERENCE.md](doc/REFERENCE.md)
- Proof tour: [doc/PROOFS.md](doc/PROOFS.md)
- Status of work and claims: [doc/status.md](doc/status.md)
- Phase structure of compiler: [doc/PHASES.md](doc/PHASES.md)

Note: The language is mostly meaningful in terms of its restrictions and missing features; there's nothing exciting about it from an expressivity perspective. I wouldn't bother reading it unless you're morbidly curious, it reads mostly like Lean do-notation with some Rust-isms thrown in. Humans aren't the target audience for writing Millipede programs anyways.

If you're just wondering what it looks like, here's a snippet from the library:

```lean
mp def digit (c : &mut Cursor UInt8) ensures result ≤ 10 : UInt64 := do
  if c.len == 0 then return 10
  let d := c.peek
  if d < 48 || d > 57 then return 10
  c.advance 1
  (d - 48).toUInt64
```

There should really be nothing surprising in the language.

## Prior art

Tons. There's really nothing new here besides:

  - LLM attackers increasing the urgency of adopting more rigorous techniques.
  - LLM programmers reducing the cost of adopting those techniques, including proof-writing.
  - LLM compiler-writers reducing the cost of proving the compilers themselves correct.

When costs change, it can change which techniques make sense.

## License

MIT (if this still matters?)

## Cost and complexity

So far about USD $200 has been spent on the Anthropic platform (a month of "ultra" time). Initially fable 5.2, later opus 5.5.

Models were initially driving lean on a macbook air M4, later a dual xeon workstation with more RAM and cores.

Human supervision / intervention time is about 6 hours a week. Mostly I just check in at the beginning and end of each day.

The codebase currently weighs in at roughly:
  - 60kloc of Lean
    - 2000-ish definitions
    - 2000-ish theorems
  - 15kloc of comments
  - 6kloc of tests
