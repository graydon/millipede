# The optimiser's passes

These notes record the choices and measurements of the passes over Lin that `Backend.passes`
lists. The plan they follow is `doc/agents/OPT_PLAN.md`.

## Strength reduction of loop addresses

- `Strength.reduceCode` finds a loop from a `jmp` back to a label whose only entry is falling into
  that label and which calls nothing. Its basic induction slots are the slots it writes only by
  `i := i + c`. An address `u := i * k; t := base + u`, or `t := base + i` for bytes, whose base
  the loop does not write and whose slot `t` is read only after it in the same block, is computed
  once before the label, stepped by `c * k` before each step of `i`, and its multiply and add in
  the loop become `tick 0`, which selects to nothing. In the loop a multiply and an add become one
  add; before each entry to the loop one or two instructions are added, so a run is longer by at
  most two instructions for each entry to a loop and never longer otherwise.
- The pass is validated, not proved. `Strength.check` lines the new code up with the old by
  `unpad`, which pads the old code with `tick 0` where an instruction was inserted, and
  `padded_keeps` proves that padding keeps what a function returns. It then compares the padded
  code with the new index by index under a dataflow: the slots whose words may differ, and facts
  `dst = base + (idx + add) * scale` of each run. A dropped instruction's slot agrees again when a
  fact of the new run gives it the word the old run computes.
- Trust: `Strength.check_sound` proves that whatever the checker accepts returns what the function
  returns, so the pass runs, on targets whose `RegConv.indexedAddressing` is false. That is RISC-V:
  x86-64 and AArch64 read `base + index * size` within the load, where the pass would replace
  one indexed load by a load and an add in the loop. `Backend.passes` takes the flag.
- Measured on 2026-12-15, Lin instructions of the pass, which are the same for every target:
  BLAKE2s `compress` 153 to 155 (two addresses), `blake2s` 410 to 412, `mac` 263 to 265,
  `putHash` and `mixHash` one more each; AEAD `keyWords` and `nonceWords` 78 to 80,
  `cipherBlock`, `cipherTail`, `plainBlock` and `plainTail` one more each; the LZ4 decoder none,
  since its loops step a cursor rather than an index. Each reduced address costs one or two
  instructions once before its loop and saves one instruction on every iteration, two when the
  size is not a power of two; the checker refused none. `round` of BLAKE2s indexes by its
  permutation table and is not reduced.
- Cost: the four modules elaborate in 7.4 s together (Pad 2.0 s, StrengthCheck 1.0 s,
  StrengthSound 3.4 s, Strength 1.1 s). `bench.sh` times x86-64, where the pass does not run.
- Not done: reducing a derived `u := i * k` that is not an address, which would be worth running
  on x86-64 and AArch64 too; the checker already allows it, as a fact without a base.
