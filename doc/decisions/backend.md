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
- Status on 2026-12-15: the pass, the checker and `padded_keeps` are in place, with the step lemmas
  of the facts in `StrengthSound.lean`. The lockstep simulation that makes `check` sound is not
  yet proved, so the pass is not in `Backend.passes` and changes no output.
- On `checksum`, a loop over 16 words, the checker accepts the pass's output on x86-64. The loop
  body loses the multiply and the add and gains one add; the function's machine code goes from 26
  instructions to 27, because the two instructions before the loop count once statically.
- With BX's indexed addressing on x86-64 and AArch64, `load [base + i * 8]` is one instruction,
  and the pass would replace it by a load and an add in the loop. The pass should then run only
  on RISC-V, which has no indexed mode, through a flag of the target; this is not measured yet.
