module

public import Millipede.Core.Cost
public import Millipede.Core.Stack

@[expose] public section

/-!
# The x64 cost and frame models

The cost model gives the most machine instructions that the x64 selector emits for each Core
construct, and the frame model the bytes of one x64 frame. They are kept apart from the selector, so
that `mp def` can bound a call of a function without importing the backend.
-/

namespace Millipede.X64

/-- The x64 frame model charges `w` slots, the saved frame pointer, the return address and one
word of padding, 8 bytes each. The padding lets the standard convention round a frame so that `rsp` is a multiple of 16
at every call. -/
def frameModel : FrameModel := ⟨fun w => 8 * (w + 3), fun h => by omega⟩

/-- The x64 cost model, which charges machine instructions per Core construct. `compile` checks
that the selected program is covered, with a potential carrying credit from one construct to the
next within a reactor step, and refuses it otherwise. Each weight is the most instructions the
selected code of its construct takes, in any register-allocation setting `compile` offers
(allocation off is the dearest, because every Lin slot is then a frame word). The
counts come from the selectors and from scripts/agent/kappa.lean's programs (doc/phases/kappa-install.md);
the weights fitted from those programs carry a margin of 10%, rounded up.

* `word` 32: one iteration of the loop that fills or copies a value of 64 bytes or more, 8 bytes
  per iteration (element address 4, load 7, store 7, counter step 4, back jump 1, test 6,
  branch 3). A straight copy of a word, a load and a store, takes at most 14.
* `iter` 64: a loop's per-iteration code with its counter and condition flag in memory: counter
  step 18, back jump 1, counter test 13 and its branch 3, the counter's copy into its variable 14,
  the flag's load 7 and its branches 8.
* `loop` 16: entering a loop, its accumulator and counter set-up and the first test (14).
* `prim` 36: a primitive whose two operands are read through references, two loads each, and its
  operation (32). `div` 46: the same with the remainder's sequence, which guards against a zero
  divisor, 10 instructions where an addition takes 1 (41), so that `div` is never below `prim`.
* `mem` 28 and `place` 5: a read, assignment, `put`, `take` or guard (25), plus 4 for each place
  selector.
* `ref` 40: a borrow or one reference argument, the place's address and its store (36). It is
  independent of the size of the referenced value.
* `call` 15: a call's sequence beyond its words and references (13). `ext` 18: an extern call's
  argument loads, system call and result store (16).
* `ite` 11: the condition's load and branch and the arm's join jump (10). `ctor` 14: the tag and
  payload stores of a constructor that leaves a loop early (12). `atom` 10: 8 is the least value at
  which every program of scripts/agent/kappa.lean passes under the standard convention, plus 25%. `let_` 4: the
  reactor loop's test when a step begins with a `let` (3). `match_` 0: its tag test and branch
  are paid by the word charge of the scrutinee it copies. -/
def costModel : CostModel where
  atom := 10
  let_ := 4
  ite := 11
  prim := 36
  div := 46
  loop := 16
  iter := 64
  call := 15
  ctor := 14
  match_ := 0
  ext := 18
  word := 32
  place := 5
  mem := 28
  ref := 40

end Millipede.X64
