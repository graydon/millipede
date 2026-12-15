# Plan for the optimiser

The owner asked for an optimisation framework in the backend, with standard passes, written so
that proofs, the build and the compilation of programs stay fast. This file is the plan the agents
of that work follow.

## Where the passes run

The passes run on Lin, the list of instructions over frame slots that `linearize` produces, one
function at a time between the branch pass and register allocation, in `Backend.runFn`. Lin is
simple enough for small checkers, and a pass there serves all three targets. Inlining runs on
Core, where the proved inliner already is, and addressing by base and index needs a new form of
operand that selection uses.

Every pass works on one function and reads nothing of other functions or other modules, so the
compiler stays module-at-a-time.

## How a pass is trusted

A pass is trusted in one of two ways. Either a theorem says that the function after the pass
returns what the function before it returns, as `dropDeadStoresFn_runs` does, or the pass is
unproved and a checker compares its output with its input, as `checkBranch` and `checkAlloc` do,
with a theorem that whatever the checker accepts runs the same. A checker is preferred when the
pass's algorithm is intricate, because its proof is paid once and the pass can then change
freely. A pass whose output the checker refuses is skipped for that function, and the compiler
reports the refusal in its log, so a bug in an unproved pass costs speed and never correctness.

A pass also keeps the cost a function charges: it keeps every `tick` with its amount, or proves
that the ticks of every run are unchanged, so the declared cost bounds and the `Ranked` check of
`LinTicks` hold after it. The framework checks that a pass does not make a function longer, except
inlining and unrolling, which grow code by design and have a limit of size each.

## Budgets

- A pass with its checker and proofs is at most about 600 lines, and its modules elaborate in
  under a minute each.
- The clean build grows by under 5% for the whole framework, measured with
  `scripts/build-profile.sh`.
- A pass is linear or close to it in the size of a function, so `mp emit` of the largest example
  does not slow down by more than 10%.
- Each pass shows its gain on `scripts/bench.sh` and on the instruction count of ChaCha20's double
  round, which is 407 instructions against 305 from `gcc -O1`.

## The passes

The framework comes first, with constant folding as its first pass. Then these passes follow, each
by its own agent:

- constant folding and propagation within a block, and folding of a comparison of constants into
  a jump or nothing;
- copy propagation and the coalescing of moves, which are most of the excess in the double round;
- addressing by base, index and scale, where x86-64 and AArch64 read `base + index * size` in one
  instruction and RISC-V keeps the shift and add;
- strength reduction of a loop's index multiply into an add of the element size;
- automatic inlining of small functions of the same module, through the proved inliner;
- code motion of a loop's invariant computations out of the loop, if time allows;
- unrolling of small loops with constant bounds, if time allows, which must keep the ticks.
