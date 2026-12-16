# Plan for the optimiser

This document records the architecture, trust model, and budgets of the backend optimiser. The
planned passes have landed in `Backend/Pipeline/`; see `EXTENSIONS_PLAN.md` for owner verdicts.

## Where passes run

Passes run on `Lin` over frame slots, one function at a time, in `Backend.runFn` between the
branch pass and register allocation. Inlining runs on `Core`, and base-index-scale addressing
extends selection operands. Every pass reads only the current function so compilation stays
module-at-a-time.

## Trust and cost invariants

Each pass is either proved directly (such as `dropDeadStoresFn_runs`) or validated by a proved
checker; a refused output falls back to the unoptimized function and logs the refusal. Every pass
preserves `tick` instructions and amounts so declared cost bounds and `LinTicks.Ranked` hold.
Passes do not increase instruction length except inlining and unrolling under explicit size limits.

## Budgets

- At most ~600 lines per pass with its checker and proofs, elaborating in under one minute per
  module.
- Under 5% clean-build time growth (`scripts/build-profile.sh`) and <=10% `mp emit` slowdown on
  the largest example.
- Gains verified via `scripts/bench.sh` and ChaCha20 double-round instruction count.

## Landed passes

All seven planned passes landed: constant folding and branch-comparison folding, copy propagation
and move coalescing, base-index-scale addressing (x86-64/AArch64), loop strength reduction
(RISC-V), intra-module inlining of small private functions, loop-invariant code motion, and
constant-bound loop unrolling.
