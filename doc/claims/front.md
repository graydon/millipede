# Open claims of the front of the compiler

These claims cover `Millipede/Compile/`: the checks, the inliner and `lower`. Each is checked on
compiled examples before any proof is attempted.

- `Millipede.Lower.Statement`: every function that `lower` accepts and that passes the checks
  realises its Core function at the boundary of a call, for every placement of its data block in
  the free stack and every environment whose callees, C functions and system calls realise their
  Core meanings. Its conclusion is that the lowered code returns the same events, result words and
  memory that represent the result, holds the final values of its exclusive references and
  slices, and changes no other byte its caller can reach. The proof is blocked by the simulation
  lemmas of each Core construct against its Flat code, which need a relation between the Core
  store and the frame's slots and data block, and by `Millipede.Core.Layout.RoundTrip.Statement`.
  `Millipede/Tests/FrontLowerCorrect.lean` evaluates its premises and conclusion on calls of
  `kindOf`, `bump` and `twice`.
- `Millipede.Inline.Statement`: inlining keeps the result, final values and events of every
  function that passes the checks, when the environment gives each inlinable function the meaning
  of its own body. The proof is blocked by a lemma that a call, which copies its reference
  arguments in and their final values out, gives the same result as writing through the
  references directly when the borrow checker has accepted the caller.
  `Millipede/Tests/FrontInline.lean` checks it on `twice` with `bump` inlined and on a call with
  two arguments.
