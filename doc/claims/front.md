# Open claims of the front of the compiler

These claims cover `Millipede/Compile/`: the checks, the inliner and `lower`. Each is checked on
compiled examples before any proof is attempted.

- `Millipede.Lower.Statement`: every function that `lower` accepts and that passes the checks
  realises its Core function at the boundary of a call, for every placement of its data block in
  the free stack and every environment whose callees, C functions and system calls realise their
  Core meanings. Its conclusion is that the lowered code returns the same events, result words and
  memory that represent the result, holds the final values of its exclusive references and
  slices, and changes no other byte outside the free stack. The binary operations are proved by
  `Millipede.Lower.binWord_correct` and `Millipede.Lower.exec_binCode`. The rest of the proof is
  blocked by the simulation lemmas of places, memory copies, control and calls against their Flat
  code, which need a relation between the Core store and the frame's slots and data block.
  `Millipede/Tests/FrontLowerCorrect.lean` evaluates its premises and conclusion on calls of
  `kindOf`, `bump` and `twice`.
- `Millipede.Inline.Statement`: inlining keeps the result, final values and events of every
  function that passes the checks, when the environment gives each inlinable function the meaning
  of its own body. It needs the checks to refuse a call that is passed two exclusive references
  to one place, because such a call writes back through both references in turn while the
  inlined body writes through each at once, which is what `Millipede.Borrow.NoAlias.Statement`
  states. `Millipede/Tests/FrontInline.lean` checks the statement on `twice` with `bump` inlined
  and on a call with two arguments, and shows on `fromPair` and `repoint` that inlining changes a
  call passed two references to one place and that the checks refuse both functions.
- `Millipede.Borrow.NoAlias.Statement`: in every run of a function that passes the checks, from
  arguments of its parameters' types and with callees that give back no reference, every call is
  passed exclusive references and slices that overlap no other argument passed by reference, and
  every reference in the store points at a cell older than its own, so at a live variable.
  `Millipede/Tests/BorrowHoles.lean` evaluates it on runs of refused functions, each of which
  breaks it, and of accepted ones, which keep it. The proof is blocked by an invariant that
  relates the borrow checker's loans and live variables at each term to the paths that the
  references in the store hold, preserved by every arm of `Core.Exp.eval`.
