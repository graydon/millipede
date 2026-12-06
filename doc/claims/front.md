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
  of its own body. It is false, as `Millipede.Tests.FrontInline.not_statement` proves, because
  the borrow checker accepts a call that is passed two exclusive references to one place, and
  such a call writes back through both references in turn while the inlined body writes through
  each at once. The borrow checker accepts it when a reference is read out of a double borrow's
  pair twice, since only a whole variable's copy carries loans, and when a reference variable is
  assigned a new borrow, since only a `let` creates loans. `Millipede/Tests/FrontInline.lean`
  checks the statement on `twice` with `bump` inlined and on a call with two arguments, and
  shows both failures on `fromPair` and `repoint`.
