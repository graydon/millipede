# Open claims of the front of the compiler

These claims cover `Millipede/Compile/`. Each is proved, and each stays a definition because
tests evaluate it on compiled examples.

- `Millipede.Lower.Statement`: every function that `lower` accepts and that passes the checks
  realises its Core function at the boundary of a call, for every placement of its data block in
  the free stack and every environment whose callees, C functions and system calls realise their
  Core meanings. Proved by `Millipede.Lower.statement` from `Millipede.Lower.Sim.expSim` and
  `Millipede.Lower.Sim.fn_sim`; evaluated by `Millipede/Tests/FrontLowerCorrect.lean`,
  `Millipede/Tests/LowerSimCheck.lean` and `Millipede/Tests/LowerSimCounter.lean`.
- `Millipede.Inline.Statement`: inlining keeps the result, final values and events of every
  function that passes the checks when its `inline` callees pass the checks, mean their bodies,
  and give back no reference when passed none. Proved by `Millipede.Inline.statement` from
  `Millipede.Inline.statement_of_call`; evaluated by `Millipede/Tests/FrontInline.lean`.
- `Millipede.Inline.Call.Statement`: the substitute for a call of a function that passes the
  checks runs as the call when passed exclusive references and values without references. Proved by
  `Millipede.Inline.call_statement`; evaluated by `Millipede/Tests/FrontInline.lean`.
- `Millipede.Borrow.NoAlias.Statement`: in every run of a function that passes the checks from
  arguments without references, every call receives exclusive references and non-overlapping slices,
  and every reference points at a live cell. Proved by `Millipede.Borrow.NoAlias.statement`;
  evaluated by `Millipede/Tests/BorrowHoles.lean` and `Millipede/Tests/BorrowHolesRandom.lean`.
- `Millipede.LabelSound.Statement`: every Core function that `Millipede.LabelCheck.fnOk`,
  `Check.fn` and `Borrow.fn` accept noninterferes at every instantiation of its label variables.
  Proved by `Millipede.LabelSound.statement` from `Millipede.LabelSound.run` and
  `Millipede.LabelSound.lock`.
