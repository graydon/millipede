# Open claims of the front of the compiler

These claims cover `Millipede/Compile/`: the checks, the inliner and `lower`. Each is checked on
compiled examples before any proof is attempted.

- `Millipede.Lower.Statement`: every function that `lower` accepts and that passes the checks
  realises its Core function at the boundary of a call, for every placement of its data block in
  the free stack and every environment whose callees, C functions and system calls realise their
  Core meanings. Its conclusion is that the lowered code returns the same events, result words and
  memory that represent the result, holds the final values of its exclusive references and
  slices, and changes no other byte outside the free stack. It is proved, by
  `Millipede.Lower.statement`, from `Millipede.Lower.Sim.expSim`, by which every term simulates,
  and `Millipede.Lower.Sim.fn_sim`, which proves that a lowered function realises its Core meaning
  when its body simulates: the body starts from the relation
  `Millipede.Lower.Sim.Entry.Ok.paramsInv` builds at entry, with the borrow checker's guarantee
  from `Millipede.Borrow.NoAlias.statement`, and its result is returned from a fresh temporary by
  `Millipede.Lower.Sim.emitReturn_ends`. It stays a definition because
  `Millipede/Tests/FrontLowerCorrect.lean` evaluates its premises and conclusion on calls of
  `kindOf`, `bump` and `twice`, and `Millipede/Tests/LowerSimCounter.lean` keeps the five programs
  on which it failed, each now refused by the checks or compiled correctly.

The proof is about `Millipede.Lower.Sim.ExpSim`, which says that a term's lowered
code simulates it: from Core and Flat states related by `Millipede.Lower.Sim.Inv`, when the Core
term finishes, the Flat code finishes the same way with the states related after it and with
what the term's code must leave alone kept, `Millipede.Lower.Sim.Keeps`. `Inv` gives
every cell of the store a home, a slot, two slots or bytes, holding its value with each reference
typed by the cell it points into, keeps the cells' spans readable and below `2 ^ bits`, every
reference pointing at an older cell, and the caller's memory outside the free stack and the
exclusive spans. `ExpSim` assumes that the term's run is sound in the sense of
`Borrow.NoAlias.Statement`. `Millipede/Tests/LowerSimCheck.lean` evaluates `Inv` and the
premises and conclusion of `ExpSim` at every Core step of `kindOf`, `bump` and `twice`, and all
hold. Atoms, binary, unary and checked operations, structures, arrays and enum constructors,
`match` on numerals, `break`, `continue`, sequences, conditionals, `return` and loops are proved,
by `Millipede.Lower.Sim.atom_sim`, `Millipede.Lower.Sim.mk_sim`, `Millipede.Lower.Sim.ctor_sim`,
`Millipede.Lower.Sim.bin_sim`, `Millipede.Lower.Sim.un_sim`, `Millipede.Lower.Sim.checked_sim`,
`Millipede.Lower.Sim.switch_sim`, `Millipede.Lower.Sim.brk_sim`, `Millipede.Lower.Sim.cont_sim`,
`Millipede.Lower.Sim.seq_sim`, `Millipede.Lower.Sim.ite_sim`, `Millipede.Lower.Sim.ret_sim` and
`Millipede.Lower.Sim.loop_sim`, and `let` by `Millipede.Lower.Sim.letIn_sim`, whose value holds no reference to its variable by
`Millipede.Borrow.NoAlias.valueNoEscape`, which `Before` carries at every visit of the term's run.
A term that computes a value ends with code that stores it at the destination, and
`Millipede.Lower.Sim.stored_finish` shows once that such code finishes as `Finish` asks, whether
the destination is fresh storage or the home of a place, with `Millipede.Lower.Sim.copy_stored`
for the code of `copy`. These rest on the lemmas of
`Compile/LowerSimFresh.lean`, which carry `Inv`, the destination and what a part keeps across the
parts of a term, of `Compile/LowerSimScope.lean`, where `Millipede.Lower.Sim.Inv.push` and
`Millipede.Lower.Sim.Inv.pop` enter and leave a variable's scope, and of
`Compile/LowerSimBytes.lean`, where `Millipede.Lower.Sim.bytesToWord_reaches`,
`Millipede.Lower.Sim.copyBytes_reaches` and `Millipede.Lower.Sim.zeroBytes_reaches` show what the
code that reads, copies and zeroes bytes does, the last two with one loop over words,
`Millipede.Lower.Sim.WordLoop.reaches`. `Millipede.Lower.Sim.part_written` of
`Compile/LowerSimBuild.lean` follows the code of one part of a value built in memory. Reading a
place, measuring its length, borrowing it and slicing it are proved by
`Millipede.Lower.Sim.read_sim`, `Millipede.Lower.Sim.len_sim`, `Millipede.Lower.Sim.borrow_sim`,
`Millipede.Lower.Sim.borrow2_sim` and `Millipede.Lower.Sim.slice_sim`, and a `match` on an enum
by `Millipede.Lower.Sim.matchEnum_sim`, which binds the payload as a `let` binds its value and follows the tests by
`Millipede.Lower.Sim.arms_ends`. They rest on `Millipede.Lower.Sim.resolvePlace_found` of
`Compile/LowerSimPlace.lean`, which shows that the code of a resolved place leaves the address of
the home that `homeIn` gives the path `Place.resolve` finds, and on
the `memApart` field of `Millipede.Lower.Sim.CopyReady`, by which two homes of one type are the same bytes or
share none. An assignment is proved by `Millipede.Lower.Sim.assign_sim`: its right side
runs into a temporary, the place is resolved after it as Core resolves it, and the temporary is
copied to the place's home. A call, of a Millipede function, a C function or a system call, is
proved by `Millipede.Lower.Sim.call_sim`: `argsWords_holds` and `callView_holds` show that the
argument words represent the passed values with exclusive spans apart, and the callee is reached
only through `Callees`. A Millipede function or a C function answers by `callee_outcome`, and a
system call by `Millipede.Lower.Sim.syscall_perform`, which shows that the target's model of the
call, when it agrees with Core's view by `SyscallAgrees` and answers from Core's oracle, makes
Core's event and lays the answer's bytes over the exclusive slice as `externFinals` does.
`writeBack_inv` writes the final values back as `State.writeBack` does, and `resultCode_stored`
or the copy out of the hidden buffer stores the result.

- `Millipede.Inline.Statement`: inlining keeps the result, final values and events of every
  function that passes the checks, when the `inline` functions its body calls,
  `Millipede.Inline.callees`, pass the checks with the signatures of their own calls, the
  environment gives each of them the meaning of its own body, the arguments hold no reference,
  and the functions the body and those `inline` functions call give back no reference when passed
  none, `Millipede.Inline.RefFree`. It is proved, by `Millipede.Inline.statement`, from the claim
  below by `Millipede.Inline.statement_of_call`, which follows the run of the body by
  `Millipede.Inline.inlineExp_eval` and takes from `Millipede.Borrow.NoAlias.callArgs` that each
  call in the run passes a reference for each reference parameter and values without references.
  It stays a definition because `Millipede/Tests/FrontInline.lean` checks it on `twice` with
  `bump` inlined and on a call with two arguments in a context where only the callee means its
  body, and shows on `pickLast` that it fails for an argument of an array type that holds a
  slice.
- `Millipede.Inline.Call.Statement`: the substitute for a call of a function that passes the
  checks, whose symbol means its body and which, like its callees, gives back no reference when
  passed none, runs as the call, to the same signal, cells and world, when the call passes a
  reference for each reference parameter and values without references. It is proved, by
  `Millipede.Inline.call_statement`. The substitute binds the references, copies of the values
  they point at and the parameters, which lays out the callee's entry cells above the caller's,
  so the callee's body runs as in the call by `Millipede.Inline.eval_raise`: a term whose calls
  pass values without references runs the same way when its cells sit higher in the store, with
  every reference moved up as many levels. `Millipede.Inline.writeBacks_runs` follows the
  assignments of the copies back through the references against `Core.State.writeBack`. It stays
  a definition because `Millipede/Tests/FrontInline.lean` checks it on calls of `bump` and `sub2`,
  and shows on `fromPair` and `repoint` that a substitute keeps the result of a call passed two
  references to one place.
- `Millipede.Borrow.NoAlias.Statement`: in every run of a function that passes the checks, from
  arguments without references and when the functions its body calls give back no reference
  when passed none, every call is passed exclusive references and slices that overlap no other argument
  passed by reference, and every reference in the store points at a cell older than its own, so
  at a live variable. It is proved, by `Millipede.Borrow.NoAlias.statement`, and stays a
  definition because `Millipede/Tests/BorrowHoles.lean` evaluates it.
  `Millipede.Borrow.NoAlias.valueNoEscape` proves beside it that the value of every term points
  below the term's own cells, and `Millipede.Borrow.NoAlias.callArgs` that every call passes a
  reference for each reference parameter and values without references. The proof keeps the invariant `Millipede.Borrow.NoAlias.Ghost.inv`
  at every visit of the run, `Millipede.Borrow.NoAlias.preserved`, one term at a time by
  `Millipede.Borrow.NoAlias.keeps_all`. `Millipede/Tests/BorrowHoles.lean` evaluates the
  statement on runs of refused functions, each of which breaks it, and of accepted ones, which
  keep it, evaluates the invariant at every visit of the accepted examples, and shows states that
  a weaker invariant admits and at which a borrow, a read, a `let` or an enum `match` would
  break it. `Millipede/Tests/BorrowHolesRandom.lean` checks the guarantee, the invariant and
  `Ghost.post` at every visit of runs of random accepted functions.
- `Millipede.LabelSound.Statement`: every Core function that the label check
  `Millipede.LabelCheck.fnOk`, the type check `Check.fn` and the borrow check `Borrow.fn` accept
  noninterferes at every instantiation of its label variables, in an environment whose functions
  noninterfere and give back what fits at each call site's signature, keep the world when their
  labels say they do not reach it, and give back values without references. Two runs whose arguments
  fit the parameter types and agree on their public parts and on the length of every slice, from
  worlds that agree on public events and against oracles that give equal answers to equal public
  calls, give the same public events, the same result when it is public, and the same public final
  values. The compile runs the check on every function that names a label and does not release one,
  so the claim covers what `mp unit` accepts. It is proved, by `Millipede.LabelSound.statement`,
  from `Millipede.LabelSound.run`, by which one run keeps the cells' labels and changes no public
  cell, reference cell or event under a secret condition, and `Millipede.LabelSound.lock`, by which
  two runs under a public condition and whose visits are typed end in stores that agree on public
  cells and on slice lengths.
