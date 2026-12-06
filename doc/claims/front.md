# Open claims of the front of the compiler

These claims cover `Millipede/Compile/`: the checks, the inliner and `lower`. Each is checked on
compiled examples before any proof is attempted.

- `Millipede.Lower.Statement`: every function that `lower` accepts and that passes the checks
  realises its Core function at the boundary of a call, for every placement of its data block in
  the free stack and every environment whose callees, C functions and system calls realise their
  Core meanings. Its conclusion is that the lowered code returns the same events, result words and
  memory that represent the result, holds the final values of its exclusive references and
  slices, and changes no other byte outside the free stack. `Millipede.Lower.Sim.statement_of_parts`
  proves it from the statements below and `Millipede.Lower.Sim.fn_sim`, which proves that a
  lowered function realises its Core meaning when its body simulates: the body starts from the
  relation `Millipede.Lower.Sim.Entry.Ok.paramsInv` builds at entry, with the borrow checker's
  guarantee from `Millipede.Borrow.NoAlias.statement`, and its result is returned from a fresh
  temporary by `Millipede.Lower.Sim.emitReturn_ends`.
  `Millipede/Tests/FrontLowerCorrect.lean` evaluates its premises and conclusion on calls of
  `kindOf`, `bump` and `twice`, and `Millipede/Tests/LowerSimCounter.lean` keeps the five programs
  on which it failed, each now refused by the checks or compiled correctly.

The statements below are about `Millipede.Lower.Sim.ExpSim`, which says that a term's lowered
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
`Millipede.Borrow.NoAlias.letNoEscape`, which `Before` carries at every visit of the term's run.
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
place, measuring its length and borrowing it are proved by `Millipede.Lower.Sim.read_sim`,
`Millipede.Lower.Sim.len_sim`, `Millipede.Lower.Sim.borrow_sim` and
`Millipede.Lower.Sim.borrow2_sim`, from `Millipede.Lower.Sim.resolvePlace_found`
of `Compile/LowerSimPlace.lean`, which shows that the code of a resolved place leaves the address
of the home that `homeIn` gives the path `Place.resolve` finds, and from
`Millipede.Lower.Sim.DestOk.apartHome`, by which two homes of one type are the same bytes or
share none.

- `Millipede.Lower.Sim.Slice.Statement`: a slice of a place. It follows from
  `Millipede.Lower.Sim.resolvePlace_found` as `Millipede.Lower.Sim.read_sim` does, and waits for
  that proof.
- `Millipede.Lower.Sim.Call.Syscall.Statement`: a system call leaves the Core result at the
  destination and the final values in the arguments' places. Calls of Millipede functions and C
  functions are proved, by `Millipede.Lower.Sim.call_sim`: `argsWords_holds` and
  `callView_holds` show that the argument words represent the passed values with exclusive spans
  apart, `callee_outcome` reaches the callee only through `Callees`, `writeBack_inv` writes the
  final values back as `State.writeBack` does, and `resultCode_stored` or the copy out of the
  hidden buffer stores the result. Blocked by a lemma that `SyscallSpec.perform`, under
  `SyscallAgrees` and with Core's oracle (`Callees.oracle`), does what Core's `Ctx.callExtern` of
  a system call does: the same event words and input bytes, the output buffer laid over the
  exclusive slice as `externFinals` lays it, and a result word that the mask cuts to the result's
  bytes. A system call writes one result word even when its result is `()`, into a slot that is
  not among the call's result slots, so its outcome is not a `Represents` one, whose words a
  result of no bytes leaves empty, and `call_step` must take that word count as a parameter.
- `Millipede.Lower.Sim.Assign.Statement`: an assignment simulates when its right side does.
  Blocked by the lemma that `resolvePlace`'s code leaves the address of the place's path, and by
  one that the path Core resolves after the right side is the one resolved before it, which the
  type checker's `assignsOutside` and the borrow checker's `indexKept` ensure.
- `Millipede.Lower.Sim.MatchEnum.Statement`: a `match` on an enum simulates when its arms do.
  Blocked by the lemma that `resolvePlace`'s code leaves the address of the scrutinee's path, by
  an induction over `lowerArms` like `Millipede.Lower.Sim.cases_ends`, and by the payload's
  offset in the enum's encoding, which `Inv.push` needs for the payload's new cell.
- `Millipede.Inline.Statement`: inlining keeps the result, final values and events of every
  function that passes the checks, when the `inline` functions its body calls,
  `Millipede.Inline.callees`, pass the checks, the environment gives each of them the meaning of
  its own body, the arguments hold no reference, and the functions the body and those `inline`
  functions call give back no reference when passed none, `Millipede.Inline.RefFree`.
  `Millipede.Inline.statement_of_call` proves it from the claim below, by
  `Millipede.Inline.inlineExp_eval`, which follows the run of the body, and by
  `Millipede.Borrow.NoAlias.callArgs`, which says that each call in the run passes a reference
  for each reference parameter and values without references.
  `Millipede/Tests/FrontInline.lean` checks the statement on `twice` with `bump` inlined and on a
  call with two arguments in a context where only the callee means its body, and shows on
  `pickLast` that it fails for an argument of an array type that holds a slice.
- `Millipede.Inline.Call.Statement`: the substitute for a call of a function that passes the
  checks, whose symbol means its body and whose callees give back no reference when passed none,
  runs as the call, to the same signal, cells and world, when the call passes a reference for
  each reference parameter and values without references. The substitute copies the values the
  references point at, runs the body on parameters that borrow the copies, and assigns the copies
  back, so its proof needs no fact about the caller. Blocked by the fact that a checked body runs
  the same way when its frame sits higher in the store, with every reference moved by the same
  number of levels, which holds of any run whose calls pass values without references, and by
  `Millipede.Borrow.NoAlias.callArgs` applied to the callee's own run, which says its calls do; and
  by following the substitute's copies and write-back against `Core.State.writeBack`.
  `Millipede/Tests/FrontInline.lean` checks it on calls of `bump` and `sub2`, and shows on
  `fromPair` and `repoint` that a substitute keeps the result of a call passed two references to
  one place.
- `Millipede.Borrow.NoAlias.Statement`: in every run of a function that passes the checks, from
  arguments without references and when the functions its body calls give back no reference
  when passed none, every call is passed exclusive references and slices that overlap no other argument
  passed by reference, and every reference in the store points at a cell older than its own, so
  at a live variable. It is proved, by `Millipede.Borrow.NoAlias.statement`, and stays a
  definition because `Millipede/Tests/BorrowHoles.lean` evaluates it.
  `Millipede.Borrow.NoAlias.letNoEscape` proves beside it that the value of every `let` points
  below the `let`'s own cell, and `Millipede.Borrow.NoAlias.callArgs` that every call passes a
  reference for each reference parameter and values without references. The proof keeps the invariant `Millipede.Borrow.NoAlias.Ghost.inv`
  at every visit of the run, `Millipede.Borrow.NoAlias.preserved`, one term at a time by
  `Millipede.Borrow.NoAlias.keeps_all`. `Millipede/Tests/BorrowHoles.lean` evaluates the
  statement on runs of refused functions, each of which breaks it, and of accepted ones, which
  keep it, evaluates the invariant at every visit of the accepted examples, and shows states that
  a weaker invariant admits and at which a borrow, a read, a `let` or an enum `match` would
  break it. `Millipede/Tests/BorrowHolesRandom.lean` checks the guarantee, the invariant and
  `Ghost.post` at every visit of runs of random accepted functions.
