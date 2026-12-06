# Open claims of the front of the compiler

These claims cover `Millipede/Compile/`: the checks, the inliner and `lower`. Each is checked on
compiled examples before any proof is attempted.

- `Millipede.Lower.Statement`: every function that `lower` accepts and that passes the checks
  realises its Core function at the boundary of a call, for every placement of its data block in
  the free stack and every environment whose callees, C functions and system calls realise their
  Core meanings. Its conclusion is that the lowered code returns the same events, result words and
  memory that represent the result, holds the final values of its exclusive references and
  slices, and changes no other byte outside the free stack. `Millipede.Lower.Sim.statement_of_parts`
  proves it from the statements below and `Millipede.Borrow.NoAlias.Statement`.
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
hold. Atoms, binary, unary and checked operations, `match` on numerals, `break`, `continue`,
sequences, conditionals, `return` and loops are proved, by `Millipede.Lower.Sim.atom_sim`,
`Millipede.Lower.Sim.bin_sim`, `Millipede.Lower.Sim.un_sim`, `Millipede.Lower.Sim.checked_sim`,
`Millipede.Lower.Sim.switch_sim`, `Millipede.Lower.Sim.brk_sim`, `Millipede.Lower.Sim.cont_sim`,
`Millipede.Lower.Sim.seq_sim`, `Millipede.Lower.Sim.ite_sim`, `Millipede.Lower.Sim.ret_sim` and
`Millipede.Lower.Sim.loop_sim`, and `let` by `Millipede.Lower.Sim.letIn_sim` from the statement
below.
A term that computes a value ends with code that stores it at the destination, and
`Millipede.Lower.Sim.stored_finish` shows once that such code finishes as `Finish` asks, whether
the destination is fresh storage or the home of a place, with `Millipede.Lower.Sim.copy_stored`
for the code of `copy`. These rest on the lemmas of
`Compile/LowerSimFresh.lean`, which carry `Inv`, the destination and what a part keeps across the
parts of a term, of `Compile/LowerSimScope.lean`, where `Millipede.Lower.Sim.Inv.push` and
`Millipede.Lower.Sim.Inv.pop` enter and leave a variable's scope, and of
`Compile/LowerSimBytes.lean`, where `Millipede.Lower.Sim.bytesToWord_reaches` and
`Millipede.Lower.Sim.copyBytes_reaches` show what the code that reads and copies bytes does.

- `Millipede.Lower.Sim.Mk.Statement`, `Millipede.Lower.Sim.Ctor.Statement`: a structure, array
  or enum built from atoms is encoded at the destination. Blocked by a lemma that `zeroBytes`
  writes zeros for any size, including its loop over words, and by one that the parts' copies,
  each at its offset by `Millipede.Lower.Sim.copy_stored` and
  `Millipede.Lower.Sim.writeBytes_inside`, leave `Ty.encode`'s bytes.
- `Millipede.Lower.Sim.Read.Statement`, `Millipede.Lower.Sim.Borrow.Statement`,
  `Millipede.Lower.Sim.Borrow2.Statement`, `Millipede.Lower.Sim.Slice.Statement`,
  `Millipede.Lower.Sim.Len.Statement`: reading, borrowing, slicing and measuring a place. Blocked
  by a lemma that `resolvePlace`'s code leaves the address that `Lower.Sim.homeIn` gives the path
  `Place.resolve` finds, and for a read into a place by one that two places of one type in one
  cell are the same or share no byte, which `Millipede.Lower.Sim.DestOk.apartCell` shows only for
  a whole cell.
- `Millipede.Lower.Sim.Call.Statement`: a call leaves the Core result at the destination and the
  final values in the arguments' places. Blocked by lemmas that `argsWords` gives words that
  `callView` accepts, with the spans apart by the call's sound point, and that a callee's
  `Represents` keeps `Inv`; a system call rests on `SyscallAgrees`.
- `Millipede.Lower.Sim.LetEscape.Statement`: the value a `let` finishes with, from a state where
  `Millipede.Lower.Sim.Before` holds, holds no reference to the variable the `let` binds.
  `Millipede.Lower.Sim.letIn_sim` proves that a `let` simulates from it. It is what the borrow
  checker's escape check ensures, and waits for a statement of that check about runs beside
  `Borrow.NoAlias.Statement`, which would reach `Before` the way its `sound` field does.
- `Millipede.Lower.Sim.Assign.Statement`: an assignment simulates when its right side does.
  Blocked by the lemma that `resolvePlace`'s code leaves the address of the place's path, and by
  one that the path Core resolves after the right side is the one resolved before it, which the
  type checker's `assignsOutside` and the borrow checker's `indexKept` ensure.
- `Millipede.Lower.Sim.MatchEnum.Statement`: a `match` on an enum simulates when its arms do.
  Blocked by the lemma that `resolvePlace`'s code leaves the address of the scrutinee's path, by
  an induction over `lowerArms` like `Millipede.Lower.Sim.cases_ends`, and by the payload's
  offset in the enum's encoding, which `Inv.push` needs for the payload's new cell.
- `Millipede.Lower.Sim.Fn.Statement`: a function realises its Core meaning when its body
  simulates and the borrow checker is sound. Blocked by the construction of the run's cells at
  entry from `callView`, by `lowerParams`, and by `Borrow.NoAlias.Statement`'s premise that the
  functions the body calls give back no reference, which `Lower.Premises` gives only through
  their signatures.
- `Millipede.Inline.Statement`: inlining keeps the result, final values and events of every
  function that passes the checks, when the `inline` functions its body calls,
  `Millipede.Inline.callees`, pass the checks, the environment gives each of them the meaning of
  its own body, the arguments hold no reference, and the functions the body and those `inline`
  functions call give back no reference when passed none, `Millipede.Inline.RefFree`.
  `Millipede.Inline.statement_of_call` proves it from the two claims below, by
  `Millipede.Inline.inlineExp_eval`, which follows the run of the body.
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
  the invariant of the next claim applied to the callee's own run, which says its calls do; and
  by following the substitute's copies and write-back against `Core.State.writeBack`.
  `Millipede/Tests/FrontInline.lean` checks it on calls of `bump` and `sub2`, and shows on
  `fromPair` and `repoint` that a substitute keeps the result of a call passed two references to
  one place.
- `Millipede.Inline.RefArgs.Statement`: in every run of a function that passes the checks, from
  arguments without references and with callees that give back none when passed none, each call
  passes a reference value for each reference parameter and values without references. Blocked
  by an invariant of runs: a variable of a reference, a slice or a double borrow's pair holds
  one, whose references name cells below its own whose types hold no reference, every other cell
  holds no reference, and the value of a block points below the variables it binds, which is
  what the borrow checker's `escape` ensures. `Millipede/Tests/FrontInline.lean` shows on
  `clobber` that the statement fails for an argument that holds a slice.
- `Millipede.Borrow.NoAlias.Statement`: in every run of a function that passes the checks, from
  arguments without references and when the functions its body calls give back no reference
  when passed none, every call is passed exclusive references and slices that overlap no other argument
  passed by reference, and every reference in the store points at a cell older than its own, so
  at a live variable. It is proved, by `Millipede.Borrow.NoAlias.statement`, and stays a
  definition because `Millipede.Lower.Sim.Parts` takes it as a part.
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
