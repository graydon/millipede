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
hold. `break`, `continue`, sequences and conditionals are proved, by
`Millipede.Lower.Sim.brk_sim`, `Millipede.Lower.Sim.cont_sim`, `Millipede.Lower.Sim.seq_sim` and
`Millipede.Lower.Sim.ite_sim`, from the lemmas of `Compile/LowerSimFresh.lean`, which carry
`Inv`, the destination and what a part keeps across the parts of a term, and of
`Compile/LowerSimScope.lean`, where `Millipede.Lower.Sim.Inv.push` and
`Millipede.Lower.Sim.Inv.pop` enter and leave a variable's scope.

- `Millipede.Lower.Sim.Atom.Statement`, `Millipede.Lower.Sim.Bin.Statement`,
  `Millipede.Lower.Sim.Checked.Statement`, `Millipede.Lower.Sim.Un.Statement`: an atom or an
  operation on scalars leaves its value at the destination. Blocked by a lemma that `copy` moves
  a value between slots and memory; `Millipede.Lower.Sim.atomOperand_word` gives a scalar's
  word, and the binary operations then follow from `Millipede.Lower.binWord_correct` and `Millipede.Lower.exec_binCode`.
- `Millipede.Lower.Sim.Mk.Statement`, `Millipede.Lower.Sim.Ctor.Statement`: a structure, array
  or enum built from atoms is encoded at the destination. Blocked by lemmas that `zeroBytes`
  writes zeros and `copy` writes a part's encoding at its offset, and that the result is
  `Ty.encode`'s bytes.
- `Millipede.Lower.Sim.Read.Statement`, `Millipede.Lower.Sim.Borrow.Statement`,
  `Millipede.Lower.Sim.Borrow2.Statement`, `Millipede.Lower.Sim.Slice.Statement`,
  `Millipede.Lower.Sim.Len.Statement`: reading, borrowing, slicing and measuring a place. Blocked
  by a lemma that `resolvePlace`'s code leaves the address that `Lower.Sim.addrIn` gives the path
  `Place.resolve` finds.
- `Millipede.Lower.Sim.Call.Statement`: a call leaves the Core result at the destination and the
  final values in the arguments' places. Blocked by lemmas that `argsWords` gives words that
  `callView` accepts, with the spans apart by the call's sound point, and that a callee's
  `Represents` keeps `Inv`; a system call rests on `SyscallAgrees`.
- `Millipede.Lower.Sim.LetIn.Statement`: a `let` simulates when its parts do. `Inv.push` and
  `Inv.pop` carry `Inv` into and out of the body, but the value the body leaves at the
  destination must hold no reference to the dropped variable, which is what the borrow checker's
  escape check ensures; no statement yet says so of a run, so this waits for one beside
  `Borrow.NoAlias.Statement`. Also blocked by a lemma that `homeFor` and `homeDest` give a
  `Millipede.Lower.Sim.FreshHome` and a destination that holds the bound value as the
  variable's cell.
- `Millipede.Lower.Sim.Assign.Statement`: an assignment simulates when its right side does.
  Blocked by the lemma that `resolvePlace`'s code leaves the address of the place's path, and by
  one that the path Core resolves after the right side is the one resolved before it, which the
  type checker's `assignsOutside` and the borrow checker's `indexKept` ensure.
- `Millipede.Lower.Sim.Loop.Statement`: a loop simulates when its body does. Blocked by an
  induction over `Core.Exp.iterate` against the Flat loop, and by the counter in a slot: the
  counter's slot is its cell's home, and `Keeps` keeps only the slots of no cell or of a
  reference across the body, so the counter is not known to survive it. Marking the cells of
  counters, parameters and payloads, which the checks never let a term write, as not writable
  and keeping their slots in `Keeps` would close this.
- `Millipede.Lower.Sim.Ret.Statement`: `return` returns words that represent the atom's value.
  Blocked by lemmas that `bytesToWord` reads a little-endian number and `copyBytes` copies bytes,
  from which `emitReturn`'s words satisfy `Lower.resultRepresents` for each result class.
- `Millipede.Lower.Sim.MatchEnum.Statement`, `Millipede.Lower.Sim.Switch.Statement`: the two
  kinds of `match` simulate when their arms do. Blocked by an induction over `lowerArms` and
  `lowerCases` against `ExpList.evalArm`, and for an enum by the payload's offset in its
  encoding.
- `Millipede.Lower.Sim.Fn.Statement`: a function realises its Core meaning when its body
  simulates and the borrow checker is sound. Blocked by the construction of the run's cells at
  entry from `callView`, by `lowerParams`, and by `Borrow.NoAlias.Statement`'s premise that the
  functions the body calls give back no reference, which `Lower.Premises` gives only through
  their signatures.
- `Millipede.Inline.Statement`: inlining keeps the result, final values and events of every
  function that passes the checks, when the `inline` functions its body calls,
  `Millipede.Inline.callees`, pass the checks and the environment gives each of them the meaning
  of its own body. It needs the checks to refuse a call that is passed two exclusive references
  to one place, because such a call writes back through both references in turn while the
  inlined body writes through each at once, which is what `Millipede.Borrow.NoAlias.Statement`
  states. `Millipede/Tests/FrontInline.lean` checks the statement on `twice` with `bump` inlined,
  and on a call with two arguments in a context where only the callee means its body, and shows
  on `fromPair` and `repoint` that inlining changes a call passed two references to one place and
  that the checks refuse both functions.
- `Millipede.Borrow.NoAlias.Statement`: in every run of a function that passes the checks, from
  arguments of its parameters' types and when the functions its body calls give back no
  reference, every call is passed exclusive references and slices that overlap no other argument
  passed by reference, and every reference in the store points at a cell older than its own, so
  at a live variable. `Millipede/Tests/BorrowHoles.lean` evaluates it on runs of refused
  functions, each of which breaks it, and of accepted ones, which keep it.
  `Millipede.Borrow.NoAlias.statement_of_preserved` proves it from the statement below, by
  `Millipede.Borrow.NoAlias.good_sound`, which proves that a visit at which the invariant holds
  and whose call the checks accept passes no two conflicting arguments.
- `Millipede.Borrow.NoAlias.Preserved.Statement`: every visit of a run of a function that passes
  the checks is good, `Millipede.Borrow.NoAlias.CVisit.good`: the invariant
  `Millipede.Borrow.NoAlias.Ghost.inv` holds with the checker's loans and live variables that
  `Millipede.Borrow.NoAlias.cvisits` gives the visit, and the checks accept its term.
  `Millipede/Tests/BorrowHoles.lean` evaluates it at every visit of the accepted examples, with
  and without parameters, and shows that it fails without the loans.
  `Millipede.Borrow.NoAlias.preserved_of_parts` proves it, and
  `Millipede.Borrow.NoAlias.statement_of_parts` the guarantee, from the statements below, one
  per constructor of `Core.Exp`, each saying that the constructor keeps the invariant,
  `Millipede.Borrow.NoAlias.Keeps`, when its parts do: every visit of a run from a good visit
  is good, and the outcome keeps `Millipede.Borrow.NoAlias.Ghost.post`, which pushes a value as
  a new live variable whose loans are the places `Borrow.borrowExp` says it points at.
  `break`, `continue` and `return` are proved, by `Millipede.Borrow.NoAlias.exit_keeps`, and
  the operations on scalars, lengths and constructions by `Millipede.Borrow.NoAlias.keeps_bin`
  and its neighbours down to `Millipede.Borrow.NoAlias.keeps_ctor`, from
  `Millipede.Borrow.NoAlias.Ghost.inv_push_refFree`, which proves that pushing a value without
  references keeps the invariant. `Millipede/Tests/BorrowHolesRandom.lean` checks the guarantee,
  the invariant and `Ghost.post` at every visit of runs of random accepted functions.
  `Millipede/Tests/BorrowHoles.lean` evaluates `Ghost.post` on the outcome of every visit of the
  accepted examples, which is what the statements below say of them together. Every statement
  below needs a lemma that the type check gives each value the shape of its type, so that a
  value of a type without references holds none and a reference variable holds one reference.
- `Millipede.Borrow.NoAlias.Entry.Statement`: the visit of a checked function's body at its
  entry is good. Blocked by lemmas that `Core.entryCells` lays each reference parameter over its
  own target cell and that an encoded argument holds no reference.
- `Millipede.Borrow.NoAlias.Atom.Statement`, `Millipede.Borrow.NoAlias.Read.Statement`: a copy
  of a variable or a place holds the references of the place, which the loans of its root
  cover. Blocked by a lemma that `Place.resolve` finds a path that the place's steps match.
- `Millipede.Borrow.NoAlias.Borrows.Statement`: a borrow, a double borrow and a slice give a
  reference covered by `Borrow.borrowTargets`. Blocked by the lemma for `Place.resolve` and by
  a lemma that `Borrow.overlap` holds of two places whose paths overlap.
- `Millipede.Borrow.NoAlias.Call.Statement`: a call writes back values without references.
  Blocked by a lemma that `State.writeBack` writes only places that the exclusive arguments'
  references name, which hold no reference.
- `Millipede.Borrow.NoAlias.LetIn.Statement`, `Millipede.Borrow.NoAlias.Assign.Statement`,
  `Millipede.Borrow.NoAlias.MatchEnum.Statement`: a `let`, an assignment and an enum `match`
  keep the invariant when their parts do. Blocked by lemmas that the invariant survives dropping
  a cell from below the value, whose variable the value does not borrow, which `Borrow.escape`
  checks, and that a place of a type without references, which an assignment writes and a
  `match` reads, lies in a cell without references. Sequences, `if`, `match` on numerals and
  loops are proved by `Millipede.Borrow.NoAlias.seq_keeps`, `Millipede.Borrow.NoAlias.ite_keeps`,
  `Millipede.Borrow.NoAlias.switch_keeps` and `Millipede.Borrow.NoAlias.loop_keeps`.
