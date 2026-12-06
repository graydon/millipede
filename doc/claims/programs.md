# Open claims of the example programs and the library in Millipede

The programs of `Millipede/Examples/` and the library of `Millipede/Lib/` prove the
specification `f.spec` of every function, which states its contract and its safety about the
normal form. Each open claim below is the statement that `mp def` declares for a function when
it cannot prove that the meaning of the function's Core term agrees with its normal form, and
without it the function's `safe` and `contract` theorems about its Core term do not follow.
`scripts/test-examples.sh` checks the agreement for the five examples and the two arenas on
their corpora, by running the compiled code and comparing each result with the normal form's.

The reactors `upper` and `http` of `Millipede/Examples/Upper.lean` and `Http.lean` call externs,
so their functions that call them have no normal form, and their theorems `upperStep.safe`,
`httpStep.safe`, `respond.safe`, `writeOk.safe` and `writeBad.safe` about the Core terms are not
proved, because the interval analysis refuses them. `mp build` therefore refuses both programs,
and `scripts/test-examples.sh` links the objects the driver gives itself and compares the
executables' runs with the source reactors'.

- `Millipede.Examples.kindOf.denote_eq.Statement`: the Core term of `kindOf` means its normal form. Blocked by the symbolic evaluation of `mp def`, which does not cover loops.
- `Millipede.Examples.capped.denote_eq.Statement`: the Core term of `capped` means its normal form. Blocked by the symbolic evaluation of `mp def`, which does not cover loops.
- `Millipede.Examples.checksum.denote_eq.Statement`: the Core term of `checksum` means its normal form. Blocked by the symbolic evaluation of `mp def`, which does not cover loops.
- `Millipede.Examples.isqrt.denote_eq.Statement`: the Core term of `isqrt` means its normal form. Blocked by the symbolic evaluation of `mp def`, which does not cover loops.
- `Millipede.Examples.countAbove.denote_eq.Statement`: the Core term of `countAbove` means its normal form. Blocked by the symbolic evaluation of `mp def`, which does not cover loops.
- `Millipede.Examples.upperOf.denote_eq.Statement`: the Core term of `upperOf` means its normal form. Blocked by the symbolic evaluation of `mp def` through `&&` in the condition of an `if` expression, which leaves a goal that `grind` does not close.
- `Millipede.Examples.httpInit.denote_eq.Statement`: the Core term of `httpInit` means its normal form. Blocked by the symbolic evaluation of `mp def` through an exclusive reference to a structure.
- `Millipede.Lib.Bump8.alloc.denote_eq.Statement`: the Core term of `Bump8.alloc` means its normal form. Blocked by the symbolic evaluation of `mp def` through an exclusive reference to a structure.
- `Millipede.Lib.Bump8.allocFresh.denote_eq.Statement`: the Core term of `Bump8.allocFresh` means its normal form. Blocked by the symbolic evaluation of `mp def` through an exclusive reference to a structure.
- `Millipede.Lib.Bump8.get.denote_eq.Statement`: the Core term of `Bump8.get` means its normal form. Blocked by the symbolic evaluation of `mp def` through a shared reference to a structure.
- `Millipede.Lib.Bump8.getChecked.denote_eq.Statement`: the Core term of `Bump8.getChecked` means its normal form. Blocked by the symbolic evaluation of `mp def` through a shared reference to a structure.
- `Millipede.Lib.Bump8.reset.denote_eq.Statement`: the Core term of `Bump8.reset` means its normal form. Blocked by the symbolic evaluation of `mp def` through an exclusive reference to a structure.
- `Millipede.Lib.Pool8.alloc.denote_eq.Statement`: the Core term of `Pool8.alloc` means its normal form. Blocked by the symbolic evaluation of `mp def`, which does not cover loops.
- `Millipede.Lib.Pool8.get.denote_eq.Statement`: the Core term of `Pool8.get` means its normal form. Blocked by the symbolic evaluation of `mp def` through a shared reference to a structure.
- `Millipede.Lib.Pool8.free.denote_eq.Statement`: the Core term of `Pool8.free` means its normal form. Blocked by the symbolic evaluation of `mp def` through an exclusive reference to a structure.
