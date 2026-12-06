# Open claims of the example programs and the library in Millipede

The programs of `Millipede/Examples/` and the library of `Millipede/Lib/` define no open claim.
Each function proves the specification `f.spec`, which states its contract and its safety about
the normal form, and `f.denote_eq`, which says that the meaning of its Core term agrees with the
normal form. `scripts/test-examples.sh` tests the compiled code of the five examples and the two
arenas on their corpora against the references of `scripts/examples/reference.py`.

The reactors `upper` and `http` of `Millipede/Examples/Upper.lean` and `Http.lean` call externs,
so their functions that call them have no normal form, and their theorems `upperStep.safe`,
`httpStep.safe`, `respond.safe`, `writeOk.safe` and `writeBad.safe` about the Core terms are not
proved, nor are `writeNumber.safe` and `multiStep.safe` of `multi`. Their statements are false as
they stand: a safety goal holds for every width of a word, and on a 32-bit target an extern call
that passes a `UInt64` by value is stuck in Core, because `externParam` passes no value wider than
a word. They need a safety goal restricted to 64-bit words or an extern convention for values of
two words. `mp build` therefore links these programs only when marked `unproved`, and
`scripts/test-examples.sh` links them so, and with gcc, and compares the executables' runs with
those of `scripts/examples/reference.py`.
