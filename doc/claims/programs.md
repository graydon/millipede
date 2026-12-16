# Open claims of the example programs and the library in Millipede

The programs of `Millipede/Examples/` and the library of `Millipede/Lib/` define no open claim.
Each function proves the specification `f.spec`, which states its contract and its safety about
the normal form, and `f.denote_eq`, which says that the meaning of its Core term agrees with the
normal form. `scripts/test-examples.sh` tests the compiled code of the five examples and the two
arenas on their corpora against the references of `scripts/examples/reference.py`.

The functions that call externs and state a trace contract, `upperStep` of
`Millipede/Examples/Small/Upper.lean` and `writeNumber` and `multiStep` of `multi`, and the functions of
`Http.lean`, which typed terms cover, have a normal form, and `mp def` proves their `safe` from
`f.spec` and `f.denote_eq`. `scripts/test-examples.sh` links `upper` and `http` with `mp build`,
which refuses a program with an unproved theorem, and with gcc, and compares the executables' runs
with those of `scripts/examples/reference.py`.
