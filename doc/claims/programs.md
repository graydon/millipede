# Open claims of the example programs and the library in Millipede

The programs of `Millipede/Examples/` and the library of `Millipede/Lib/` define no open claim.
Each function proves the specification `f.spec`, which states its contract and its safety about
the normal form, and `f.denote_eq`, which says that the meaning of its Core term agrees with the
normal form. `scripts/test-examples.sh` tests the compiled code of the five examples and the two
arenas on their corpora against the references of `scripts/examples/reference.py`.

The functions that call externs and state a trace contract, `upperStep` of
`Millipede/Examples/Upper.lean` and `writeNumber` and `multiStep` of `multi`, and `writeOk` and
`writeBad` of `Http.lean`, which a typed term covers, have a normal form, and `mp def` proves their
`safe` from `f.spec` and `f.denote_eq`. `respond` and `httpStep` of `Http.lean` state no trace
contract and take the root by reference, so they have no normal form, and `mp def` proves their
`safe` with `mp_safe`, which evaluates the Core term against every oracle at every width of a
word. `scripts/test-examples.sh` links `upper` and `http` with `mp build`, which refuses a program with an unproved theorem, and with gcc, and
compares the executables' runs with those of `scripts/examples/reference.py`.
