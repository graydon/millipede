# Open claims of the example programs and the library in Millipede

The programs of `Millipede/Examples/` and the library of `Millipede/Lib/` define no claims of
their own. Each function's specification `f.spec` is proved, either by `mp def` or by an
`mp prove` that follows it, and `scripts/test-examples.sh` runs the compiled examples on their
corpora in `scripts/examples/` and compares each result with the function's normal form.
