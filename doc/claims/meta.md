# Open claims of the elaborator

The elaborator in `Millipede/Meta/` defines no open claim, and it adds none for the functions it
defines. `mp def` proves `f.denote_eq`, which says that the meaning of the Core term `f.core`
agrees with the normal form `f` whenever the meanings of the callees agree with theirs, for every
function with a normal form, and it reports an error when the proof fails.

The proof evaluates the Core term next to the normal form one small step at a time, as
`Millipede/Meta/Denote.lean` describes. A loop is proved by `Loop.eval_agrees`, which shows by
induction on the number of iterations that a loop of the normal form agrees with the Core loop
when each iteration does, and a call is read with the callee's `Agrees`, which `f.DenoteEq` takes
as a hypothesis. The functions of `Millipede/Tests/Meta.lean`, `Millipede/Examples/` and
`Millipede/Lib/` are its tests. A function that calls an extern has no normal form, so it has no
`denote_eq`, and its safety goal is proved on its Core term alone.
