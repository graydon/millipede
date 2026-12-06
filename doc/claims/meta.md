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

`f.safe` and `f.contract` of a function with a normal form follow from `f.denote_eq` and the
normal form's triple, for every environment that meets the callees' specs. Each callee's spec
gives its `Agrees` that `f.denote_eq` needs, because the postcondition of `g.coreSpec` says that a
call gives the normal form's result, and `g.pre_of_isSome` says that where the normal form `g`
gives a result its precondition held. `swapPair` and `twoKinds` of `Millipede/Tests/Meta.lean` and
`pushDigit` of `Millipede/Examples/MultiB.lean`, which calls a function of another module, are
the tests, and `offByOne` and `badCall` there are functions whose `safe` is false and stays
unproved.

A generic function, and a function that calls an instance of one or a function without Core
statements, gets no Core statements yet, so it has no `denote_eq`, `safe` or `contract`, which
`#mp_open` lists. Its module's unit is marked unproved, and `mp build` links a program that uses
it only when marked `unproved`. Stating them needs `f.coreSpec` and `f.Agrees` under the section
variables, and a caller's statements at the instance's arguments. The program `generic` of
`Millipede/Examples/Generic*.lean` is linked so.
