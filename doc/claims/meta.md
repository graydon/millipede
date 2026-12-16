# Open claims of the elaborator

The elaborator in `Millipede/Meta/` defines no open claim, and it adds none for the functions it
defines. `mp def` proves `f.denote_eq`, which says that the meaning of the Core term `f.core`
agrees with the normal form `f` whenever the meanings of the callees agree with theirs, for every
function with a normal form, and it reports an error when the proof fails.

The proof is `Typed.Exp.agrees` of `Millipede/Translate/Sound.lean` at the body's typed term,
whose erasure is the Core term and whose denotation is the normal form, as
`Millipede/Meta/Translate.lean` describes, and `mp def` refuses a body that no typed term covers.
A loop is proved by `Loop.eval_agrees`, which shows by induction on the number of iterations that
a loop of the normal form agrees with the Core loop when each iteration does, and a call is read
with the callee's `Agrees`, which `f.DenoteEq` takes as a hypothesis. The functions of `Millipede/Tests/Meta.lean`, `Millipede/Examples/` and
`Millipede/Lib/` are its tests. A function that calls an extern and states a trace contract has a
normal form over the run's context and the world, whose calls of the world are `Effect.call`. The
proof reads each of those calls as Core's call of the same arguments (`Effect.call_some`), and a
loop that calls the world carries the world. `Millipede/Tests/MetaEffect.lean` and the effectful
functions of `Millipede/Examples/` with `ensures` are its tests.

`f.safe` and `f.contract` of a function with a normal form follow from `f.denote_eq` and the
normal form's triple, for every environment that meets the callees' specs. Each callee's spec
gives its `Agrees` that `f.denote_eq` needs, because the postcondition of `g.coreSpec` says that a
call gives the normal form's result, and `g.pre_of_isSome` says that where the normal form `g`
gives a result its precondition held. `swapPair` and `twoKinds` of `Millipede/Tests/Meta.lean` and
`pushDigit` of `Millipede/Examples/Features/MultiB.lean`, which calls a function of another module, are
the tests, and `offByOne` and `badCall` there are functions whose `safe` is false and stays
unproved. A function that calls externs and is not generic has a normal form, with the trace contract
`ensures True` when it states none, and its `safe` follows from `f.spec` and `f.denote_eq`, which
`upperStep` of `Millipede/Examples/Small/Upper.lean`, `multiStep` of `MultiMain.lean` and `respond` and
`httpStep` of `Http.lean` test.

The Core statements of a generic function hold for every value of its parameters and are about
the Core term of the instance at those values, so `f.denote_eq`, `f.safe` and `f.contract` cover
every instance at once. A caller cites them, and the callee's spec and agreement, at the
arguments of the instance it calls. `Millipede/Tests/MetaGeneric.lean` and
`Millipede/Examples/Generic*.lean` are their tests.
