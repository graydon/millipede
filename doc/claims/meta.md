# Open claims of the elaborator

The library's elaborator in `Millipede/Meta/` defines no open claim of its own. Each `mp def`
whose theorem `denote_eq` is not proved when it is defined adds the claim that the meaning of the
function's Core term agrees with its normal form whenever the meanings of the callees agree with
theirs. The claim is named after the function with the suffix denote_eq.Statement, and it is
listed in the file of the area that defines the function. `#mp_open` lists the theorems
a module's functions are missing.

`mp def` proves `denote_eq` by evaluating the Core term symbolically next to the normal form.
The proof covers bodies without loops, with calls, references, structures and `match`, as the
functions of `Millipede/Tests/Meta.lean` show, and it does not yet cover loops, so every function
with a loop adds its claim. A function that calls an extern has no normal form, so it has no
`denote_eq`, and its safety goal is proved on its Core term alone.

A generic function, and a function that calls an instance of one or a function without Core
statements, gets no Core statements yet, so it adds no claim, and its theorems `denote_eq`,
`safe` and `contract` are missing, which `#mp_open` lists. Its module's unit is marked unproved,
and `mp build` links a program that uses it only when marked `unproved`. Stating them needs
`f.coreSpec` and `f.Agrees` under the section variables, and a caller's statements at the
instance's arguments. The program `generic` of `Millipede/Examples/Generic*.lean` is linked so.

The program of three modules in `Millipede/Examples/Multi*.lean` adds these claims.

- `Millipede.Examples.Multi.isDigit.denote_eq.Statement`: the Core term of `isDigit` means its normal form. Blocked by the symbolic evaluation of `mp def` through `&&`, which leaves a goal that `grind` does not close.
- `Millipede.Examples.Multi.digitOf.denote_eq.Statement`: the Core term of `digitOf` means its normal form. Blocked by the symbolic evaluation of `mp def` through `&&` in the condition of an `if` expression.
- `Millipede.Examples.Multi.pushDigit.denote_eq.Statement`: the Core term of `pushDigit` means its normal form. Blocked by the symbolic evaluation of `mp def` through a call: the proof must rewrite the call with the callee's `Agrees` hypothesis, which `DenoteEq` already takes, and the callee's `spec`, which says the call returns `some`. It needs neither the callee's body nor its claim.
- `Millipede.Examples.Multi.orZero.denote_eq.Statement`: the Core term of `orZero` means its normal form. Blocked by the symbolic evaluation of `mp def` through a `match` on a `Result` built in the body.

The tests of `Millipede/Examples/MultiSame.lean`, of what a function sees of another function of
its own module, add these claims.

- `Millipede.Examples.MultiSame.atLeastTwo.denote_eq.Statement`: the Core term of `atLeastTwo` means its normal form. Blocked by the symbolic evaluation of `mp def` through a call whose callee's normal form does not unfold after the callee's own proofs, here a function of the same module.
- `Millipede.Examples.MultiSame.exactlySeven.denote_eq.Statement`: the Core term of `exactlySeven` means its normal form. Blocked as the claim of `atLeastTwo` is.
- `Millipede.Examples.MultiSame.sevenOfH.denote_eq.Statement`: the Core term of `sevenOfH` means its normal form. Blocked as the claim of `atLeastTwo` is.
