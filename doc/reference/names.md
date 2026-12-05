# Generated names

The commands of Millipede add Lean declarations whose names are formed from the name being
defined. This part of the reference lists them. Proofs cite these names, and the messages of the
commands use them.

## Functions

`mp def f` adds the following declarations. A reference function is one that has a reference
parameter or a precondition, and some names exist only for such functions.

| name | what it is |
|---|---|
| `f.exp` | the Core term of the function, of type `Exp [] varTypes t`, which the compiler reads |
| `f.lexp` | the Core term that calls each callee by name, of type `Exp fnSigs varTypes t`, where `fnSigs` lists the callees' signatures in the order of their site names; another module sees it only for a function declared `inline` or generic |
| `f.closure` | the site name and the term `g.exp` of each callee in `fnSigs`, of type `Closure fnSigs`, in the module's interface |
| `f.close_eq` | the proof that `f.lexp` closed under `f.closure` is `f.exp` |
| `f.lexp_named` | the proof that `f.lexp` calls only by name |
| `f.iface` | the interface of `f`, an `IfaceDecl`: its symbol, the signature that call sites carry, the postcondition of its contract read over the arguments (`True` without `ensures` and for a contract about events), the calling convention of its types, the bounds of one call in steps and stack bytes with their ceilings, and the declaration with its hash; declared when the contract is proved |
| `f.callCost` | the charge for one call of `f`, a `CallCost`: its ceiling is `f`'s static cost under the x64 cost model, each callee charged its own ceiling, rounded up to the grid of `Mod.slack`, and at the arguments it is the bound written before `f`, or the ceiling; for a generic function it takes the generic arguments and its ceiling is the static cost unrounded, which a caller evaluates at its instance |
| `f.callStack` | the stack bytes of one call of `f`, `Exp.callStack` of `f.lexp` (its frame, its own block and its deepest call, each callee counting its own `callStack`), rounded up to the grid of `Mod.slack`; for a generic function it takes the generic arguments and is the stack term unrounded |
| `f.callStack_le` | the proof that `Exp.callStack` of `f.lexp` is at most `f.callStack` |
| `f.lsafe` | the proof of `MpDef.LSafe.Statement` for `f.lexp`: its obligations hold for every meaning of the callees that meets their interfaces' postconditions; declared when `mp def` proves it, under `mp.autoLSafe` |
| `f` | the normal form, an ordinary Lean function that computes the same result |
| `f.exp_run`, `f.exp_denoteM` | the equation between the monadic meaning of the term and `f`, for a pure and an effectful function |
| `f.exp_denote` | the equation between the meaning of `f.exp` and `f` |
| `f.fn`, `f.fnRef` | the bundle that callers use, for a plain and a reference function |
| `f.req` | the precondition as a predicate on the parameters, for a reference function |
| `f.wf` | the proof that the term passes the checker, by kernel evaluation of the fast checker `Exp.chk` on the term and the callees' `wf` theorems |
| `f.isPure` | the proof that the term calls no extern, callees included, when it calls none |
| `f.wfOk` | the proof of `Exp.WfOk` of the term, which says that it keeps values well formed, from each callee's `wfOk`; in a definition generic over sizes it assumes the comparisons of sizes it needs, such as `n ≤ Word.max + 1`; absent when a callee has none or `simp` cannot prove it, and `mp.wfOk.explain` logs why |
| `f.total` | the proof that the term has no partial operation, callees included, when it has none |
| `f.syms` | the proof that every extern symbol the term can call is in the listed symbols |
| `f.SafeGoal` | the statement of the obligations under the precondition |
| `f.safe` | the proof of `f.SafeGoal` |
| `f.built` | the proof `Sig.Built varTypes outs t` that each parameter type, `&mut` referent type and the result type is built (`Ty.Built`); absent when a type is not built, and a warning names a type whose hand-written `Data` instance makes it so |
| `f.Safe`, `f.Safe'` | safety of the bundle, and the form that callers' proofs use |
| `f.analysed` | the analyser's certificate that every obligation holds |
| `f.expR`, `f.relaxed` | the term with the obligations the analyser certified removed, and its equation |
| `f.SpecGoal` | the contract as a `Std.WP` triple |
| `f.spec` | the proof of `f.SpecGoal`, tagged `@[spec]`; for a contract about events, `f.SpecGoal` is about a world that has not exited, and `f.spec` also says that from one that has, nothing changes |
| `f.halt` | for a contract about events, the proof that its conjuncts naming no events hold of a run from a world that has exited, under the `requires` |
| `f.HaltGoal`, `f.live` | when `f.halt` is not proved automatically, its goal, and the contract from worlds that have not exited, kept until `mp prove f.halt` adds `f.spec` |
| `f.flows` | the derivation of the flow judgment for `f` under the labels that `mp flow` or its signature under `mp policy` declares, for every value of a generic function's variables |
| `f.flow_sound` | noninterference of `f`, for every value of a generic function's variables; its statement lists the policy's endorsers by name |
| `f.ct_sound` | equal step counts of `f` at the source, with `constant_time` |
| `p.flows_init`, `p.flows_step`, `p.flow_sound` | the derivations for a program's `init` and `step` and its noninterference, from `mp flow program` or from `mp program` under `mp policy`; `p.flow_sound` lists the policy's endorsers by name |
| `f.post` | the contract as a fact about the result of `f`; for a contract about events, about the run from a world with any history that has not exited |
| `f.dspec` | the default contract of a function without `ensures`, a `vcgen` specification that allows every result, which a caller's `vcgen` in another module is given instead of unfolding `f` |
| `f.noCalls` | the proof that no run of `f` calls a symbol of a capability class it does not hold, when one is declared |

The normal form `f` returns its value in `Id` when the function calls no extern, directly or
through its callees. Otherwise it takes an oracle, which answers the extern calls, and returns its
value in `StateM World`. The final values of `&mut` parameters are returned as extra results
after the function's own result. `f.safe` exists only once the obligations are proved, and
`f.spec` only once the contract is proved.

## Programs

`mp program p` adds the following declarations.

| name | what it is |
|---|---|
| `p` | the program, of type `Program` |
| `p.wf_eq` | the proof that the program passes the checker, `p.wf = true` |
| `p.invariant` | the invariant `I` |
| `p.InvInitGoal`, `p.inv_init` | the statement that `init` establishes `I`, and its proof |
| `p.InvStepGoal`, `p.inv_step` | the statement that `step` keeps `I`, and its proof |
| `p.inv` | the proof that `I` holds after any number of steps, `∀ oracle n, I (p.run oracle n).root` |
| `p.safe` | the proof of `p.Safe`, which the compiler needs |
| `p.safe64`, `p.safe32` | the proof of `Word.max = 2^64 - 1 → p.Safe`, or of `Word.max = 2^32 - 1 → p.Safe`, for a program proved safe at one width of a size only |
| `p.initRel`, `p.stepRel` | the contracts about events of `init` and `step`, as relations of the oracle, the roots, the history, the events and whether the step exited |
| `p.reach` | the proof that the state after any number of steps is one that `p.initRel` and `p.stepRel` allow, `∀ oracle n, p.Reach (p.initRel oracle) (p.stepRel oracle) n (p.run oracle n)` |
| `p.events_reach` | the same for the trace, `∀ oracle n, ∃ r, p.Reach … n ⟨r, ⟨p.events oracle n, p.halted oracle n⟩⟩` |
| `p.init` | the `init` that mints the tokens, when the given `init` takes tokens |
| `p.noCalls` | the proof that no trace calls a symbol of a capability class `init` is not granted, when one is declared |
| `p.lib` | the library of the named functions that `init` and `step` reach, each calling its callees by name and placed after them |
| `p.lib_closure` | the proof that the closure of `p.lib` holds each function's term `g.exp` |
| `p.libProg` | the program over `p.lib`, whose `init` and `step` call by name |
| `p.closed_eq` | the proof `p.libProg.closed = p`, through which a theorem about `p` applies to `p.libProg` |
| `p.lib_distinct` | the proof that the names of `p.lib` are distinct |
| `p.lib_named` | the proof that `p.libProg` calls only by name |
| `p.compLib` | `p.libProg`, `p.closed_eq`, `p.lib_named` and `p.lib_distinct` together, which the compiler's frontend reads to lower each function of `p.lib` once |
| `p.lib_built` | the proof `p.compLib.Built` that the parameter and result types of every function of `p.lib` are built; absent when one is not |

`mp cost f ≤ C := proof` adds `f.cost`, the theorem that, for every cost model, a run of `f` from
arguments that meet its precondition takes at most `C` steps of the instrumented semantics. Written
before `mp def f`, with `C` linear in the word parameters and the lengths `a.len` of the array
parameters, it gives `f`'s interface bound, and `mp def f` adds `f.cost` for the x64 cost model.

`mp capability C` adds the token type `C` and the list `C.syms` of the class's extern symbols.

## Data types

`deriving Data` on a structure `S` adds the instance `S.instData`, which fixes the layout, and the
instance `S.instBuilt : Data.Built S` when every field type is built. For
each field `f` it adds the lens `S.f.lens` with the simp lemmas `S.f.lens_get` and
`S.f.lens_set`. It adds the constructor `S.ctor` with the lemma `S.ctor_wfLaw`, which says that it builds a
well-formed value from well-formed arguments, unless a field is a proposition.

On an enum `E` it adds the instances `E.instData` and, when every payload type is built,
`E.instBuilt`, the constructor `E.c.ctor` for each
constructor `c`, and the splits that `match` uses. For two constructors the split is `E.split0`,
and for `k` constructors, when `k` is 3 or more, the splits are `E.split0`, `E.split1` and so on
up to the last constructor's number. It also adds `E.mpMatch`, which is a Lean `match` on the
enum, and the lemma `E.mpMatch_eq`.

## Units

`mp unit u : D := k` adds the simp lemma `u.scale_eq`, which states that the scale of `u` is `k`.

## Interfaces

An interface `I` is a structure, and for each operation `op` it has the fields `opF`, the Core
function, `op`, its normal form, `op_run`, `op_req`, `op_safe`, `op_pure`, `op_wf` and, with a
contract, `op_spec`. An `mp implementation` gives these fields from an `mp def`. For each operation,
`mp interface` also adds `I.op.exp`, `I.op.req`, `I.op.exp_run`, `I.op.isPure`, `I.op.wfOk`,
`I.op.exp_denote`, `I.op.exp_denoteM`, `I.op.Safe'`, `I.op.spec` and `I.op.post`. These are the
declarations `mp def` generates for a callee, stated over the interface's parameters and an
implementation. A slice parameter `s` of an operation is followed by its length, which these
declarations bind as `«s.len»`, since a Lean binder name has one component.

When a function `f` calls a generic function `g` at an implementation of an interface, `mp def`
adds `f.g_at`, which is `g` at that implementation stated with the implementation's types, and
`f.g_at.spec`, the contract of `g` there, tagged `@[spec]` when `g.spec` exists. The normal form
of `f` calls `f.g_at`. A second generic callee named `g` called at an implementation gets
`f.g_at_2`.
