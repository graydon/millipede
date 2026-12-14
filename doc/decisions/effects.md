# Effects, contracts on the world, guards and atomicity

These notes cover externs and effectful functions, effect sets and capabilities, event budgets,
trace invariants and monitors, two-party protocols, guarded places and failure atomicity.
`doc/REFERENCE.md` describes the forms, under "Effects", "Failure atomicity" and "Guarded places".

## Effectful normal forms

- An effectful function has a normal form `f ctx world xs` whose last result is the world after the
  call. It makes each call of an extern or of an effectful function with `Effect.call`, which is
  Core's `Ctx.call` reading what the call gives back as Lean values by choice. So the normal form
  calls the meaning the environment gives the callee's symbol, never the callee's normal form, and
  its proofs read the callee only through `g.coreSpec`. Giving the normal form the oracle alone
  would not work, because an environment that meets the callees' specs need not agree with their
  normal forms under the same oracle.
- The Core contract `Effect.spec` quantifies over every tuple of Lean arguments whose encodings are
  the arguments, so a caller needs no injectivity of argument encodings. Results need it,
  `Effect.Exact`, which the automation proves from `Data.Inj`, and `deriving Data` gives `Data.Inj`
  and `Data.Fits` to every structure or enum whose fields have them.
- An `ensures` clause may name `trace`, the world before the call, `events`, the events appended,
  and `width`. A 64-bit argument takes two words of an event on a 32-bit target, so a contract about
  an event's words says which width it means.
- `f.spec` assumes the arguments fit the signature at the run's width, and a caller proves this of
  each effectful call's arguments from its own.
- An extern call reads in a caller's proof as one event of that extern's name.
  `Effect.extern_triple` and `Effect.triple_weaken` derive this once per extern by evaluating Core's
  extern call at each width, so a caller's goals never hold the call's bytes.
- A loop of an effectful normal form carries the world, written `Typed.Carried` in a typed term, and
  `Loop.Frame.worldOf` reads Core's world from it.
- A non-generic effectful function has a normal form, with `ensures True` when it states no trace
  contract. A caller with a trace contract reads an effectful callee only through its `Effect.spec`,
  so a callee that such a caller needs states a trace contract, even `ensures True`.
- A join whose branches call the world gives back the world first, and `vcgen` reads the rest with
  `Guard.bindJoin_world_tracks`: the branches give back the world followed by some events. The rule
  keeps only that events are appended, so a contract that counts the events of joined branches, such
  as `events.length ≤ 6` after five `if`s that may each call an extern, is not proved. The admission
  hypothesis is simplified before `vcgen` and only the goals after it, so the calls in
  `Spec.bind_ite`'s hypotheses keep the arguments that the facts of `effectHyps` name.
- A function that calls an extern takes no exclusive slice or cursor, because its contract's results
  are a tuple whose types cannot name a parameter.

## Facts across calls, joins and loops

- A call of an effectful function gives back values its signature admits, `Spec.Holds` by
  `Effect.call_spec`. The triple of such a call says `Data.Admitted` of each value whose type has no
  `Data.Fits`, an opaque definition that `grind` treats as a fact. Without it a structure holding a
  `usize` could not pass from one effectful call to the next.
- A value a pure callee gives back carries no admission, because `f.spec` says nothing of it, and a
  structure built in the body has none either. So a structure holding a `usize`, lent to a pure
  function and then to an effectful one, is not admitted at the second call. Lifting this needs the
  invariant that every value of a run fits its type. The examples keep `usize` fields out of such
  structures or count with words.
- A join gives the code after it the hypothesis that names its result, in `f.keeps` as in `f.spec`,
  through `Guard.bind_ite_tracks` and `Guard.bindJoin_tracks`. The fact that an effectful call meets
  its postcondition asks only what `grind` can show after a join: the precondition, each size below
  `2^32`, and `Data.Admitted` of each value `Guard.Admits` reads as admitted. `mp_admitted_args`
  states this of the function's own arguments.
- A loop with an `invariant` clause is read with `Guard.runWith_tracks`, the clause and the tracked
  fact together. A loop that calls the world names `events` in its clause, the events since it
  began, and its invariant states that the world is the loop's first world followed by them. The
  conjuncts that name events come last, after an existential, and `f.keeps` drops them with
  `Guard.runWith_forget`, because `grind` took over fifteen minutes on a monitor's run there. A pure
  function's `keeps` reads a clause loop with `Guard.runWith_only`. The normal form does not read a
  loop's invariant, so any invariant is sound for it.
- A helper lent `&mut root` that calls an extern leaves goals on the injectivity of `Data.toVal`
  that `grind` does not prove, and a loop inside an arm of an `if` or `match` in an effectful step
  defeats the automation. So steps call externs in loops of their own bodies, set a status, and keep
  every loop a statement of the body. A loop that calls an extern with a computed index also leaves
  goals on the world, so output is copied to a buffer first.

## Extern contracts and the trust in them

- An extern's contract is an assumption about the world, never a fact about every oracle. `mp extern
  … ensures Q` defines `f.Assumption`, that an event of `f` answers as `Q` says, and the extern's
  triple gives `Q` only where the call's event meets it. A caller states the assumption over its
  events, as `Trace.Always f.Assumption events → …`. The trace corollary assumes the oracle meets
  every assumption of the program, `Link.OracleMeets`, and the ledger lists each contract, as
  DECISIONS 37 asks. A contract stated unconditionally would make every theorem about the program
  false of some oracle.
- A contract reads the result as a number, so an extern with a contract returns a word, a byte or
  `Unit`. A `usize` result would need a width.
- `p.Assumed` takes the contract of each extern whose class a class of `init` or `step` covers, as
  the capability check reads classes. `Tests/MetaTraceContract.lean` checks the covering.
- `mp build` writes the ledger at `path.ledger`. It does not list the classes a program grants.
  `doc/decisions.md` lists, under "Trust" and "Residual risks", what else the ledger lacks.

## Effect sets and capabilities

- A class is a dotted name, and a class covers each class whose name it begins, so `stdio` covers
  `stdio.out`. The index of `Cap c` is a string, because a string literal reduces to itself and a
  `Name` literal does not reduce to a form the elaborator reads reliably.
- An extern that declares no classes has the class of its own name and needs no capability. Only an
  extern that declares its classes is gated.
- Capabilities are parameters, `Cap c` or `&Cap c`, never kept in structures, arrays, pairs, enums
  or behind `&mut`. `mp program` grants `init` and `step` the tokens they take. Tokens are erased on
  the typed body after the linearity check, so nothing after the elaborator sees one, and a token
  does not change the reactor's signature. `FnDecl.caps` publishes them for callers' checks.
- A function's effect set is its declared one when it reaches the world, else the union of its
  callees'. A function that reaches no extern has the empty set whatever it declares, which keeps it
  pure with a normal form.
- `Core.Exp.eval_keeps` holds for any reflexive and transitive relation of worlds each call keeps,
  and `Core.Fn.meaning_appendsOnly` is the meaning of an effect set. No theorem states each
  function's effect set, because a class names externs across modules and a statement local to one
  module would need a classification of extern names its callees share.

## Event budgets

- A budget counts the events of one class, and an event is of class `c` when its extern lists `c`:
  the classes it declares and each prefix of them. An extern that declares no class lists its own
  name only, so a namespace is never a class.
- Budgets live in `FnDecl.budgets?`, which only the elaborator reads. The bound per reactor step is
  the larger of `init`'s and `step`'s, and the compile reads nothing of budgets, since an event is
  the same in Core and on the machine.
- A function publishes its declared budget for each class it declares and its inferred budget for
  every other class with an event, so a lookup reads zero exactly where a callee has no event.
- A generic function that reaches the world publishes no budget, and its callers publish none and
  refuse an `events` clause, because an instance's body is not checked against a budget.
- The program theorem assumes `Link.Checked`, that each function passes its check against one
  classification of externs and one budget per symbol. `mp def` proves each check as `f.events_le`.
  `Exp.iterate_le` bounds what a loop adds to any measure, for steps and events alike.

## Trace invariants and monitors

- The trace invariant of `mp program` is stated over the Lean root and the trace, with obligations
  `p.TraceObligations` over `init.Post` and `step.Post`, so it is proved as plain Lean.
  `Link.TraceObligations.ofReactor` reads it over Core values. Both `init` and `step` must be
  effectful. The clause `trace T` comes before `invariant I`.
- A protocol is a deterministic `Trace.Monitor` whose acceptance is closed under prefixes, in place
  of session types. The monitor's state is a function of the root, `Monitor.Conforms m view`, so it
  costs nothing at run time. A protocol whose state the root does not determine would keep it in a
  field.
- The automation does not compute a monitor over a body's events by `grind` alone, which reaches its
  limits after five or six events. `monitor_step` of `Meta/MonitorStep.lean` rewrites a run over
  known events into one step per event, and the dsimproc `reduceMonitorStep` unfolds the step of a
  constant monitor, leaving it folded elsewhere so that a run over an earlier call's events still
  matches that callee's postcondition. The automation of an effectful function runs it before
  `grind`, and `run_nil`, `run_cons` and `run_append` are `grind` equations. What a monitor reads of
  the root is given to `grind` by `attribute [local grind =] … in`.
- `grind` does not reduce a projection of a constructor applied to more arguments, and `(Monitor.mk
  s f).step = f` is not a valid pattern, so `simp` unfolds the step first.
- A clause over the length of a send's bytes made the automation of `echoOnce` run past ten minutes,
  so the UDP echo protocol reads events by their names only.

## Two-party protocols

- `Meta/TwoParty.lean` derives each party's protocol from one global monitor over `Msg`, a direction
  and a letter. `Monitor.comap` pulls a monitor back along a map that gives each letter as a list of
  the monitor's letters, or `none` to refuse it, so one bulk event stands for many bytes. A port
  reads an event as the letters it sends and receives, and `Monitor.project` takes the party's side.
  A port branches with `if`, since a `match` under `Option.map` stays folded.
- A party reads whatever the world answers, so its projection must accept every answer where it
  reads, or no program conforms for every oracle. The end of input and the close of output are
  different letters, `Chunk.eof` and `Chunk.close`, and the key-value protocol accepts `eof` to the
  client in every phase and `close` from the server only between frames.
- The coupling theorem needs three conditions: one party may send data in each state, `OneSpeaker`;
  no data passes after an end, `EndsFinal`; and each direction is delivered in order, `InOrder`.
  Then one view is a prefix of the other and the global monitor accepts the longer one,
  `project_coupled`. `InOrder` says nothing of time, and without one speaker it admits views in
  which each party receives a message sent only after its own receipt.
- The coupling of whole streams, ends included, is false for the key-value protocol: after the
  response to a quit, the server may close while the client sends another request, and
  `Tests/Programs/KvSession.lean` shows the monitor refuses both orders. So `kv_coupled` merges the
  bytes and leaves out the ends. A protocol in which one party alone may close in any state would
  need no such restriction.
- An effectful function may pass a structure to an extern call only if no pure call changed it
  first, so the client keeps its connection state in a `Conn` apart from the root.

## Guarded places

- A guard belongs to a type, an instance of `Guarded T` found by instance search, so a field's guard
  is its type's and two fields of one type cannot carry two relations. This keeps guards out of
  `MTy`, which every comparison of types reads. A structure is guarded field by field, a field after
  `frozen` by equality, and an array element by element.
- The checks apply only to places lent through `&mut`. A function's locals are built freely, because
  a value reaches a lent place only through a write that `guardedAssign?` or `scanGuarded` sees. A
  lent place holding guarded data is lent on only to an operation of its guard, to a function that
  publishes `keeps` for it, or to one that writes a frozen field.
- `f.keeps` is proved, not assumed, over the normal form, so Core and the compile are unchanged. Its
  proof is one `vcgen` run over a partial-correctness triple, with the invariant `Tracks.holds` for
  every loop and `Guard.bind_ite_tracks` across each join, so it is linear in the `if`s in sequence.
  `Tracks` relates every carried value of a lent place's type to that place, so a function that
  carries a local of the same type through a loop or a join publishes no `keeps`.
- An effectful function lent a guarded place publishes `f.keeps` over its effectful normal form,
  under the hypotheses of `f.spec`, and it holds whatever the world answers. The relation is
  conjoined last to the postcondition, and `f.spec` is proved from `f.keeps` with `Effect.post_and`.
  The proof reads each pure callee through `Guard.triple_of_spec`, its postcondition with its
  relation. A generic effectful function has no normal form, publishes nothing, and is never lent a
  guarded place.
- An enum's transition relation is checked in the normal form: `p := e` becomes `let old := p; let
  new := e; require Step old new; p := new`, an obligation of `f.spec`. A write-once cell is an enum
  whose first constructor has no payload, `mp guard T once`. There is no generic `Once T`, because a
  guard is an instance per type.
- A frozen field may be written by any function, published as `FnDecl.writesFrozen`, which callers
  inherit. `mp program` refuses a `step` that writes one, and for a guarded root proves
  `p.step_keeps`. For an effectful step, `p.StepKeeps` covers arguments by `Guard.Ready`, and
  `Runs.rel` and `Runs.recall` carry the relation along a run whatever the world answers. A run
  needs `Guard.Ready` at each step because the relation is proved only there, and a step keeps the
  root admitted through its own postcondition, which the run does not assume. A trace invariant
  reads the relation from `step.Post`, so a frozen field proves one without unfolding the step.
- Permutation-only slices are not built: a slice's final value is typed by the parameter's own
  value, which the guard's instance search does not reach.

## Failure atomicity

- `mp def atomic f` marks a function whose `err` leaves each exclusive parameter as it was,
  published as `FnDecl.atomic`. The check of `Meta/Atomic.lean` is a dataflow pass over the typed
  body that iterates to a fixpoint at each loop head. It is a filter and a source of hints, and the
  proof is the evidence: it gives `vcgen` one invariant per loop, so a wrong check leaves `f.atomic`
  unproved rather than proving something false, as the seeded bug of `Tests/MetaAtomic.lean` shows.
- The clause `∀ e, result = err e → p' = p ∧ …` is conjoined into `f.Post` and stated alone as
  `f.atomic`, proved first, and `f.spec` follows by `Atomic.post_and`. There is no `mp prove` for
  `f.atomic`; when the automation fails, `mp prove` proves the whole postcondition.
- An atomic function returns a `Result` and has an exclusive parameter. It takes no cursor, because
  a cursor's final window is not of its parameter's type. An exclusive slice gives the clause `s' =
  s.toVector`. A generic function that calls no extern may be atomic and publishes `keeps`; both
  statements bind the type and size parameters implicitly, and a caller reads them at the instance
  it calls.
- An effectful function may be atomic with the same clause. The world is not in it: an `err` may
  follow an event that already went out, and a caller that needs to know reads the trace contract.
- A call that lends an exclusive slice of a tracked place writes that place, so a return of `err`
  after it is refused by the check.
- An atomic function may lend a cut `&mut a[lo...<hi]` of an exclusive place to an atomic callee,
  which writes the place only on `ok`. On `err` the write-back is `a.toList.take lo ++ b.toList ++
  a.toList.drop hi` with `b = x.toVector`, and two rules of `Meta/AtomicRules.lean` let `grind` read
  `a' = a`: `Atomic.cut_restore`, whose pattern names the cut's end as a variable because `grind`
  folds `1 + 2` into `3`, and `Atomic.toList_injective` as a `grind inj` theorem, since a pattern
  over two arrays would fire on every pair.
- A structure field cannot be cut, `&mut b.data[lo...<hi]`, because a typed term slices only an
  array variable or a reference's array.
