# Language extensions

This document assesses fourteen language features against the frontend. For each feature it says
what the code has today, what adding the rest would take, roughly how large the work is, and
which stages of the compiler it reaches. It ends with a small set of general mechanisms that
would carry most of the features, ordered by value and cost. Everything beyond the description
of the present code is a proposal, and the code examples are sketches of proposed syntax that do
not compile today.

## The frontend as it stands

A Millipede program is a reactor, which keeps one persistent value called the root and calls
`step` on it again and again. `mp def` reads a function's body into a typed body of `Ex` and `St`
terms, which `Millipede/Meta/Ir.lean` defines, and builds two things from it: the Core term that
the compiler translates, and the normal form, an ordinary Lean function that proofs are about.
`f.denote_eq` proves that the meaning of the Core term is the normal form. Obligations are first
attacked by an interval analysis over the Core term and then by Lean's verification-condition
generator `vcgen` on the normal form.

The type of each typed term is an `MTy`, which keeps the Lean names of structures and enums,
while `MTy.core` gives the structural Core type and forgets those names. A distinction that lives
only in `MTy` therefore costs nothing after the elaborator, because Core, `lower`, the backend and
the correctness theorem never see it. The normal form is typed by the Lean types themselves, so
Lean checks the same distinction again in the normal form.

What a caller sees of a function is held in two records. `Core.Decl` in
`Millipede/Core/Decl.lean` is the data that the compile of a caller reads, which is the symbol,
the Core signature, the cost and stack bounds and an inline body. `FnDecl` in
`Millipede/Meta/Registry.lean` is the elaborator's record, which `declExt` publishes to importers.
It holds the `MTy` of each parameter and of the result, whether the function has an `ensures`
clause, its effect set, its capability parameters, and its generic parameters. The contract travels as the public
statements `f.Pre`, `f.Post` and `f.coreSpec`. A feature whose checks need more of a callee
extends `FnDecl` or the contract, and leaves `Core.Decl` alone unless the compile must act on it.

Three facts about the existing design recur in what follows.

- A partial operation carries an obligation that joins the function's safety statement
  `f.SafeGoal`, and its normal form, an `Op` of `Millipede/Meta/Ops.lean`, returns `none` when
  the obligation fails. A new kind of obligation needs only a new `Op` and a rule in the checker.
- `Core.Contract.ensures` in `Millipede/Core/Contract.lean` receives the world before a call and a
  `CallResult` that holds the world after it, but `elabContract` in `Millipede/Meta/Command.lean`
  lets a surface contract name only the parameters, `result` and the final values `p'`. A
  function that calls an extern, directly or through a callee, is `effectful` and has no normal
  form, and when it has no `ensures` its contract is `True`. `Examples/Upper.lean` and
  `Examples/Http.lean`, two examples that do I/O, state that their safety is not proved and are
  linked with `mp build … unproved`.
- `Headline.Holds.traces` in `Millipede/Link/Headline.lean` says that the machine's finite trace
  prefixes are exactly the source reactor's, and `Headline.Statement` claims this for every
  oracle. A property of the source's traces that is closed under prefixes therefore holds of the
  machine's traces with no new proof about any pass.

The following table lists parts of the language that the features build on, with what Core and
the surface have of each. The rows for slices, double borrows, `Slots`, units and capability
tokens are in DESIGN.md, and the other two are needs that this document identifies.

| part of the language | in Core | in the surface |
|---|---|---|
| slices `&a[lo...<hi]` | `Ty.slice`, `Exp.slice`, `Exp.len` | `&[T]`, `&mut [T]` and cursors, in `Meta/Slice.lean`, `Tests/MetaSlice.lean` |
| double borrow `&mut (a[i], a[j])` | `Exp.borrow2` | absent |
| `Slots T n` | `Ty.slots`, its layout and encoding | absent |
| units `Q u` | not needed | `Q u` and `Measure` in `Meta/Units.lean`, checked by `Meta/Quantity.lean` |
| user-declared linear types | the `linear` flag of `Ty.struct` and `Ty.enum` | `deriving Linear, Data` sets the flag |
| user types with parameters | not needed, since types are structural | type indices, which `MTy.core` erases |
| capability tokens for `init` | not needed, since tokens are erased | `Cap c` in `Meta/Cap.lean`, checked and erased by `Meta/Capability.lean` |

## Features expected to exist

### Structures and enums

Structures and enums are both present. `deriving Data`, in `Millipede/Meta/Derive.lean`, gives a
Lean structure an instance whose Core type is `Ty.struct` with the fields in declaration order,
and an inductive an instance whose Core type is `Ty.enum` with one payload per constructor.
`mtyOfExpr` in `Millipede/Meta/Check.lean` reads them as `MTy.struct` and `MTy.enum`, and a body
builds them with `⟨…⟩` or a constructor and takes an enum apart with `match`, which becomes
`Exp.matchEnum`. `Result`, pairs and `Arr` are built in. `Tests/Meta.lean` covers an enum `Kind`
and a structure `Depth`, and every example's root is a structure.

A constructor of several fields has the structure of its fields as its Core payload, and a
pattern binds each field. A user type may take parameters, which are type indices, described
under typestate below, but not a type parameter whose fields depend on it, so `Pair α β` cannot be
declared. A field of a parent that `extends` embeds is read by its own name. `Tests/MetaIndices.lean`
covers both.

The algebraic types have three limits. An enum has at least two constructors. Comparison with
`==` applies only to scalars, because `compare` in `Meta/Check.lean` requires a scalar operand,
so an enum is told apart only by `match`. DESIGN.md forbids a type that contains itself, and
`mtyOfExpr` has no check that refuses one with a message.

### One-shot accessors and scoped iterators

Accessors and loops over the elements of an array exist, and generators do not. References are
second class, as Hylo's are, which means that a reference can be passed down but never stored or
returned. A reference is made by `&p` or `&mut p` and held by a parameter or a `let`.
`Compile/Abi.lean` refuses a result that is or holds a reference, and `Compile/Check.lean` refuses
building a structure, array or enum that holds one. The normal form treats an `&mut` argument as
an extra result and writes it back after the call.

Both rest on one idea, a place alias, which is a name that the elaborator replaces by a place
wherever it is used, so the Core term and the normal form of a use are those of the place written
out, and nothing past the elaborator changes. `Meta/Place.lean` holds the aliases and
`Meta/Accessor.lean` declares accessors, and `Tests/MetaPlaceA.lean` and `Tests/MetaPlace.lean`
cover both, the second from another module.

An accessor is an `inline` function whose result is a reference and whose body is a place of one
of its reference parameters.

```lean
mp def inline cell (p : &mut Pool) (k : usize) requires k < 8 : &mut UInt64 := &mut p.cells[k]
```

A use `cell (&mut r.pool) i` stands for the place `r.pool.cells[i]`, which the caller reads,
assigns or borrows in place, and the accessor makes no Core function. It is an `inline` function
whose published inline body is its place, which its declaration record `FnDecl` holds, so an
importing module expands the accessor one module at a time. The precondition `cell.Pre` is an obligation of each statement that
uses the accessor, which the normal form tests and the Core term leaves out, so a use inside one
branch of an `if` expression needs it on both branches, while an `if` statement keeps it to its
own. The place's indices are value parameters, each used once, or numerals, and a place of a
parameter passed by value is refused, because a reference to it would outlive the call. A use of
an accessor whose result is `&T` is never written.

A loop over the elements of an array binds a place alias for each element. The loop
`for x in &mut a do x := x +% 1` is checked as `for i in 0...<n do a[i] := a[i] +% 1`, whose index
obligation the interval analysis discharges, and in `for x in a` or `for x in &a` the element is
not written. The indices of `a` are numerals or variables bound by `let`, so `x` names one element
throughout an iteration, as a C pointer to it would. The same form serves slices, bounded by the
slice's length, and would serve the full cells of a `Slots` row with a test of each cell.

A generator would be a function that yields a place or a value from inside its loops, and a loop
over a generator would run its own body at each yield.

```lean
mp def fullCells (p : &mut Pool8) : yields &mut UInt64 := do
  for i in 0...<8 do
    if p.full[i] then yield &mut p.cells[i]

mp def bumpAll (p : &mut Pool8) : Unit := do
  for c in fullCells (&mut p) do
    c := c +% 1
```

The elaborator would build the caller's Core term by expanding the generator's body with the
loop body at each yield, binding the yielded place as the alias the element loop binds, which is
sound because every loop is bounded and no reference outlives the loop. The cost of the expansion
is the generator's own plus the loop body's times the number of yields, both known before the
program runs. The generator would publish its body, as an accessor publishes its place, and the
typed body would need a `yield` statement. The proof is the hard part, because DESIGN.md has a
caller's proof use each callee's contract instead of its body. The generator's normal form would
therefore be a Lean fold, `g.fold init step`, whose specification takes a loop invariant, as the
specifications `vcgen` uses for `forIn` do. The caller's normal form would call the fold, and
`denote_eq` of the caller would need a theorem, proved once per generator, that the expanded Core
code agrees with the fold for every body that agrees with its step. This is about 1500 to 2500
lines and the hardest item of this document, though it stays in the elaborator and in lemmas about
Core.

### Linear values and moves

Moves of linear values are present, while a value is copied unless its type contains a `Result`.
`Compile/Borrow.lean` checks that each linear value is used exactly once on every path. Reading,
passing, returning or matching on a linear variable moves it, both branches of an `if` must move
the same variables, a loop may not move a linear variable bound outside it, and `x := f x` refills
a moved variable. `Compile/Check.lean` refuses discarding a linear value, and
`Tests/FrontCheck.lean` checks that seeded breaches of these rules are refused.

A user type is declared linear by `deriving Linear, Data`, which sets the flag of its Core type,
and the flag reaches the signature in `Core.Decl`, so an importer sees it. Reading a field of a
variable whose structure is declared linear, or reading a linear field, takes the variable apart:
the variable is used up and each linear field must be read once, which is what
`let ⟨a, b⟩ := x` does. `let old := replace p e` moves the value out of the place `p` and writes
`e` there in the same statement, so a linear value kept in a part of a structure or behind a
reference is taken out and the part keeps a value. Any other move out of a part, and an
assignment that would drop a linear part, is refused. `Meta/Linear.lean` checks these rules on
the typed body, with messages that name the variables, and `Compile/Borrow.lean` checks them again
on the Core term. `Tests/MetaIndices.lean` refuses seeded breaches, and `Examples/Tokens.lean`
keeps a linear token in a reactor's root and spends one at each step. Making every user type
linear unless it is declared copyable would change only the default in `Meta/Derive.lean`, and it
is a decision for the owner.

One rule of the calling convention matters for linear values. DECISIONS 23 refuses a by-value
parameter wider than one word, so a wide linear value can be passed only by `&mut` and never
changes owner at a call. Linear values that move between functions are therefore small handles,
with their data kept in an arena or in the root, which suits every feature below.

## Features expected not to exist

### Trace observations in contracts

Core has the means and the surface does not use them. `Core.Contract.ensures` takes the world
before a call and the result after it, which holds the world after, and `Exp.eval_world` in
`Core/SemProofs.lean` proves that a run only appends events to the world. A surface contract
names no world, an `effectful` function has no normal form for `vcgen` to work on, and its
obligations are left to the interval analysis or to `mp prove` on the Core term.

The plan has three parts. A contract would name `trace`, the events before the call, and
`events`, the events the call appends, so that the world after the call is `trace ++ events`. A
postcondition then reads as follows, where `Writes fd bytes events` is a Lean predicate saying
that the events write those bytes to `fd`, and `badText` is a Lean constant holding the 28 bytes
of the response.

```lean
mp def writeBad (unused : UInt64) ensures Writes 1 badText events : Unit := do
  for i in 0...<28 do
    let _ := writeByte 1 badText[i].toUInt64
```

An `effectful` function would get a normal form in a monad that keeps the world as state and
takes the oracle as a parameter, in which an extern call appends its event. Its specification
would then be proved by `vcgen` as a pure function's is, and its `denote_eq` through its typed
term, extended to extern calls. An extern may declare a contract over
its event and answer, which is an assumption about the world. DECISIONS 37 puts every assumption
stronger than the weakest world model in the ledger, the list of trusted assumptions the compiler
writes next to each executable, so each extern contract becomes a ledger entry. Last, `mp program`
would take an invariant over the root and the trace, and a corollary of `Headline.Holds.traces`
in `Link` would carry a prefix-closed trace invariant to the machine.

This piece makes a function that does I/O provable at all, and four other features build on it,
so it carries the most value. It is about 1500 to 2500 lines, mostly in the elaborator,
`Millipede/Meta/`, plus about 100 lines in `Link`. The risk is the
automation of `denote_eq` through extern calls. Core's semantics, the passes and `Core.Decl` are
unchanged, and the contract of an imported function reaches a caller as `g.coreSpec`, whose
`ensures` would mention the events.

Status: built. An effectful function with an `ensures` clause has the normal form
`f ctx world xs`. Its calls of the world are `Effect.call`, which is Core's own call of the callee
(`Millipede/Meta/Effect.lean`). Its contract is `Effect.spec`, and its `ensures` may name `trace`,
`events` and `width`. `mp def` proves the function's `denote_eq`, `spec`, `safe` and `contract`.
An effectful function without `ensures` gets the contract `ensures True`, and so a normal form. A
call of a Millipede function is read through `g.coreSpec` (`Effect.call_triple`). A call of an
extern is read through `e.triple`, which `mp extern` proves once: the call appends one event of
the extern's name. An extern may state `ensures Q` over a result of a word, a byte or `Unit`,
which defines the assumption `e.Assumption` about its events. The triple gives `Q` where the event
meets the assumption, and `mp build` lists the contract in the ledger it writes beside the
executable. `mp program ... trace T` states a trace invariant over the root and the trace, and
`p.TraceObligations`, which the program proves from the contracts of `init` and `step` under
`p.Assumed`. `Link.Headline.Holds.prefixTraces_of_invariant` carries a property that the invariant
gives, closed under prefixes, to the machine's traces of an oracle that meets the assumptions.
`Link.Headline.Holds.prefixTraces_of` in `Millipede/Link/Traces.lean` is the corollary of
`Headline.Holds.traces`. `upperStep`, `writeNumber`, `multiStep`, `genStep` and the line server of
`Millipede/Examples/LineServer.lean` carry trace contracts, and `Millipede/Tests/MetaEffect.lean`
and `MetaTraceContract.lean` test them. An effectful function lent a guarded place publishes
`f.keeps` and carries the relation in its postcondition, and one marked `atomic` leaves its
exclusive parameters unchanged on `err` while the world may have advanced, which
`Millipede/Examples/ConnB.lean` and `Millipede/Tests/MetaEffectRelation.lean` use.

### Temporal properties of traces

Temporal properties are absent, and they would be a library over trace contracts. Every property
the headline theorem carries is a property of finite prefixes, so the operators worth having are
the past-time ones, "always", "previously" and "since", evaluated on a list of events. Each
formula is a predicate on `List Event` that is closed under prefixes. A formula used as a program
invariant would be maintained by a monitor, an automaton whose state is kept in the root, and
ghost data would let the monitor cost nothing at run time. Liveness cannot be proved of a
reactor, which may be stopped at any step and whose oracle may withhold input, but a response
within one step is a safety property because every step is bounded. The library is about 300 to
600 lines.

Status: built as `Millipede/Meta/Trace.lean`, with `Always`, `Eventually`, `Until`, `Calls` and
`PrefixClosed`, the past-time `Previously`, `Since` and `Historically` with their rules for one
more event, and the lemmas that `simp` and `grind` use in contracts. A monitor is
`Trace.Monitor`, described under session types below; its state is a function of the root, so it
costs nothing at run time without ghost data.

### Typestate

DECISIONS 5 says that typestate changes only on owned values, and that a protocol spanning
reactor steps is stated as the refinement of a machine. A state is carried by a type index, an
argument of a user type that `mtyOfExpr` records in the type's `TyHead`, reduced, and that
`MTy.core` erases, and the handle is linear. The following functions of `Tests/MetaIndices.lean`
open, close and finish a door.

```lean
inductive DoorState where
  | opened
  | closed

structure Door (state : DoorState) where
  handle : UInt64
  deriving Linear, Data

mp def closeDoor (d : Door .opened) : Door .closed := do
  let ⟨h⟩ := d
  ⟨h⟩
```

Two types are equal when their indices reduce to the same term, every index has one Core type,
and `deriving Data` gives one instance for every index. A wrong state is a type error in the
elaborator and again in Lean's check of the normal form, where `Door .opened` is a real Lean
type. `FnDecl` publishes the indices inside the `MTy` of each parameter, so an importer checks its
calls against them, and `Core.Decl` is unchanged. An index must be known before the program runs,
so a function generic over a state is refused. Across reactor steps the root would hold an enum
with one constructor per state, and a step would take it out with `replace` and recover the
static state with `match`.

A typestate is a static discipline and proves nothing on its own about the world. When the
states stand for a resource outside the program, such as a file, the guarantee worth having is a
trace property, for instance that `close` is called only on an open handle. Trace contracts state
it, and the typestate discharges their obligations.

### Refinement types

Refinement inside data is present as ghost data, which `Millipede/Meta/Ghost.lean` implements. A
field of a `deriving Data` structure whose type is a proposition takes no space, and a refinement
type is an `abbrev` of a Lean `Subtype` of a Millipede type, whose proposition is its field
`property`, so one mechanism gives both refinement types and structure invariants. The following
types are from `Millipede/Tests/GhostA.lean`.

```lean
abbrev NonZero := {d : UInt64 // d ≠ 0}

structure Buf where
  data : Arr UInt64 16
  len : usize
  cap : usize
  capOk : cap ≤ 16
  lenOk : len ≤ cap
  deriving Data
```

`mtyOfExpr` leaves the proposition fields out of `MTy.struct` and reads a refinement type as a
structure of one field, `val`, so Core and every stage after it see only data. Building a value is
a partial operation whose obligation is the proposition. The normal form calls the structure's
checked constructor `T.mk?`, which `deriving Data` makes from `Op.ghost`, or `Op.refine` for a
refinement type, and either returns `none` when the proposition fails. Assigning a field that a
proposition mentions builds the value again through the same constructor, so the invariant is
checked at every update, while assigning any other field keeps the proofs as they are.

Where a value is used, its proposition is a fact. `deriving Data` tags each ghost field that
mentions a data field for `grind`, as Lean tags `Subtype.property`, so the automation of `mp def` uses the invariant of every
value whose fields a goal mentions. A refined parameter adds its proposition to the callee's
precondition with no new code, because `f.coreSpec` quantifies over Lean values of the parameter
types, and a caller in another module therefore sees the invariant through the declaration. The
same invariant bounds the sizes in a structure that a caller passes, which the proof of the call
needs. `Millipede/Tests/Ghost.lean` calls the functions of `GhostA` from another module and checks
that a construction that breaks an invariant leaves its obligation unproved. The bump arena of
`Millipede/Lib/Bump.lean` keeps its count of cells handed out within the arena by a ghost field,
so none of its operations states that bound as a precondition.

The `?` form, which would test a decidable proposition at run time and return a `Result`, is
absent. A body writes the test as an `if` whose condition the proof of the obligation uses, as
`nonZero` in `GhostA` does.

### Units of measure

DECISIONS 6 fixes the design of units: declared dimension tags with scales, erased before Core,
with no dimension algebra and no unit polymorphism. A program wants to say that a value counts
one category of thing at one scale, and to be refused when it mixes two, and it does not want the
exponents of a physics system, in which a length divided by a time is a speed.

A quantity `Q u` of `Meta/Units.lean` is a word tagged with a unit, a `Measure` that holds a
dimension and the number of base units in one of this unit. The program declares its dimensions
and units as Lean data, as `Tests/MetaIndices.lean` does.

```lean
inductive Dim where
  | time
  | bytes

abbrev ns : Measure Dim := ⟨.time, 1⟩
abbrev us : Measure Dim := ⟨.time, 1000⟩
abbrev KiB : Measure Dim := ⟨.bytes, 1024⟩
abbrev kB : Measure Dim := ⟨.bytes, 1000⟩

mp def usToNs (t : Q us) requires t.val.toNat ≤ 18446744073709551 : Q ns := Q.conv t

mp def deadline (now : Q ns) (timeout : Q us) requires timeout.val.toNat ≤ 18446744073709551 :
    Q ns := now +% usToNs timeout
```

The unit is a type index, so `Q ns` and `Q us` are different types whose Core type is the
structure of one `UInt64`. `Meta/Quantity.lean` lets `+`, `-`, `%` and the comparisons take two
quantities of one unit, scales a quantity by a plain number, and divides two quantities of one
unit into a plain number. Adding a `Q ns` to a `Q us` is refused, and so is comparing a `Q KiB`
with a `Q kB`, whose dimensions agree and whose scales do not. Multiplying two quantities is
refused, which is the absence of a dimension algebra. `Q.conv` converts to the unit its context
expects by the exact factor between the scales: from a coarse unit to a fine one it multiplies,
with the usual obligation that the product fits, and from a fine unit to a coarse one it divides,
which rounds down. A conversion between dimensions, or between scales that do not divide one
another, is refused.

Units reach a caller through the declaration. The `MTy` of each parameter and of the result holds
its unit, so `FnDecl` publishes it, and `Core.Decl` is unchanged. The contract statements are over
the Lean values of the parameter types, so a contract mentions `t.val` and reads it in the unit of
`t`. Typestate, the indices of capability tokens and information-flow labels erase a type index in
the same way, and unit polymorphism, which a label-generic function also needs, is deferred as
DECISIONS 6 says.

### Session types

Session types are absent. A Millipede program is one sequential participant, and the only way it
talks to a peer is an extern call, so its side of a protocol is the sequence of extern events it
makes.

A global type and its endpoint projections can be ordinary Lean data in a library. A global type
lists the messages among the roles, and projecting it gives each role a local type, which is an
automaton over events with a predicate `Local.Accepts : Local → List Event → Prop` that is closed
under prefixes. A program conforms when its trace is accepted by its role's local type, which is a
program invariant over the trace, stated and proved with trace contracts. Because the property is
closed under prefixes, `Headline.Holds.traces` carries it to the machine. The protocol's state
lives in the root, as DECISIONS 5 asks of a protocol that spans steps.

A static style is available on top of this. An endpoint would be a linear handle indexed by its
local type, `Chan l`, and each send or receive would consume a `Chan l` and give back the
handle of the continuation, with a receive returning an enum of the branches. That is typestate
with the local type as the index. The library is about 600 to 1200 lines and needs trace
contracts and type indices. Deadlock freedom of the whole system follows from the theory of
multiparty session types only when every participant conforms, and proving that theory in Lean
would take a further 1500 lines or more, which no program needs in order to prove its own
conformance.

Status: built as a monitor library rather than session types. A protocol is a deterministic
`Trace.Monitor` over events, whose `Accepts` is closed under prefixes (`accepts_prefixClosed`). A
program conforms when a function of its root gives the monitor's state after the trace so far,
`Monitor.Conforms`, which it states as the trace invariant of `mp program`, and `Monitor.gives`
reads that as acceptance. `Millipede/Examples/LineServer.lean` proves that a line server conforms
to the protocol of `LineProto.lean`, a greeting, one reply per line and a closing message, and
`lineServer_conforms` carries this to the machine. The automation of `mp def` steps a monitor over
the events of each path with `monitor_step` of `Millipede/Meta/MonitorStep.lean`, so the contract
of `act` in `Millipede/Examples/KvServer.lean`, which states the monitor's run over one action, is
proved without a lemma about the monitor. A global protocol of two parties is a monitor over
directed messages, and `Monitor.project` of `Millipede/Meta/TwoParty.lean` gives each party's
monitor along a port that reads its events as sends and receipts. The key-value server's protocol
is the server's projection of `kvGlobal`, and `Examples/KvClient.lean` proves a client conforms to
the client's. `project_coupled` merges the data of two conforming traces over an in-order channel
into a transcript the global monitor accepts, where one party speaks at a time, and `kv_coupled` of
`Examples/KvSession.lean` is its instance. Protocols of more than two parties and typed channels
are not built.

### Capabilities

DESIGN.md calls for capability tokens, which the status below describes. The plan for them
follows.

Two pieces would give static capabilities, both in the elaborator. The first is an effect set.
Each `mp extern` would name a class, such as `stdout` or `net`, and `effectful` would become the
set of classes a function reaches through its callees, published in `FnDecl`, with an optional
`effects [stdout]` clause that the checker holds the body to. The second is a capability token, a
value of type `Cap c` that no Millipede code can construct.

```lean
mp extern c "net_send" send (cap : &Cap .net) (b : UInt64) : UInt64

mp def srvInit (r : &mut Root) (net : Cap .net) : Unit := do
  r.net := net
```

`mp program` would mint the tokens it grants and pass them to `init`, which keeps them in the root,
and a function could use an extern only when it is passed a token of the extern's class. A token
takes no space, and the elaborator would erase token parameters before Core, so the C convention
of an extern is unchanged. Finer authority is an index on the class, such as `Cap (.write 1)` for
writing to standard output only, with the extern's precondition tying its argument to the index.
A token that may be used once is linear.

The meaning of an effect set is a trace property, that every event a call appends is a call of an
extern in the set. A generalisation of `Exp.eval_world` would prove it once for every term over
Core's semantics as it is. Effect sets are about 150 to 300 lines, tokens about 300 to 500, and
the lemma about Core about 100 to 200. A token is a type index with no constructor, and the set
of granted classes belongs in the ledger.

Status: built, except the ledger entry and a theorem per function. `FnDecl.effects` is the effect
set, and `mp def … effects [c]` declares one, which `effectSet` in
`Millipede/Meta/Capability.lean` holds the callees to. An extern declares its classes with the
same clause, and a class covers the classes whose names it begins. `Cap "c"` of
`Millipede/Meta/Cap.lean` is a linear token, held as a parameter `Cap c` or `&Cap c`, which
`mp program` grants to `init` and `step` and `Cap.narrow` attenuates; `eraseCaps` checks that a
function holds a token for each gated extern it calls and erases tokens before Core. The index is
a string, `Cap "stdio.out"`. `Core.Fn.meaning_appendsOnly` in `Millipede/Core/SemProofs.lean` is
the meaning of an effect set, an instance of `Core.Exp.eval_keeps`, the generalisation of
`Exp.eval_world`. `Millipede/Examples/CapUpper.lean` is a reactor whose `step` alone holds tokens,
run by `scripts/test-examples.sh`, and `Millipede/Tests/MetaCaps.lean` tests attenuation, effect
sets and the refusals.

### Information-flow control

DECISIONS 14 makes information-flow labels part of the language's design, to be built after the
compiler's skeleton.

Labels fit the mechanism that carries units, a type index that the elaborator checks and erases
before Core. A value of type `Labeled ℓ T` would hold a `T` whose label `ℓ` is
drawn from a lattice that the program declares as a Lean type with a decidable order and a join.
An extern declares the labels of its arguments and result, which say what an observer of the
world may see.

```lean
mp extern c "read_key" readKey (slot : UInt64) : Labeled .secret UInt64
mp extern c "send" send (b : Labeled .public UInt64) : UInt64
```

The checker would track the label of each expression and the label of the control path, so a
branch on a secret makes every assignment and extern call under it secret, and it would refuse a
flow to a lower label. Releasing information would be an explicit `declassify`, and trusting input
an explicit `endorse` on the dual lattice of integrity, and each can be made to require a
capability token. The labels of a function's parameters and result are part of its `MTy`s, so
`FnDecl` publishes them and an importer checks its calls against them. A function generic over a
label is checked once, and since labels are erased, all its instances share one body.

A checker in the elaborator alone is about 500 to 800 lines. The guarantee that justifies it is
noninterference, which says that two runs whose arguments agree on their public parts, against
oracles that give equal answers to equal public calls, give traces whose public parts agree.
Proving that once requires the checker to run on Core with a label for each variable, as the
borrow checker runs on Core, and a theorem over Core's semantics of about 2000 to 3500 lines.
Core's semantics, `lower` and the backend do not change. Because the headline theorem gives the
machine exactly the source's traces under every oracle, noninterference of the source carries to
the machine's traces with no further proof. It does not carry to timing, which the next section
covers.

Noninterference of a function without externs can be stated today as a Lean theorem about its
normal form, such as `∀ s₁ s₂ p, f s₁ p = f s₂ p`. Such a statement relates two runs, and
contracts speak of one, so it does not compose across modules, which is why the checker is the
mechanism worth building.

Status: built, with noninterference proved over Core. `Labeled`, `LabelLattice`, `Secrecy`,
`Trust`, `declassify` and `endorse` are in `Millipede/Meta/Labeled.lean`. `checkLabels` of
`Millipede/Meta/Label.lean` checks each `mp def`, including functions generic over label
variables, which callers instantiate, and publishes the labels in `FnDecl.labels`. The labels go
on to Core, and the compile checks each function's body again over Core in
`Millipede/Compile/LabelCheck.lean`, against its callees' published labels.
`Millipede.LabelSound.statement` proves that a function this check accepts noninterferes, given
that its callees do. A slice parameter's length is public whatever its elements' label, and so is
the length of a slice of one at public bounds, so `Millipede/Examples/Aead.lean` releases no
length, and only `putCipher` and `tagHolds`, which release a byte of ciphertext and whether a
tag holds, are trusted rather than checked. Functions that release are trusted. `Millipede/Tests/MetaLabels.lean` and
`Millipede/Tests/LabelCheck.lean` test the refusals, and `Millipede/Examples/CtB.lean` refuses a
key passed to an extern that sends. `doc/decisions.md` describes the design under "Labels II" and
"Public lengths of slices".

### Constant-time code

Constant-time enforcement is a special case of information flow. Constant-time
code is code whose branch conditions, loop bounds, array indices and operands of variable-latency
instructions do not depend on secrets. With labels in place it is the same checker with these four
extra sinks, about 200 to 400 more lines. The list of variable-latency operations belongs to the
target, since x86-64's `div` takes a time that depends on its operands.

Cost bounds do not subsume it. A cost bound is an upper bound on instructions, and constant time
is the equality of the instructions and memory addresses of two runs that differ only in secrets.
At the source this equality can be proved once over Core, which counts one step for each node it
evaluates, as `Exp.eval_steps_le` in `Core/Cost.lean` uses. On the machine it cannot be derived
from `Headline.Holds.steps`, which bounds instructions from above. A machine-level guarantee needs
every pass to preserve a trace of branches and addresses, which reaches `Lower.Statement`,
`Linearize.correct`, `Backend.runFn_sound` and the selection proof of each target, an effort of
several thousand lines. The cheaper course is the source check, plus a test that runs the machine
model on pairs of secrets and compares instruction counts and addresses, with the preservation
listed in the ledger as a trusted assumption.

Status: built at the source, as `set_option mp.constantTime true`. The check refuses secret
branch conditions, loop bounds, indices, slice bounds and operands of `ctVariableLatency`, the
union of the targets' `Toolchain.variableLatency`. `Millipede/Examples/CtA.lean` holds
`ctSelect`, `ctIsZero`, `rotl32` and a constant-time byte comparison, each generic over its label
and written once, and the ChaCha20 block function, and `CtB.lean` a tag check that
uses them across the module boundary. The test on pairs of secrets runs Core's semantics rather
than the machine model and compares step counts, and the preservation is not in the ledger.

### Derived serialisation

Core specifies the encoding that a serialiser needs, and no Millipede code computes it.
`Core/Layout.lean` defines `Ty.encode`, the bytes of a value of any type that holds no reference
or slice, and `Ty.decode`, which returns `none` when the bytes hold no value, such as a `Bool` byte
above 1 or an enum tag out of range. `Ty.encode_roundTrip` and `Layout.roundTrip` in
`Core/LayoutProofs.lean` prove that decoding an encoding gives the value back.

A derive handler would generate, for each `deriving Data, Wire` type, two `mp def`s. One would
write the value's bytes into an `Arr UInt8 N`, and the other would read bytes and return `ok v`
exactly when `Ty.decode` gives `v`, and `err` otherwise. The wire format would be the 64-bit
layout, with padding written as zero, so a `usize` takes eight bytes on every target. Each
generated function would state its agreement with `Ty.encode` or `Ty.decode` as its `ensures`, so
the round trip of the generated code follows from the round trip proved in Core, and `mp def`
proves each agreement through its typed term. Decoding into a refined type would also
test the decidable proposition, so a decoded value meets its invariant. `Ty.decode` ignores
padding, so two inputs can decode to one value, and a canonical format would also check that
padding is zero.

The work is about 800 to 1500 lines, all in the elaborator and a library. The reader would take a
cursor over the input, as the parsers of `Examples/CursorA.lean` do, so it reads a value from the
middle of a buffer and gives back a window that only narrows. DECISIONS 14 says that
parsers of untrusted input are derived from format descriptions, and a type's own layout is one
such description, so this would be built as the first producer of format descriptions, which
later descriptions of variable-length formats extend.

### Record extension and subtyping

Record extension is partial, through C's idiom of an embedded structure. `mtyOfExpr` reads a
structure's fields with Lean's `getStructureFields`, which lists the parent of a structure
declared with `extends` as a field `toParent`. A `Pixel` that extends `Point` is therefore laid
out with its `Point` first, and `&mut q.toPoint` is a reference to it that any function taking
`&mut Point` accepts. `applyMember` looks a field up among the direct fields and then among the
parents', so `q.x` reads `q.toPoint.x`, which `Tests/MetaIndices.lean` covers.

Width subtyping on references without an embedded parent would reach Core, because a call copies
the whole target of an `&mut` in and out and `Ty.admitsPassed` checks it against the parameter's
type, so a longer structure would not fit. Row polymorphism would need interfaces for generic functions, which do not exist, and would
compile one instance per row. The embedded parent avoids both changes.

## Synthesis

Most of the fourteen features are instances of six general mechanisms. The following table lists
them in the recommended order, which weighs the features each one carries against its cost. The
sizes are the sums of the estimates above.

| mechanism | carries | stages reached | size in lines |
|---|---|---|---|
| type indices, declared linearity, destructuring and `replace` | typestate, session endpoints, units of measure, the indices of tokens and labels | elaborator, linearity check | built, `Tests/MetaIndices.lean` |
| effectful normal forms and trace contracts | trace observations, temporal properties, session conformance, extern assumptions | elaborator, a corollary in `Link` | 1600 to 2600 |
| proposition fields as obligations | refinement types, structure invariants, validated decoding | elaborator, normal form | built, without validated decoding |
| effect sets and capability tokens | static capabilities, attenuation | elaborator, a lemma about Core | built, `Tests/MetaCaps.lean` |
| place aliases | accessors, element iteration, later generators | elaborator | built, `Tests/MetaPlace.lean`, and 1500 to 2500 for generators |
| a label checker over Core | information flow, constant time at the source | elaborator, a statement about Core | built in the elaborator, `Tests/MetaLabels.lean`, and 2000 to 3500 for the proof |

Type indices, built first because four other features need them, carry typestate and units of
measure. Trace contracts come second because they carry the most, and because without them a
function that calls an extern has no normal form on which to prove its contract. Proposition
fields, which are DESIGN.md's ghost data, are built. Effect sets and tokens are cheap once the
first two exist. Place aliases are built at their first two levels, and generators can wait for a
program that needs them. The label checker comes last because its value lies in its
noninterference proof, which is the largest single proof here.

Some work sits outside the six mechanisms because it uses them and adds no mechanism of its own.
It is the session library, 600 to 1200 lines, the temporal library, 300 to 600, derived
serialisation, 800 to 1500, whose reader would take a cursor. The lookup of parent fields,
constructors with several fields, and slices and cursors are built.

None of the six changes Core's semantics, `lower`, the later intermediate forms Flat and Lin, the
backend, objects, the linker or the headline theorem. Each one's checks run on one module at a
time, from what `FnDecl` and the contract statements publish. The additions to a declaration are
the indices and labels inside its `MTy`s, its effect set, the place an accessor names, and the
trace terms of its contract. Three changes would reach the middle and back end, and the plan
avoids each of them: constant time on the machine needs every pass to preserve a leakage trace,
width subtyping without an embedded parent needs calls to copy a longer value than the
parameter's type, and moving a wide linear value into a call needs a convention that DECISIONS 23
refuses.
