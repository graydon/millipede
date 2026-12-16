# Language extensions

This document assesses fourteen language features against the frontend. For each feature it says
what the code has today, what adding the rest would take, roughly how large the work is, and
which stages of the compiler it reaches, and a status line closes each feature with what is built
and where the reference manual, `doc/REFERENCE.md`, describes it. A code example of a feature that
is not built is a sketch of proposed syntax. The document ends with the six general mechanisms
that carry most of the features.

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

What a caller sees of a function is held in two records. `Core.Decl` in `Millipede/Core/Decl.lean`
is the data that the compile of a caller reads, which is the symbol, the Core signature, the cost
and stack bounds and an inline body. `FnDecl` in `Millipede/Meta/Registry.lean` is the elaborator's
record, which `declExt` publishes to importers. It holds the `MTy` of each parameter and of the
result, whether the function has an `ensures` clause, its effect set, its capability parameters, and
its generic parameters. The contract travels as the public statements `f.Pre`, `f.Post` and
`f.coreSpec`. A feature whose checks need more of a callee extends `FnDecl` or the contract, and
leaves `Core.Decl` alone unless the compile must act on it.

Three facts about the existing design recur in what follows.

- A partial operation carries an obligation that joins the function's safety statement
  `f.SafeGoal`, and its normal form, an `Op` of `Millipede/Meta/Ops.lean`, returns `none` when
  the obligation fails. A new kind of obligation needs only a new `Op` and a rule in the checker.
- `Core.Contract.ensures` in `Millipede/Core/Contract.lean` receives the world before a call and a
  `CallResult` that holds the world after it. A function that calls an extern, directly or
  through a callee, is `effectful`, and its normal form takes the world, so its contract may name
  the events the call appends.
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
| user types with parameters | placeholders that an instance fills, `Core.Ty.inst` | type indices, which `MTy.core` erases, and the type and size parameters of generic structures |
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
pattern binds each field. A user type may take type indices, described under typestate below, and
type and size parameters that its fields name, as `Vec T n` of `Millipede/Lib/Vec.lean` does. A
field of a parent that `extends` embeds is read by its own name, which `Tests/MetaIndices.lean`
covers.

The algebraic types have three limits. An enum has at least two constructors. Comparison with
`==` applies only to scalars, because `compare` in `Meta/Check.lean` requires a scalar operand,
so an enum is told apart only by `match`. DESIGN.md forbids a type that contains itself, and
`mtyOfExpr` has no check that refuses one with a message.

Status: built, described under "Structures and enums" and "Generic structures" in the manual.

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

A use `cell (&mut r.pool) i` stands for the place `r.pool.cells[i]`, which the caller reads, assigns
or borrows in place, and the accessor makes no Core function. It is an `inline` function whose
published inline body is its place, which its declaration record `FnDecl` holds, so an importing
module expands the accessor one module at a time. The precondition `cell.Pre` is an obligation of
each statement that uses the accessor, which the normal form tests and the Core term leaves out, so
a use inside one branch of an `if` expression needs it on both branches, while an `if` statement
keeps it to its own. The place's indices are value parameters, each used once, or numerals, and a
place of a parameter passed by value is refused, because a reference to it would outlive the call. A
use of an accessor whose result is `&T` is never written.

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

Status: accessors and loops over elements are built, described under "Accessors" and "Loops over the
elements of an array" in the manual. Generators are deferred by the triage of `EXTENSIONS_PLAN.md`,
because index loops over containers cover iteration, and the container examples showed that the hard
part of a loop is its invariant, which a generator does not remove.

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
on the Core term. `Tests/MetaIndices.lean` refuses seeded breaches, and `Examples/Small/Tokens.lean`
keeps a linear token in a reactor's root and spends one at each step. Making every user type
linear unless it is declared copyable would change only the default in `Meta/Derive.lean`, and it
is a decision for the owner.

One rule of the calling convention matters for linear values. DECISIONS 23 refuses a by-value
parameter wider than one word, so a wide linear value can be passed only by `&mut` and never
changes owner at a call. Linear values that move between functions are therefore small handles,
with their data kept in an arena or in the root, which suits every feature below.

Status: built, described under "Linear types" in the manual.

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

Status: built, described under "Externs", "Effectful functions" and "Programs" in the manual. An
effectful function has the normal form `f ctx world xs` of `Millipede/Meta/Effect.lean`, its
`ensures` may name `trace`, `events` and `width`, and `mp def` proves its `denote_eq`, `spec`,
`safe` and `contract`. An extern's `ensures Q` over a result of a word, a byte or `Unit` defines the
assumption `e.Assumption`, which the ledger lists. `mp program … trace T` states a trace invariant
that the program proves from the contracts of `init` and `step`, and
`Link.Headline.Holds.prefixTraces_of_invariant` carries what it gives, closed under prefixes, to the
machine's traces of an oracle that meets the assumptions. The line server and the key-value server
use them, and `Millipede/Tests/MetaEffect.lean` and `MetaTraceContract.lean` test them.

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

Status: built in `Millipede/Meta/Trace.lean`, described under "Temporal properties and monitors" in
the manual. It has `Always`, `Eventually`, `Until`, `Calls` and `PrefixClosed`, and the past-time
`Previously`, `Since` and `Historically` with their rules for one more event. A monitor's state is a
function of the root, so it costs nothing at run time without ghost data.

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

Status: built on type indices, described under "Type indices" in the manual.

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
mentions a data field for `grind`, as Lean tags `Subtype.property`, so the automation of `mp def`
uses the invariant of every value whose fields a goal mentions. A refined parameter adds its
proposition to the callee's precondition with no new code, because `f.coreSpec` quantifies over Lean
values of the parameter types, and a caller in another module therefore sees the invariant through
the declaration. The same invariant bounds the sizes in a structure that a caller passes, which the
proof of the call needs. `Millipede/Tests/Ghost.lean` calls the functions of `GhostA` from another
module and checks that a construction that breaks an invariant leaves its obligation unproved. The
bump arena of `Millipede/Lib/Bump.lean` keeps its count of cells handed out within the arena by a
ghost field, so none of its operations states that bound as a precondition.

The `?` form, which would test a decidable proposition at run time and return a `Result`, is
absent. A body writes the test as an `if` whose condition the proof of the obligation uses, as
`nonZero` in `GhostA` does.

Status: built as ghost data, described under "Ghost data and refinement types" in the manual. The
`?` form is open.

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
`t`. Typestate and the indices of capability tokens erase a type index in the same way.

Status: built, described under "Units of measure" in the manual. Unit polymorphism is deferred, as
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

Status: built as a monitor library, described under "Temporal properties and monitors" in the
manual. A protocol is a deterministic `Trace.Monitor` whose acceptance is closed under prefixes,
and a program conforms when a function of its root gives the monitor's state after the trace so
far, `Monitor.Conforms`, which it states as its trace invariant. The line server of
`Millipede/Examples/Servers/LineServer.lean` conforms to its protocol on the machine, and the key-value
server of `KvServer.lean` to its own whatever the client sends. The automation steps a monitor over
each path's events with `monitor_step`, so the key-value server's proof needs no lemma about its
monitor. A global protocol of two parties is a monitor over directed messages, and
`Monitor.project` of `Millipede/Meta/TwoParty.lean` gives each party's monitor along a port that
reads its events as sends and receipts. The key-value server's protocol is the server's projection
of `kvGlobal`, `Examples/Kv/KvClient.lean` proves a client conforms to the client's, and
`project_coupled` merges the data of two conforming traces over an in-order channel into a
transcript the global monitor accepts where one party speaks at a time, with `kv_coupled` of
`Examples/Kv/KvSession.lean` its instance. Protocols of more than two parties, a language of global
types and typed channels are not built.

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

Status: built, described under "Effect sets" and "Capability tokens" in the manual, except a ledger
entry for the granted classes and a theorem stated for each function. `FnDecl.effects` is the effect
set, which `effectSet` in `Millipede/Meta/Capability.lean` holds the callees to, and a class covers
the classes whose names it begins. `Cap "c"` of `Millipede/Meta/Cap.lean` is a linear token indexed
by a string, which `mp program` grants to `init` and `step`, `Cap.narrow` attenuates and `eraseCaps`
erases before Core. `Core.Fn.meaning_appendsOnly` in `Millipede/Core/SemProofs.lean` is the meaning
of an effect set. `Millipede/Examples/Small/CapUpper.lean` is a reactor whose `step` alone holds tokens,
and `Millipede/Tests/MetaCaps.lean` tests attenuation, effect sets and the refusals.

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

Status: built, described under "Labels and constant time" in the manual, with noninterference proved
for each function over Core. `checkLabels` of `Millipede/Meta/Label.lean` checks each `mp def`,
including functions generic over label variables, and the compile checks each body again over Core
in `Millipede/Compile/LabelCheck.lean` against its callees' published labels.
`Millipede.LabelSound.statement` proves that a function this check accepts noninterferes when its
callees do. A slice parameter's length is public whatever its elements' label, so the four functions
of `Millipede/Examples/Crypto/Aead.lean` are checked, and only two helpers that release a byte of
ciphertext and whether a tag holds are trusted. Three parts are open. A function that releases with
`declassify` or `endorse` is trusted rather than checked, no theorem states noninterference for a
whole program, and a slice of a secret local array has a secret length over Core, whose check sees
no types.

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

Status: built at the source as `set_option mp.constantTime true`, described under "Constant-time
mode" in the manual. The check refuses secret branch conditions, loop bounds, indices, slice bounds
and operands of `ctVariableLatency`, the union of the targets' `Toolchain.variableLatency`.
`Millipede/Examples/Crypto/CtA.lean` holds constant-time helpers, each generic over its label and written
once, and the ChaCha20 block function, and `CtB.lean` a tag check that uses them from another
module. A theorem of constant time is open. The test on pairs of secrets runs Core's semantics and
compares step counts, and the preservation to the machine is not in the ledger.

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
cursor over the input, as the parsers of `Examples/Features/CursorA.lean` do, so it reads a value from the
middle of a buffer and gives back a window that only narrows. DECISIONS 14 says that
parsers of untrusted input are derived from format descriptions, and a type's own layout is one
such description, so this would be built as the first producer of format descriptions, which
later descriptions of variable-length formats extend.

Status: cut by the triage of `EXTENSIONS_PLAN.md`. Real formats are not Millipede's layout in
memory, with its padding and eight-byte `usize`, and format code uses byte-order fields, bitfields
and cursors, which are built. A language of format descriptions may grow from bitfield layouts.

### Record extension and subtyping

Record extension is partial, through C's idiom of an embedded structure. `mtyOfExpr` reads a
structure's fields with Lean's `getStructureFields`, which lists the parent of a structure
declared with `extends` as a field `toParent`. A `Pixel` that extends `Point` is therefore laid
out with its `Point` first, and `&mut q.toPoint` is a reference to it that any function taking
`&mut Point` accepts. `applyMember` looks a field up among the direct fields and then among the
parents', so `q.x` reads `q.toPoint.x`, which `Tests/MetaIndices.lean` covers.

Width subtyping on references without an embedded parent would reach Core, because a call copies the
whole target of an `&mut` in and out and `Ty.admitsPassed` checks it against the parameter's type,
so a longer structure would not fit. Row polymorphism would need interfaces for generic functions,
which do not exist, and would compile one instance per row. The embedded parent avoids both changes.

Status: partly built. Embedded parents are described under "Structures and enums" in the manual, and
width subtyping and row polymorphism are open.

## Synthesis

Most of the fourteen features are instances of six general mechanisms, which the following table
lists in the order they were recommended, weighing the features each carries against its cost.
All six are built, and the last column gives what of each is still open.

| mechanism | carries | stages reached | status |
|---|---|---|---|
| type indices, declared linearity, destructuring and `replace` | typestate, units of measure, the indices of tokens | elaborator, linearity check | built, `Tests/MetaIndices.lean` |
| effectful normal forms and trace contracts | trace observations, temporal properties, protocol monitors, extern assumptions | elaborator, a corollary in `Link` | built, `Tests/MetaEffect.lean` |
| proposition fields as obligations | refinement types, structure invariants | elaborator, normal form | built, without the `?` form |
| effect sets and capability tokens | static capabilities, attenuation | elaborator, a lemma about Core | built, without a ledger entry for granted classes |
| place aliases | accessors, element iteration | elaborator | built, `Tests/MetaPlace.lean`, with generators deferred |
| a label checker over Core | information flow, constant time at the source | elaborator, labels in Core's declarations, a check in the compile | built, with noninterference proved for each function and constant time without a theorem |

The work that uses these mechanisms and adds none of its own has these statuses. The temporal
library is built, the monitor library replaces session types, derived serialisation is cut, and
the lookup of parent fields, constructors with several fields, and slices and cursors are built.

None of the six changes Core's semantics, `lower`, the later intermediate forms Flat and Lin, the
backend, objects, the linker or the headline theorem. Each one's checks run on one module at a
time, from what `FnDecl`, `Core.Decl` and the contract statements publish. Three changes would
reach the middle and back end, and each is avoided: constant time on the machine needs every pass
to preserve a leakage trace, width subtyping without an embedded parent needs calls to copy a
longer value than the parameter's type, and moving a wide linear value into a call needs a
convention that DECISIONS 23 refuses.
