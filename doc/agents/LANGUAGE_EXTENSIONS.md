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
clause, whether it is `effectful`, and its generic parameters. The contract travels as the public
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

Several parts of the language that the features build on are absent from the surface, although
Core has some of them. The rows for slices, double borrows, `Slots`, units and capability tokens
are in DESIGN.md, and the other two are needs that this document identifies.

| part of the language | in Core | in the surface |
|---|---|---|
| slices `&a[lo...<hi]` | `Ty.slice`, `Exp.slice`, `Exp.len` | `Meta/Ops.lean` declares the syntax `&[T; n]`, and `checkType` refuses it |
| double borrow `&mut (a[i], a[j])` | `Exp.borrow2` | absent |
| `Slots T n` | `Ty.slots`, its layout and encoding | absent |
| units `Q u` | absent, and not needed | absent, and no code tags a number with a dimension or a scale |
| user-declared linear types | the `linear` flag of `Ty.struct` and `Ty.enum` | `deriving Data` and `MTy.core` always set the flag to `false` |
| user types with parameters | not needed, since types are structural | `mtyOfExpr` accepts a user type only when it is applied to no arguments |
| capability tokens for `init` | absent | `reactorFn` in `Meta/Program.lean` requires the signature `(&mut R) → Unit` |

## Features expected to exist

### Structures and enums

Structures and enums are both present. `deriving Data`, in `Millipede/Meta/Derive.lean`, gives a
Lean structure an instance whose Core type is `Ty.struct` with the fields in declaration order,
and an inductive an instance whose Core type is `Ty.enum` with one payload per constructor.
`mtyOfExpr` in `Millipede/Meta/Check.lean` reads them as `MTy.struct` and `MTy.enum`, and a body
builds them with `⟨…⟩` or a constructor and takes an enum apart with `match`, which becomes
`Exp.matchEnum`. `Result`, pairs and `Arr` are built in. `Tests/Meta.lean` covers an enum `Kind`
and a structure `Depth`, and every example's root is a structure.

The algebraic types have four limits. An enum has at least two constructors and each takes at
most one field, so a constructor with several fields takes a structure. A user type applied to
arguments is refused, so neither `Door s` nor `Pair α β` can be declared. Comparison with `==`
applies only to scalars, because `compare` in `Meta/Check.lean` requires a scalar operand, so an
enum is told apart only by `match`. DESIGN.md forbids a type that contains itself, and
`mtyOfExpr` has no check that refuses one with a message. Constructors with several fields are
sugar that the elaborator could expand into a payload structure, about 100 to 200 lines in
`Meta/Check.lean` and `Meta/Derive.lean`. Accepting user types with parameters is the main piece
of typestate, below.

### One-shot accessors and scoped iterators

Neither exists. References are second class, as Hylo's are, which means that a reference can be
passed down but never stored or returned. A reference is made by `&p` or `&mut p` and held by a
parameter or a `let`. `Compile/Abi.lean` refuses a result that is or holds a reference, and
`Compile/Check.lean` refuses building a structure, array or enum that holds one. The normal form
treats an `&mut` argument as an extra result and writes it back after the call. No function can
hand its caller a reference into its argument, and there is no `yield`. The only loop runs over a
range, and `Meta/Check.lean` refuses `for` over anything else.

The three things Hylo offers here can be built in increasing order of cost. All three would rest
on one idea, a place alias, which is a name that the elaborator replaces by a place path
wherever it is used.

An accessor would be an `inline` function whose result is a reference and whose body is a place
of its parameters.

```lean
mp def inline cell (p : &mut Pool8) (k : usize) requires k < 8 ∧ p.Owns k : &mut UInt64 :=
  &mut p.cells[k]
```

At a call `cell (&mut r.pool) k`, the elaborator would substitute the place `r.pool.cells[k]`, and
the precondition would join the caller's obligations as any callee's does. The declaration would
carry the place as a `Core.Place` over the parameters, beside the contract, as an `inline`
function publishes its body. Core would never see an accessor, so nothing past the elaborator
changes. The work is about 300 to 500 lines in `Meta/Check.lean`, `Meta/Registry.lean` and
`Meta/Command.lean`.

Iteration over the elements of an array would bind a place alias for each element. The loop
`for x in &mut a do x := x +% 1` would become `for i in 0...<n do a[i] := a[i] +% 1`, whose index
obligation the interval analysis can discharge. The same form would serve slices once the surface
has them, and the full cells of a `Slots` row with a test of each cell. It is about 150 to 250
lines of elaborator code and changes nothing else.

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
loop body at each yield, which is sound because every loop is bounded and no reference outlives
the loop. The cost of the expansion is the generator's own plus the loop body's times the number
of yields, both known before the program runs. The generator would publish its body, as an
`inline` function does. The proof is the hard part, because DESIGN.md has a caller's proof use
each callee's contract instead of its body. The generator's normal form would therefore be a Lean
fold, `g.fold init step`, whose specification takes a loop invariant, as the specifications
`vcgen` uses for `forIn` do. The caller's normal form would call the fold, and `denote_eq` of the
caller would need a theorem, proved once per generator, that the expanded Core code agrees with
the fold for every body that agrees with its step. This is about 1500 to 2500 lines and the
hardest item of this document, though it stays in the elaborator and in lemmas about Core.
Accessors and element iteration cost about a third as much and cover most uses.

### Linear values and moves

Moves of linear values are present, while a value is copied unless its type contains a `Result`.
`Compile/Borrow.lean` checks that each linear value is used exactly once on every path. Reading,
passing, returning or matching on a linear variable moves it, both branches of an `if` must move
the same variables, a loop may not move a linear variable bound outside it, and `x := f x` refills
a moved variable. `Compile/Check.lean` refuses discarding a linear value, and
`Tests/FrontCheck.lean` checks that seeded breaches of these rules are refused.

The only linear types in the surface are `Result` and the aggregates that contain one.
`Ty.isLinear` honours the `linear` flag of a structure or enum, but no surface form sets it, and
the only linear structure the code builds is `keyTy`, which `Tests/FrontCheck.lean` writes
directly in Core. The keys of `Lib/Pool.lean` are plain sizes, kept apart by the contracts of
`Owns`, `alloc` and `free`. A linear value also cannot be moved out of a field, an element or a
reference's target, which the checker refuses with "a linear value cannot be moved out of a part
of a variable or a reference", and an assignment to such a part is refused because it would drop
the old value. So the linear part of a structure cannot be taken out, and a linear value kept in
the root can be borrowed but never consumed.

Completing linearity takes three small pieces, all in the elaborator and the linearity check. A
declaration form such as `deriving Data, Linear` would set the flag through `MTy`, about 50 to 150
lines, and the flag reaches the signature in `Core.Decl`, so an importer sees it. A destructuring
`let ⟨a, b⟩ := x` would move the whole of `x` and bind its fields. A replacement
`let old := replace p e` would move the value out of the place `p` and write `e` in the same
statement, which is also how an arena would take a value out of a cell. These two are new rules
in `Compile/Borrow.lean` over existing Core terms, about 200 to 400 lines with their tests.
Making every user type linear unless it is declared copyable would change only the default in
`Meta/Derive.lean`, and it is a decision for the owner.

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
would then be proved by `vcgen` as a pure function's is, and its `denote_eq` by the symbolic
evaluation of `Meta/Denote.lean` extended to extern calls. An extern may declare a contract over
its event and answer, which is an assumption about the world. DECISIONS 37 puts every assumption
stronger than the weakest world model in the ledger, the list of trusted assumptions the compiler
writes next to each executable, so each extern contract becomes a ledger entry. Last, `mp program`
would take an invariant over the root and the trace, and a corollary of `Headline.Holds.traces`
in `Link` would carry a prefix-closed trace invariant to the machine.

This piece makes a function that does I/O provable at all, and four other features build on it,
so it carries the most value. It is about 1500 to 2500 lines, mostly in `Meta/Normal.lean`,
`Meta/Denote.lean` and `Meta/Command.lean`, plus about 100 lines in `Link`. The risk is the
automation of `denote_eq` through extern calls. Core's semantics, the passes and `Core.Decl` are
unchanged, and the contract of an imported function reaches a caller as `g.coreSpec`, whose
`ensures` would mention the events.

Status: built, except the extern contracts and the invariant of `mp program`. An effectful
function with an `ensures` clause has the normal form `f ctx world xs`. Its calls of the world
are `Effect.call`, which is Core's own call of the callee (`Millipede/Meta/Effect.lean`). Its
contract is `Effect.spec`, and its `ensures` may name `trace`, `events` and `width`. `mp def`
proves the function's `denote_eq`, `spec` and `contract`, and `mp_safe` proves its `safe`. When
`mp_safe` stops, `f.spec` and `f.denote_eq` prove `safe` instead. An effectful function without
`ensures` keeps the contract `True` and has no normal form, because the proofs about one cost
more than its safety. A call of a Millipede function is read through `g.coreSpec`
(`Effect.call_triple`). A call of an extern is read through `e.triple`, which `mp extern` proves
once: the call appends one event of the extern's name. `upperStep`, `writeNumber`, `multiStep`
and `genStep` of `Millipede/Examples/` carry trace contracts, and `Millipede/Tests/MetaEffect.lean`
tests them. `Link.Headline.Holds.prefixTraces_of` in `Millipede/Link/Traces.lean` is the
corollary of `Headline.Holds.traces`. `Semantics.Invariant.prefixTraces_always` derives a
property of every event of the source's traces from a state invariant.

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
`PrefixClosed`, and the lemmas that `simp` and `grind` use in contracts. No monitor in the root
is generated yet.

### Typestate

Typestate is absent. DECISIONS 5 says that typestate changes only on owned values, and that a
protocol spanning reactor steps is stated as the refinement of a machine. Nothing in the code
carries a state in a type, because a user type cannot take an argument.

Typestate would need a linear handle, which the pieces proposed for linear values provide, and a
type index, an argument of a user type that the elaborator compares and `MTy.core` erases.

```lean
inductive DoorState where
  | opened
  | closed

structure Door (state : DoorState) where
  handle : UInt64
  deriving Data, Linear

mp def close (d : Door .opened) : Door .closed := do
  let ⟨h⟩ := d
  let _ := closeRaw h
  ⟨h⟩
```

`mtyOfExpr` would accept a structure applied to arguments that are not Millipede types, record
them as indices in `MTy.struct`, compare them by definitional equality, and give the same Core
type for every index. `deriving Data` would give one instance for every index. A wrong state is
then a type error in the elaborator and again in Lean's check of the normal form, where
`Door .opened` is a real Lean type. Across reactor steps the root would hold an enum with one
constructor per state, and a step would take it out with `replace` and recover the static state
with `match`. The work is about 250 to 400 lines in `Meta/Check.lean`, `Meta/Ir.lean` and
`Meta/Derive.lean`. `FnDecl` publishes the indices inside the `MTy` of each parameter, and
`Core.Decl` is unchanged.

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

Units are absent, although DECISIONS 6 fixes their design: units are declared dimension tags with
scales, erased before Core, with no dimension algebra and no unit polymorphism. A search of
`Millipede/Meta`, `Millipede/Compile/Check.lean` and `Millipede/Core` finds no type that tags a
number with a category. Every quantity is a bare `UInt64` or `usize`, so a duration in nanoseconds
and one in milliseconds, or a size in kibibytes and one in kilobytes, are the same type and add
without complaint. The word "units" in `Meta/Program.lean` means the compiled units of a program.
The phrase in the information-flow item that labels use the mechanism fixed for units therefore
points at DECISIONS 6 alone, and no code implements that mechanism yet.

The need is small. A program wants to say that a value counts one category of thing at one scale,
and to be refused when it mixes two. It does not want the exponents of a physics system, in which
a length divided by a time is a speed. A quantity would be a number tagged with a dimension and a
scale, both declared by the program as Lean data.

```lean
inductive Dim where
  | time
  | bytes

structure Measure where
  dim : Dim
  perBase : Nat

abbrev ns : Measure := ⟨.time, 1⟩
abbrev ms : Measure := ⟨.time, 1000000⟩
abbrev KiB : Measure := ⟨.bytes, 1024⟩
abbrev KB : Measure := ⟨.bytes, 1000⟩

structure Q (u : Measure) where
  val : UInt64
  deriving Data

mp def deadline (now : Q ns) (timeout : Q ms) requires timeout.val ≤ 18446744073709 : Q ns :=
  ⟨now.val +% (msToNs timeout).val⟩
```

The scale `perBase` is the number of base units, the smallest of the dimension, in one of this
unit. `Q u` is a type index of the kind that typestate needs, so `mtyOfExpr` would record `u` in
`MTy.struct`, `MTy.core` would give every `Q u` the Core type of a `UInt64`, and the elaborator
would check that the two operands of `+`, `-` and a comparison have equal indices. Adding a `Q ns`
to a `Q ms` is then a type error, and so is adding a `Q KiB` to a `Q KB`, whose dimensions agree
and whose scales do not. Multiplying a quantity by a plain number, and dividing two quantities of
one unit to get a plain number, are allowed, and multiplying two quantities is refused, which is
the absence of a dimension algebra. Because `u` is erased, no Core term, pass or machine
instruction differs from the same program over bare words.

A conversion is an ordinary `mp def` with an exact factor.

```lean
mp def msToNs (t : Q ms) requires t.val ≤ 18446744073709 : Q ns :=
  ⟨t.val * 1000000⟩
```

The multiplication carries the usual obligation that the result fits, which becomes a
precondition that the caller must meet, and the checked form `*?` returns a `Result` for a caller
that cannot meet it. Going from a fine unit to a coarse one divides, loses the remainder, and so
rounds down, which the program sees in the function's body. The elaborator could generate both
directions from two declarations, so that a factor is written once, and could refuse a conversion
between units of different dimensions. No new `Op` is needed, because the arithmetic is the
existing arithmetic.

Units reach a caller through the declaration. The `MTy` of each parameter and of the result holds
its unit, so `FnDecl` publishes it, and an importer checks its calls against the published
signature with no knowledge of the callee's body. `Core.Decl` is unchanged. The contract
statements `f.Pre` and `f.Post` are over the Lean values of the parameter types, which are the
`Q u` structures, so a contract may mention `t.val` and be read in the unit of `t`. A unit
declared in one module and used in another is an ordinary public Lean definition, and in the
normal form `Q ms` is a distinct Lean type, so Lean checks the same distinction again.

The work is about 250 to 450 lines. About 100 to 200 of them are the equality test of indices in
the arithmetic and comparison rules of `Meta/Check.lean` and the refusal of a product of two
quantities, and the rest are the library of units, the conversion generator and tests that seeded
mix-ups of scales are refused. It depends on type indices and on nothing else. Typestate, the
indices of capability tokens and information-flow labels erase a type index in the same way, so
units should be built on that one mechanism, with a rule for which operations accept two indices,
and not as a separate tag. Unit polymorphism would need a function generic over an index, which a
label-generic function also needs, and it is deferred as DECISIONS 6 says.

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

### Capabilities

Capabilities are absent, although DESIGN.md calls for capability tokens. Any function may call
any extern it can name, `reactorFn` gives `init` no parameter but the root, and the only record of
effects is the Boolean `FnDecl.effectful`, which `mp def` computes from the callees.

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

### Information-flow control

Information-flow control is absent. DECISIONS 14 makes information-flow labels part of the
language's design, to be built after the compiler's skeleton.

Labels fit the mechanism that DECISIONS 6 fixes for units, a tag on a type that the elaborator
checks and erases before Core. A value of type `Labeled ℓ T` would hold a `T` whose label `ℓ` is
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

### Constant-time code

Constant-time enforcement is absent, and it is a special case of information flow. Constant-time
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
proves each agreement by its usual symbolic evaluation. Decoding into a refined type would also
test the decidable proposition, so a decoded value meets its invariant. `Ty.decode` ignores
padding, so two inputs can decode to one value, and a canonical format would also check that
padding is zero.

The work is about 800 to 1500 lines, all in the elaborator and a library. It needs slices in the
surface before it can read a value from the middle of an input buffer. DECISIONS 14 says that
parsers of untrusted input are derived from format descriptions, and a type's own layout is one
such description, so this would be built as the first producer of format descriptions, which
later descriptions of variable-length formats extend.

### Record extension and subtyping

Record extension is partial, through C's idiom of an embedded structure. `mtyOfExpr` reads a
structure's fields with Lean's `getStructureFields`, which lists the parent of a structure
declared with `extends` as a field `toParent`. A `Pixel` that extends `Point` would therefore be
laid out with its `Point` first, and `&mut q.toPoint` would be a reference to it that any function
taking `&mut Point` accepts. No test covers this. A parent's own fields are not reached, because
`applyMember` looks a field up only among the direct fields, so `q.x` is refused where Lean reads
`q.toPoint.x`.

Looking fields up through parents, and flattening a constructor's fields, is about 50 to 150 lines
in `Meta/Check.lean`, with nothing past the elaborator. Width subtyping on references without an
embedded parent would reach Core, because a call copies the whole target of an `&mut` in and out
and `Ty.admitsPassed` checks it against the parameter's type, so a longer structure would not fit.
Row polymorphism would need interfaces for generic functions, which do not exist, and would
compile one instance per row. The embedded parent avoids both changes.

## Synthesis

Most of the fourteen features are instances of six general mechanisms. The following table lists
them in the recommended order, which weighs the features each one carries against its cost. The
sizes are the sums of the estimates above.

| mechanism | carries | stages reached | size in lines |
|---|---|---|---|
| type indices, declared linearity, destructuring and `replace` | typestate, session endpoints, units of measure, the indices of tokens and labels | elaborator, linearity check | 750 to 1400 |
| effectful normal forms and trace contracts | trace observations, temporal properties, session conformance, extern assumptions | elaborator, a corollary in `Link` | 1600 to 2600 |
| proposition fields as obligations | refinement types, structure invariants, validated decoding | elaborator, normal form | built, and validated decoding waits for slices |
| effect sets and capability tokens | static capabilities, attenuation | elaborator, a lemma about Core | 550 to 1000 |
| place aliases | accessors, element iteration, later generators | elaborator | 450 to 750, and 1500 to 2500 for generators |
| a label checker over Core | information flow, constant time at the source | elaborator, Core checks, a theorem about Core | 700 to 1200 unproved, and 2000 to 3500 for the proof |

Type indices come first because they are small and four other features need them, units of measure among them. Trace contracts
come second because they carry the most, and because without them a function that calls an extern
has no normal form on which to prove its contract. Proposition fields, which are DESIGN.md's ghost
data, are built. Effect sets and tokens are cheap once the
first two exist. Place aliases are cheap at their first two levels, and generators can wait for a
program that needs them. The label checker comes last because its value lies in its
noninterference proof, which is the largest single proof here.

Some work sits outside the six mechanisms because it uses them and adds no mechanism of its own.
It is the session library, 600 to 1200 lines, the temporal library, 300 to 600, derived
serialisation, 800 to 1500, which follows slices into the surface, the lookup of parent fields,
50 to 150, and constructors with several fields, 100 to 200.

None of the six changes Core's semantics, `lower`, the later intermediate forms Flat and Lin, the
backend, objects, the linker or the headline theorem. Each one's checks run on one module at a
time, from what `FnDecl` and the contract statements publish. The additions to a declaration are
the indices and labels inside its `MTy`s, its effect set, the place an accessor names, and the
trace terms of its contract. Three changes would reach the middle and back end, and the plan
avoids each of them: constant time on the machine needs every pass to preserve a leakage trace,
width subtyping without an embedded parent needs calls to copy a longer value than the
parameter's type, and moving a wide linear value into a call needs a convention that DECISIONS 23
refuses.
