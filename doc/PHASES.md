# Phases in Millipede

This note is for a reader who has built conventional compilers but not one embedded in a proof
assistant. A phase distinction is a boundary between stages of a program's life across which
information is added, erased or hidden, as types are checked at compile time and gone at run time.
Millipede keeps the boundary between compile time and run time, but it has more phases than a
conventional compiler, and they sit in different places. The language is embedded in Lean, its
programs carry proofs, and its compiler is itself a Lean program that Lean runs, so Lean's own
phases and Millipede's are interleaved. The note follows a program through those phases, says which
tool runs each, and says what crosses each boundary, including how the typed terms carry their
invariants in their types.

Each section ends with a table of the definitions it names and the files that hold them.

## Values, terms and the kernel

A Millipede function is written in Lean with the command `mp def`, and it exists in several forms.
Its Core term is a value of Millipede's own term language, which the compiler translates, and which
carries types as data that a separate pass checks. Its typed term is a second form of the same body,
indexed by types, from which the proof that the two forms agree starts. Its normal form is an
ordinary Lean function that proofs about the program are about, and its contract is the `requires`
and `ensures` clauses that callers rely on. Below Core the compiler works in two languages of
untyped machine words, Flat and Lin. A program is a reactor, a root value that a function `init`
sets up once and a function `step` updates again and again, and it reaches the outside world only
through extern calls, which are system calls and calls of C functions.

A Lean process holds two kinds of data that a conventional compiler keeps apart. An elaborator turns
source into the terms of a logic, and Lean's elaborator and Millipede's, the code behind `mp def`,
are Lean programs compiled to native code that run while a module is built. Their data are values,
which this note places at the meta level, as the literature on staged languages does. Among those
values are terms, values of the type `Expr` that represent Lean expressions, at the object level.
The kernel takes `Expr` values alone, checks them, and keeps those it accepts as constants in the
environment, Lean's table of declarations, which Lean saves for each module in `.olean` files.

The kernel is the one trusted part of Lean, and a proof is a term like any other. Lean's elaborator,
its tactics such as `simp`, and Millipede's elaborator only propose terms, which the kernel accepts
or refuses. The kernel checks that each term is well typed, so a proof proves its statement and a
definition has its declared type. Where the term is a proof of a theorem that relates the input and
the output of a translation, as the theorem that a function's Core term agrees with its normal form
does, the arrangement is that of translation validation, in which an untrusted translator produces a
certificate that a small checker validates. Millipede's back end uses the arrangement of a verified
compiler instead, whose passes are Lean functions proved correct once and then run as native code.

The toolchain ships programs that check declarations again outside the process that built them.
`leanchecker` replays a module's constants through Lean's kernel, and `nanoda_bin` is an independent
checker that reads the files `leanexport` writes, and the repository's scripts run none of them.
Such a check covers constants alone, so it would not cover the values that Millipede keeps in
environment extensions, as described below.

Three evaluators run in a Lean process. The kernel's reduction rewrites a term to a term, and two
terms are equal by definition when it reduces them to the same form, so `rfl` and `decide` are
checked by it and it is how the logic computes. The elaborator has a reduction of its own, `whnf`,
`reduce`, `simp` and `isDefEq`, which also rewrites terms, faster and untrusted, so a proof never
rests on it. Compiled code runs values to values, and it is trusted as far as Lean's compiler is,
together with Lean's runtime and the primitives that Lean's library implements outside Lean, such as
arithmetic on large numbers through GMP. Millipede adds no such primitive of its own.

A metaprogram moves between values, `Syntax`, `Expr` and constants, and Lean gives it an operator
for each crossing.

```
 values of the metaprogram          code as data                  the environment
 ─────────────────────────          ────────────                  ───────────────
                                    Syntax
 meta program ── `(…), $x ───────▶    │
                                      │ elaborate
                                      ▼
 meta program ── mkApp ──────────▶  Expr ────── kernel check ──────▶ constant
                                    ▲  │  │                          kernel reduction,
 info.body : Core.Fn ── toExpr ─────┘  │  │                          term to term:
                                       │  │                          rfl, decide
 a number ◀── reduce, read the ────────┘  │
              literal                     └── delaborate ──▶ Syntax, for display

 a value ◀── evalConst: run a constant's compiled code ──── constant;
                                                            Millipede does not use it
```

`Syntax` is the parser's trees. A metaprogram builds syntax with a quotation `` `(…) `` and splices
a piece into it with `$x`, as Lisp's backquote and comma do. Elaboration turns syntax into an
`Expr`, and a metaprogram can also build an `Expr` directly with constructors such as `mkApp`. `mp
def` does both. It writes the normal form and the statements of the function's theorems as quoted
commands, and it adds `f.core`, `f.sig` and the contract as `Expr` values it builds itself, as the
translation builds a typed term. `toExpr` lifts a value of the running program into a term that
denotes it, as Template Haskell's `lift` and MetaOCaml's cross-stage persistence do, and Millipede
lifts a function's Core term into `f.core` and a module's interface into `M.interface`.

A value comes back from a term in one way in Millipede. When `mp def` needs a number known before
the program runs, an array length, a loop bound or a declared cost, it elaborates the term, reduces
it with the elaborator's reduction, and reads the literal off the result. `reduceStatic` first
refuses a term that reaches the body of a Millipede function, so a number in one function's
declaration cannot depend on another function's body. Millipede does not use `evalConst`, which runs
a constant's compiled code. The values that one module's elaboration hands to another's, the
declaration records and the compiled units, travel in environment extensions, which the `.olean`
stores as values and the kernel never checks.

Each representation is typed in its own way, and the same Millipede program can be well typed at one
level and unchecked at another.

| representation | how it is typed | what checks it |
|---|---|---|
| a value of the meta level, such as `info.body : Core.Fn` | by Lean's type system, statically, as part of the metaprogram | Lean, when the metaprogram itself was built |
| `Syntax` | untyped trees with node kinds, and a phantom index of node kinds in `TSyntax` | the parser |
| `Expr` | untyped, since `Expr` has no index for the type of the term it represents | the kernel, when a declaration that contains it is added |
| a Core term | a well-typed Lean value of the type `Core.Fn`, which may represent an ill-typed Millipede function | `Check.fn`, when the module is compiled |
| a typed term | intrinsically, by its indices | the kernel |
| Flat, Lin and machine code | untyped words | the proofs of the passes |

So `toExpr` turns a value whose type Lean knows into a term whose type nothing tracks until the
kernel checks it. The kernel's check confirms that the term has the right type, but not that it
denotes the value it came from. A round trip through a reader written in Lean could be proved for a
type such as `Core.Fn`, which would show that `toExpr` loses nothing, though the repository has no
such reader. The last step, from an `Expr` to what the kernel takes it to mean, is the kernel's own
implementation, which no theorem in Lean describes. A general evaluator of Lean's terms written in
Lean would amount to a truth predicate for Lean, which has the flavour of Tarski's undefinability of
truth, so the faithfulness of `toExpr` is believed from outside Lean, as the correctness of Lean's
compiler is.

The standard way to get such a property inside the logic is proof by reflection, which defines a
small syntax as an inductive type, writes an evaluator for it in Lean, and proves theorems about
that evaluator. Millipede does this twice. Core is a syntax whose evaluator is `Core.Exp.eval`, the
typed term is another whose evaluator is `Exp.den`, and `Exp.agrees` is the proved law that relates
the two. So Millipede has two bridges between representations. The lift from a value to `f.core` has
no law and is trusted, and the erasure and denotation of the typed term have a law, proved once by
induction.

The following table gives the operators of conventional languages that these correspond to.

| conventional operator | in Lean | in Millipede |
|---|---|---|
| quasi-quotation and splice | `` `(…) `` and `$x` over `Syntax` | the normal form and the statements of theorems that `mp def` adds |
| building code as data | `mkApp` and the other constructors of `Expr` | `f.core`, `f.sig`, the contract, the typed term |
| lift, cross-stage persistence | `toExpr` | `f.core`, `M.interface` |
| eval | compiled code at the meta level and `evalConst`; the elaborator's reduction; the kernel's reduction inside the logic | `mp unit` running the compiler; static sizes and costs; `decide` in `f.safe` and in tests |
| type check | the kernel's check of an `Expr`, on which proofs rest; `inferType` and `isDefEq` in the elaborator, on which they do not | every declaration `mp def` adds |
| reflection, a reified syntax with a denotation | an inductive type of syntax and an evaluator written in Lean | `Core.Exp` with `Core.Exp.eval`; `Typed.Exp` with `Exp.den` |
| type erasure | Lean's compiler drops types and proofs | `Exp.erase`; `lower` |
| pretty-printing code | delaboration from `Expr` to `Syntax` | the trace `mp.translate`, which shows normal forms |

| name | where |
|---|---|
| `ToExpr`, `Expr` | the toolchain's `src/lean/Lean/ToExpr.lean`, `src/lean/Lean/Expr.lean` |
| the declarations of `mp def`, quoted and built | `Millipede/Meta/Command.lean` |
| `reduceStatic`, `evalStaticNat` | `Millipede/Meta/Check.lean` |
| the typed term built with `mkApp` | `Millipede/Meta/Translate.lean` |
| the derived `ToExpr` instances of Core | `Millipede/Meta/Ir.lean` |
| the extensions of declaration records and units | `Millipede/Meta/Registry.lean`, `Millipede/Meta/Unit.lean` |
| `Core.Exp.eval` | `Millipede/Core/Sem.lean` |
| the checkers in the toolchain | the toolchain's `bin` directory |

## The phases at a glance

Four stages happen at different times, and each hands the next a set of files. The compiler is built
once, each module of a program is built in turn, a separate file links the program, and the machine
runs it.

```
┌─────────────────────────────────────┐
│ 1. build the compiler               │  Lean elaborates Millipede's own source,
│    lake build Millipede             │  the kernel checks the compiler's proofs,
│                                     │  Lean's compiler turns it into native code
└──────────────────┬──────────────────┘
                   │  libmillipede_MillipedeElab.so: the elaborator and the compiler as native code
                   ▼
┌─────────────────────────────────────┐
│ 2. build each module of the program │  Lean parses the module, Millipede's elaborator
│    mp def, once for each function   │  runs mp def and the kernel checks what it adds,
│    mp unit, once at the end         │  then mp unit runs Millipede's compiler natively
└──────────────────┬──────────────────┘
                   │  public .olean: declarations, statements of contracts, the interface
                   │  private .olean: the whole module, with bodies, proofs and the object
                   ▼
┌─────────────────────────────────────┐
│ 3. link the program                 │  a Lean file that is not a module runs mp build,
│    mp build                         │  which compiles the instances of generic functions
│                                     │  and links the units
└──────────────────┬──────────────────┘
                   │  the executable and the objects of the instances
                   ▼
┌─────────────────────────────────────┐
│ 4. run                              │  the loader maps the executable and the machine
│                                     │  runs it, answering extern calls from the world
└─────────────────────────────────────┘
```

The tools that take part are the following, with what checks the work of each.

| tool | what it does | what checks its work |
|---|---|---|
| Lean's parser and elaborator | turn source into kernel terms, running meta code such as tactics and Millipede's elaborator | the kernel |
| Lean's kernel | checks every declaration before it enters the environment | nothing, since it is trusted |
| Lean's compiler, with the bundled `clang` | turns computable definitions into C and then native code | nothing, since it is trusted, and it runs Millipede's compiler |
| Millipede's elaborator, `mp def` | checks a body, builds its Core term, typed term and normal form, and proves its theorems | the kernel checks every term and proof it makes; the meaning it gives a body's statements is checked only against the function's contract and by tests, and the Core term it leaves for `mp unit` to compile is tied to `f.core` by a derived `toExpr` alone |
| Millipede's partial evaluator | unfolds a typed term's denotation into the normal form, with `dsimp` | the kernel checks that the result is the denotation |
| Millipede's compiler, `mp unit` | compiles one module's Core terms to an object and an interface | the proofs of its passes, which `doc/PROOFS.md` describes |
| Millipede's linker, `mp build` | links units into an executable | the proofs of the link |
| the loader and the machine | run the executable | tests of the models against the hardware and `qemu` |

| name | where |
|---|---|
| the libraries and which are precompiled | `lakefile.toml` |
| the trusted base | `doc/PROOFS.md`, its section on the trusted base |

## Lean's own phases

A Lean module goes through phases of its own, which every tool above runs inside. Lean parses the
source, with syntax extensions such as `mp def`, and expands macros. The elaborator then turns the
syntax into kernel terms, resolving names, filling in implicit arguments and instances, and running
tactics, and it is untrusted metaprogram code that may do anything. The kernel checks each
declaration the elaborator produces and adds it to the environment, and it is the only part whose
correctness every proof rests on.

```
source .lean
    │  parse, with syntax extensions such as mp def; expand macros
    ▼
syntax trees
    │  elaborate: names, implicit arguments, instances, tactics, meta code     untrusted
    ▼
declarations as kernel terms
    │  kernel check                                                           trusted
    ▼
constants in the environment
    ├─▶ compile the computable ones:  IR ─▶ C ─▶ clang ─▶ native code
    │
    └─▶ serialise:  .olean  .olean.server  .olean.private  .ilean  .ir
```

An environment is a map from names to constants, together with the module's imports and the state of
environment extensions, which tools register to keep their own data, such as Millipede's registry of
functions. Later terms refer to a constant by name. A constant is one of eight kinds, and several of
them have no value, so a constant with a name and a type and nothing else is ordinary.

| kind | value | what the kernel does with it |
|---|---|---|
| definition | a term, with hints for unfolding | unfolds it on demand |
| theorem | a proof | treats it as a fact and seldom unfolds it |
| opaque | a term | never unfolds it |
| axiom | none | treats it as a constant of its type that does not reduce |
| inductive type, constructor, recursor | none | gives them built-in rules, such as a recursor reducing at a constructor |
| quotient | none | gives the quotient primitives built-in rules |

Lean has three ways to evaluate a term, and Millipede uses each for a different job. The kernel
reduces terms when it checks `rfl` and `decide`, which is trusted and slow, so proofs use it. The
elaborator reduces terms with its own `whnf` and `simp`, which is faster and untrusted, so the
partial evaluation that writes a normal form uses `dsimp` and leaves the kernel to check the result.
Compiled code runs natively, or in Lean's interpreter when a module is not precompiled, and it runs
`#eval`, tactics, elaborators and Millipede's compiler.

Lean's compiler runs after the kernel and only on computable definitions. It turns every module's
computable definitions into IR, and for a library that sets `precompileModules` it also turns them
into C, which the bundled `clang` compiles and Lake links into a shared library. A definition marked
`noncomputable`, or added with compilation turned off, has no compiled code, so it exists only for
the kernel and for proofs.

Lean distinguishes code that runs while a module is elaborated from code that runs in a final
executable. A `meta import` makes the compiled IR of everything the imported module reaches
available during elaboration, and elaborators are written in `meta` sections, whose code may run
then. Millipede's elaborators use this, as `Millipede/Meta/Unit.lean` meta-imports the compiler's
driver so that `mp unit` can call it.

The module system splits each module's information into three levels, each of which includes the
ones before it, and writes each to a file. The public `.olean` holds what an importer sees,
`.olean.server` adds extension state for the editor, and `.olean.private` holds the whole module.
Beside them, the `.ilean` indexes names for the editor and the `.ir` holds the compiled IR that the
interpreter runs and that a `meta import` loads. An `import` and a `public import` both load only
the public level of the imported module. A plain `import` lets the importer use what it imports only
in its own private part, while a `public import` lets it appear in the importer's public part and
passes the import on to the importer's own importers. `import all` loads the private level too.

Lean decides for each constant of a module what the public `.olean` holds of it, while the module
itself keeps the real constant. A constant with a private name is not exported at all. A theorem is
exported as an axiom with its statement, and so is a definition elaborated outside an exporting
context, as an axiom with its type. A definition is elaborated in an exporting context when it, or
the section around it, is marked `@[expose]`, and `@[no_expose]` takes a definition out of one.
Anything else is exported as it is.

A module may put its definitions in an `@[expose]` section, as Millipede's library files do, so `mp
def` does not rely on the context and arranges the hiding itself. It puts the normal form's body in
a definition with a hidden private name, which is not exported, and defines `f` as a `@[no_expose]`
alias of it, which is exported as an axiom. It builds `f.core` under a private name in the same way.
The seeded bug of `MultiImporter.lean` confirms the mechanism, since without `@[no_expose]` an
importer's `unfold` of the normal form succeeds.

An importer therefore holds an imported function's normal form as an axiom, which it can name, apply
and state theorems about, but which neither the kernel nor any tactic can reduce, because the
importer's environment holds nothing to reduce. The importer trusts that the defining module's build
checked the real definition, as a linker trusts an object file, and the split is close to an OCaml
`.cmi` without its `.cmx`, which is what carries bodies across modules for inlining. The public part
also records the axioms each declaration depends on, which would change with a body that used a
different axiom, so `mp def` binds the three standard axioms, `propext`, `Classical.choice` and
`Quot.sound`, in unused `let`s in front of every body and proof. Every normal form and theorem then
depends on the same three, and an edit of a body leaves the public part as it was.

Millipede's own records cross the boundary under the same rule, through environment extensions that
choose what they export. The declaration records are exported, the local records that hold Core
terms export nothing, and the extension of compiled units exports each unit's interface and keeps
its object in the private level.

| name | where |
|---|---|
| `ConstantInfo` | the toolchain's `src/lean/Lean/Declaration.lean` |
| the exported version of a constant | `addDeclCore` in the toolchain's `src/lean/Lean/AddDecl.lean` |
| `Import`, `IRPhases`, the meaning of `meta` and `all` | the toolchain's `src/lean/Lean/Setup.lean` |
| the levels of an `.olean` | `OLeanLevel` in the toolchain's `src/lean/Lean/Environment.lean` |
| the module system in this build | `experimental.module = true` in `lakefile.toml` |
| `withStandardAxioms`, `defineNormalForm` | `Millipede/Meta/Command.lean` |
| `localExt`, `unitExt` | `Millipede/Meta/Registry.lean`, `Millipede/Meta/Unit.lean` |

## The compiler's build

The compiler's proofs are checked when the compiler is built, before any program is compiled. Lake
builds the library `Millipede`, so Lean elaborates the compiler's source and the kernel checks every
proof in it, including the headline theorem. `scripts/quick.sh` and `scripts/audit.sh` also build
`Millipede/Tests/Axioms.lean`, which checks that the x86-64 headline rests on Lean's three standard
axioms alone and that the AArch64 and RISC-V 64 headlines add only those of `bv_decide`. The
headline is proved for x86-64, AArch64 and RISC-V 64 Linux, for programs with and
without C, and `doc/PROOFS.md` lists what it does not cover.

Lean's compiler then turns the library's computable definitions into native code, because the
library sets `precompileModules`. When a program module imports Millipede, Lean loads that shared
library, so `mp def` and `mp unit` run as native code inside the Lean process that elaborates the
program. The headline theorem is about the Lean function `Driver.compileUnit`, and the build runs
Lean's compilation of that function, so Lean's compiler is in the trusted base.

The libraries of programs written in Millipede are not precompiled. Their normal forms are
noncomputable and never run, and a precompiled module would make Lake rebuild every importer
whenever one of its bodies changed.

| name | where |
|---|---|
| `Driver.compileUnit` | `Millipede/Compile/Driver.lean` |
| the check of the headline's axioms | `Millipede/Tests/Axioms.lean`, built by `scripts/quick.sh` |
| the open claims | `doc/PROOFS.md`, `doc/claims/` |

## The elaboration of one function

For each function, `mp def` crosses several boundaries of its own inside Lean's elaboration. It
first reads the body, written in the spelling of Lean's `do` notation, with `checkBody`, which is
Millipede's own type checker. It gives every variable a unique id, infers the scalar type of every
operation, and refuses each form that is not part of Millipede, and the result is the typed body, a
tree of `Ex` expressions and `St` statements. Some information ends here, since a unit of measure is
a type index that the elaborator compares and then erases, so `Q ns` and `Q ms` are different types
with the same Core type.

From the typed body, `mp def` builds the Core term and the typed term separately, so neither is
extracted from the other, and the kernel then checks that the Core term is the typed term's erasure.

```
Lean `do` syntax of the body
    │  checkBody: Millipede's type check, unique ids;
    │  units of measure compared and erased; foreign forms refused
    ▼
typed body (Ex, St)
    ├── coreOfBody ──▶ Core term, a value in the registry (LocalFn.body)
    │                      │  toExpr
    │                      ▼
    │                  f.core, a private constant that Lean does not compile
    │
    └── translation ──▶ typed term t : Exp callees result scope c
                           │  Exp.den, partially evaluated with dsimp
                           ▼
                       f, the normal form: @[no_expose], noncomputable

the kernel checks:  f.core's body = t.erase,  f = the denotation of t,
                    f.denote_eq := Exp.agrees at t,  then f.safe, f.contract, f.spec
```

The Core term exists twice after this step. The registry keeps it as a value of the running
elaborator, which is what `mp unit` later compiles, and `f.core` is the same value turned into a
Lean term by `toExpr`, which is what the kernel and the theorems see. No theorem relates the two,
and they agree because they are one value. `doc/PROOFS.md` says that no theorem yet assembles a
program's source obligations from what the commands prove, and this crossing lies on that open link.

`toExpr` comes from Lean's class `ToExpr`, which turns a value of a type into a Lean term that
denotes it, for metaprograms that compute a value and then need to state something about it. The
class has two fields, `toExpr`, the function from values to terms, and `toTypeExpr`, the term of the
type, and it carries no law, so nothing in Lean proves that an instance is faithful. Millipede
writes no instance for Core by hand. `Millipede/Meta/Ir.lean` derives one for every type that a
`Core.Fn` contains, from `Core.Scalar` and `Core.Atom` up to `Core.Exp` and `Core.Fn` itself, with
`deriving instance ToExpr`, and the deriving handler that writes them is part of Lean itself,
maintained with the toolchain. The leaves of a Core term are natural numbers, strings, Booleans and
lists, whose instances are written by hand in Lean's own library, a number becoming a numeral and a
list a chain of `List.cons`.

A derived instance is a `match` with one arm for each constructor of the type. The arm rebuilds the
value as an application of the same constructor's constant to the terms of its fields, in order, and
calls itself on a field of the same type. So the value `.atom (.var 3)` becomes the term
`Core.Exp.atom (Core.Atom.var 3)`, and the term has the shape of the value node for node.

The belief that `f.core` is the value `mp unit` compiles rests on the following evidence. The
derived code is mechanical, one constructor to the same constructor, so a mistake would have to be
in Lean's deriving handler or in one of the library's instances for the leaves, code that every user
of `ToExpr` in Lean runs. The kernel checks `f.core` against the type `Core.Fn`, so a term with a
field of the wrong type, a field missing or a constructor of another type is refused. The check
accepts any term that is still a `Core.Fn`, so it cannot catch a wrong number or string, an element
of a list dropped or reordered, a Boolean flipped or another constructor of the right type. Each
copy is tested on its own, and no test compares the two. `Millipede/Tests/MetaPlaceA.lean` runs
`f.core` in the kernel with `decide` on concrete arguments, and `scripts/test-examples.sh` runs the
compiled code of the functions of `Millipede/Examples/Small/Basic.lean`, of the cursor parsers, of the
arenas and of the example reactors on input corpora, and compares their output with an independent
reference, `scripts/examples/reference.py`, or with liblz4 and OpenSSL.

| name | where |
|---|---|
| `checkBody` | `Millipede/Meta/Check.lean` |
| `Ex`, `St`, `coreOfBody` | `Millipede/Meta/Ir.lean` |
| units of measure | `Millipede/Meta/Units.lean` |
| the typed term's translation | `Millipede/Meta/Translate.lean` |
| `FnDecl`, `LocalFn` | `Millipede/Meta/Registry.lean` |
| the declarations `mp def` adds | `Millipede/Meta/Command.lean` |
| the derived `ToExpr` instances of Core | `Millipede/Meta/Ir.lean` |
| `ToExpr` and its instances for Lean's types | the toolchain's `src/lean/Lean/ToExpr.lean` |
| the deriving handler | the toolchain's `src/lean/Lean/Elab/Deriving/ToExpr.lean` |
| the tests of each copy | `Millipede/Tests/MetaPlaceA.lean`, `scripts/test-examples.sh` |

### The typed term

The typed term has the type `Exp callees result scope c`, declared as follows.

```lean
inductive Exp (callees : List Callee) (result : Code) : List Code → Code → Type 1
```

Lean treats the arguments before the colon differently from those after it. `callees` and `result`
are parameters, which every constructor passes through unchanged, so they are fixed across one
function body. `scope` and `c` are indices, which each constructor chooses, so a subterm can have a
different scope and type from the term around it.

`callees` lists the functions the body may call, and `result` is the type the function returns.
`scope` lists the types of the variables in scope, innermost first, and `c` is the type of the
term's own value.

Each index is a value of the type `Code`, a structure that holds a Lean `Type` and its `Data`
instance, which gives the Core type and the encoding of each value. So the index `c` carries a real
Lean type, and running the term produces a value of it, `c.lean`. The constructors of `Exp` take
codes as arguments, and a `Code` holds a `Type`, so `Exp` lives one universe up, in `Type 1`.

| name | where |
|---|---|
| `Typed.Exp`, `Typed.Code`, `Typed.Callee` | `Millipede/Translate/Term.lean` |

### One term with two meanings

The typed term has two meanings, which one theorem relates. Its erasure `Exp.erase` forgets the
types and gives the Core term that the compiler translates. Its denotation `Exp.den` is an evaluator
that runs the term on Lean values in the `Option` monad, and the partial evaluation of the
denotation at the term gives the normal form `f`, an ordinary Lean function that proofs about the
program are about. Specialising an interpreter to one program in this way is Futamura's first
projection, with Lean as the target language.

```
                         typed term t : Exp callees result scope c
                              │                          │
                    Exp.erase │                          │ Exp.den, partially
                              ▼                          ▼ evaluated
                 f.core : Core.Exp              f : Lean function into Option
                              │                          │
                 the compiler │                          │ the program's
                              ▼                          ▼ specs and proofs
                       machine code            proofs about the program

        Exp.agrees: where f gives a result, the Core meaning of f.core gives its encoding
```

The soundness theorem `Exp.sound` is proved once, by induction on typed terms, and `Exp.agrees`
takes it to a whole function, with `Exp.agreesFx` for a function that calls the outside world. Each
function's own proof `f.denote_eq` is one of these theorems applied to the function's typed term. It
also needs `Erases`, which says that the Core body is the term's erasure, that the signatures match
and that each join is well formed, and the kernel checks these by evaluation, as it checks that `f`
unfolds to the denotation. For a function of 10 statements, writing the typed term and partially
evaluating its denotation take about 0.14 s, and `denote_eq` 0.3 s.

The elaborator that writes typed terms is metaprogram code outside the trusted base. It builds terms
as Lean expressions, such as the chain of `Var.succ` around `Var.zero` that names a variable, and
the kernel checks the declaration of `f.denote_eq` that contains the term. An elaborator bug that
builds an ill-typed term makes that check fail, so it stops `mp def` from proving the function. A
bug that builds a well-typed term with the wrong meaning is not caught, since `f` and `f.core` then
agree with each other while both differ from the source, and only the program's own proofs about `f`
would show it.

What the statements of a body mean is itself defined by `mp def`. A body is written in the spelling
of Lean's `do` notation, and Lean's term elaborator handles only parts of it, the types in
signatures, `let`s and ascriptions, the static values such as array lengths, loop bounds and named
constants, and the contract. Its statements and operations are read by `checkBody` alone, so they
have no meaning apart from the one Millipede's elaborator gives them, which `doc/REFERENCE.md`
describes in prose. A proof can only start from the term that elaborator produces. If it read `a &&&
b` as `a ||| b`, an operation that carries no obligation, the normal form, the Core term and the
agreement between them would all be consistent, and the error would show only where something says
what the function should do.

A function's contract says it, as a specification written apart from the body, and its proof is
about the normal form, so the proof fails on an elaborator error that changes what the contract
constrains, though not in a function whose contract says little. Tests say it for chosen inputs, as
`Millipede/Tests/MetaIndices.lean` checks `cycle 5 = some 5` against the normal form by `decide`,
and as `scripts/test-examples.sh` compares compiled programs with an independent reference in
Python.

| name | where |
|---|---|
| `Exp.erase`, `Exp.den`, `normalForm` | `Millipede/Translate/Term.lean` |
| `Exp.sound`, `Erases`, `Exp.agrees`, `Exp.agreesFx` | `Millipede/Translate/Sound.lean` |
| `storeVar`, which builds a `Var` | `Millipede/Meta/Translate.lean` |
| the meaning of the source | `doc/REFERENCE.md` |
| tests of normal forms and of compiled programs | `Millipede/Tests/MetaIndices.lean`, `scripts/test-examples.sh` |
| the measurements | `doc/decisions/elaborator.md`, the times of `elaborate.sh` with the translation and with symbolic evaluation |

### Invariants carried by the type of the tree

In a conventional compiler an IR is one type, and well-formedness is a property that a separate pass
checks and that later passes trust. The data structure can represent an ill-formed program, so code
that walks it either checks again or has cases that should never happen. This style is called
extrinsic typing, because the typing is a relation laid over untyped trees.

An inductive family puts the invariant into the type of the tree itself. No constructor of `Exp`
builds a term that uses an unbound variable or applies an operation to an operand of the wrong type,
so a value of type `Exp callees result scope c` is well scoped and well typed by construction. This
style is called intrinsic typing, and Lean's kernel acts as the verifier, since it checks every
declaration against the types of the constructors it uses. Some invariants of typed terms are still
checked separately, by `Bool` functions that the kernel evaluates.

Millipede has both styles side by side, which makes the difference concrete. A variable of Core is
`var (idx : Nat)`, and Core's evaluator looks it up with `cells[idx]?`, which gives `none` for an
index out of range. A variable of a typed term is a `Var scope c`, built from `zero`, the innermost
variable, and `succ`, one binder further out, so it is a de Bruijn index together with the evidence
that it is in range and has type `c`. Its lookup `Var.get` has the type `Var scope c → Store scope →
c.lean` and no case for failure, because no `Var` points outside its scope.

Code that walks typed terms gains from this in several ways. A function over them needs no case for
impossible input, since the type rules that input out. The denotation is tagless, which means that
it hands each value on as a `c.lean`, a `UInt64` for a term of type `u64`, without testing a tag on
a value. A proof by induction on a term has the invariant in every case without carrying a
well-formedness hypothesis and taking it apart.

OCaml's GADTs are the nearest familiar thing. Their standard example, an expression type indexed by
the type of its value with an evaluator that needs no tags, has the shape of `Exp` and its
denotation. Dependent types go further, since an index can be any value, such as a list of codes,
and ordinary functions can compute types from such values.

| name | where |
|---|---|
| `Core.Atom.var`, `Core.Exp` | `Millipede/Core/Syntax.lean` |
| `Core.Atom.eval` | `Millipede/Core/Sem.lean` |
| `Typed.Var`, `Typed.Var.get` | `Millipede/Translate/Term.lean` |
| `Typed.Place`, whose scope is a parameter and whose type is an index | `Millipede/Translate/Term.lean` |

### Types computed from values

The computation of types from values is what gives a scope index a meaning when the term runs.
`Store` is defined by recursion on a list of codes and gives a Lean type, the nested tuple of their
values, so the store of a scope whose innermost variable is a `u64` and whose next is a `bool` is
`UInt64 × Bool × Unit`. `Fun` likewise maps a list of codes and a result type to the curried
function type over them. Defining a type by recursion on a value of an inductive type is called a
large elimination, and it plays the part that templates play in C++ and associated types in Rust,
except that it is an ordinary recursive function on an ordinary list.

These functions are where the cost of the style concentrates. A value of `Store (c :: scope)` has to
be unfolded to a pair before a proof can take its first component, and rewriting the list inside the
type changes the type of every value that mentions it, which then needs a cast. `simp` handles such
goals badly, so the project's rule is that functions computing types are unfolded only by the
partial evaluation that writes a normal form, and never in a proof about a program.

| name | where |
|---|---|
| `Typed.Store`, `Typed.Fun` | `Millipede/Translate/Term.lean` |
| the rule | `doc/agents/STYLE.md`, Lean rule 2, and the module doc of `Millipede/Translate/Term.lean` |

### The arguments and their uses

Each of the four arguments of `Exp` rules out one kind of malformed body, and each is used at a
known place in the denotation or the soundness proof.

| argument | what a term cannot do | where it is used |
|---|---|---|
| `callees` | call a function outside the list | `call` takes the evidence `g ∈ callees`, which the proof of `Exp.sound` turns into the callee's agreement with `setting.agree.of_mem mem`; the arguments' types come from the callee's parameters, through `Args scope g.params` |
| `result` | return a value of the wrong type from anywhere in the body | `ret` takes an `Atom scope result`, whatever the type `c` of the term around it |
| `scope` | name an unbound variable, or use one at the wrong type | `letIn` types its body in the scope `c :: scope`, and `Var.get` has no failure case |
| `c` | apply an operation to operands of the wrong type | `bin` takes two atoms of `s.code` and has the type `(binResult op s).code`, and the denotation hands each value on as a `c.lean` |

`callees` does more than check names. A `Callee` holds the callee's parameters, result and symbol, a
proof that its parameters passed by value have types Core passes by value, and its normal form as a
Lean constant, which the denotation of a call applies without unfolding. `calleeOf` builds it from
the callee's declaration record, `FnDecl`, which holds no body, and the normal form it names is the
constant itself. So the normal form of a caller calls the normal form of its callee by name, as
object code calls a symbol, and a `Callee` has the same shape whether the callee is imported or
defined earlier in the same module.

The soundness theorem is stated for a `Setting callees`, which holds the evidence that each callee's
Core meaning agrees with its normal form. The translation passes each callee's agreement as a
hypothesis about an arbitrary meaning, so the proof of `f.denote_eq` reads its callees only through
their agreements and never through their bodies. A proof about the normal form `f` reads them only
through their contracts, and the compiled call names the callee's symbol and signature.

The continuations of the denotation are indexed the same way. A `Kont result scope c A` has one
continuation for each way a term can end, a `return`, a `break`, a `continue` or reaching its end.
The one for `return` takes a `result.lean` and the one for the end takes a `c.lean`, so a returned
value and a term's own value cannot be confused. A `guard`, the obligation of a `requires` clause,
takes its predicate as a `Store scope → Prop`, so a precondition is stated over the Lean values of
the variables in scope.

| name | where |
|---|---|
| `Exp.bin`, `Exp.call`, `Exp.letIn`, `Exp.ret`, `Exp.guard`, `Kont` | `Millipede/Translate/Term.lean` |
| `Setting`, `Exp.sound`'s case for a call | `Millipede/Translate/Sound.lean` |
| `calleeOf`, `calleeEntry` | `Millipede/Meta/Translate.lean` |

### Invariants left to checks

Not every invariant goes into the indices. A join is a node around an `if` or a `match` that is
followed by more statements, whose branches give back the variables they assign so that what follows
runs once. `Exp.ok` says that each join and each loop names every variable of the scope that its
branches or body assign, and it is a `Bool` function on terms that the kernel evaluates as part of
`Erases`. `Args.ok` and `Param.wf` are `Bool` functions too, and records such as `Callee` and `Ctor`
carry proofs as fields beside their data, which their docs mark as a mix of data and evidence.

No decision records why these properties stay outside the indices. A likely reason is that each
would have to be threaded through the type of every constructor and kept by every function that
builds terms, while a decidable check costs one evaluation. The shape of a `match` shows a related
trade, which `doc/decisions/elaborator.md` does record. A `match` is a chain of terms, one for each
constructor, so that the typed term stays one inductive type and `Exp.sound` stays one induction,
and `Exp.ok` checks that the links of the chain agree.

| name | where |
|---|---|
| `Exp.ok`, `Ctor` | `Millipede/Translate/Term.lean` |
| the chain of arms | `doc/decisions/elaborator.md`, the decision on `match` as a chain of typed terms |

### Proofs and sealing

After the terms, `mp def` proves the function's theorems while its body is still visible to it.
`f.denote_eq` is the agreement above. `f.safe`, that the function never gets stuck, follows from an
interval analysis, a static analysis of the ranges of values whose soundness is proved once, which
the kernel runs with `decide`. `f.spec` and `f.contract` come from `vcgen`, a tactic that splits a
program's proof into conditions, and from the contracts of the callees, and whatever is left the
programmer proves with `mp prove`.

A callee defined earlier in the same module is the one case where a body is present in the
environment, because Lean elaborates a module in one environment. So `mp def` seals each function
once its own proofs are made. It makes the normal form irreducible, and the kernel checks each later
proof of the module again with the bodies of the other functions as opaque constants, so a proof
that reaches another function's body by any route is refused. The declaration record `FnDecl` is
published to importers, and the local record `LocalFn`, which adds the Core term and the state of
the proofs, lives only while the module is elaborated and is written to no `.olean`.

| name | where |
|---|---|
| `checkSealed`, the sealing | `Millipede/Meta/Command.lean` |
| `FnDecl`, `LocalFn` | `Millipede/Meta/Registry.lean` |

## The compile of one module

`mp unit` ends a module, and it is the phase a conventional compiler would call compile time. It
collects the module's own functions from the registry into a `Core.Module`, takes the declarations
of the functions they import from the units that the imported modules published, and calls
`Driver.compileUnit`, running natively inside Lean's elaboration of the module. It publishes the
resulting unit through an environment extension that exports the interface and keeps the object in
the private level, and it also defines the constant `M.interface` for the module `M`.

The compiler's own stages lower the Core term step by step to bytes, and each is proved against the
semantics of its source and its target.

```
Core ──checks──▶ Core ──inline──▶ Core ──lower──▶ Flat ──linearize──▶ Lin
  ──branch, allocate──▶ Lin over registers ──select──▶ instructions ──assemble──▶ object
```

Information leaves at these boundaries as it does in a conventional compiler. The checks type the
Core term and check its borrows, and then `lower` lays every value out in memory by its type, turns
references into pointers and erases ghost data, the fields that exist only for proofs, so Flat and
Lin hold only untyped machine words. The inliner substitutes only the bodies of callees marked
`inline`, which their declarations publish.

The compiler never sees a typed term. Core's syntax carries types as data and has no indices, and
the typing of Core is extrinsic, since the checker `Check.fn` is a function over terms without
indices, and `TypeSound.fn_fits` proves that a function that passes it gives back values that fit
its signature. No decision records why Core is typed this way either. A likely reason is that a pass
such as inlining or lowering over intrinsically typed terms would have to prove equations between
indices in the middle of transforming code, and the extrinsic style keeps those proofs apart from
the pass.

| name | where |
|---|---|
| `mp unit`, `compileCurrentUnitFor`, `importDecls`, `unitExt` | `Millipede/Meta/Unit.lean` |
| `currentModule` | `Millipede/Meta/Module.lean` |
| `Driver.compileUnit` | `Millipede/Compile/Driver.lean` |
| `CompiledUnit` | `Millipede/Compile/Unit.lean` |
| `Check.fn`, `TypeSound.fn_fits` | `Millipede/Compile/Check.lean`, `Millipede/Compile/TypeSoundFn.lean` |
| the stages | `doc/agents/DESIGN.md`, the section on the compiler's stages |

## The module boundary

A module of a program sees the modules it imports through their declarations alone. This is the
boundary the design depends on most, and Lean's elaboration, the proofs and the compile each keep it
with a mechanism of its own.

```
module A, as built                               module B, which imports A
┌───────────────────────────────────┐            ┌───────────────────────────────────┐
│ public .olean                     │  import    │ digitOf : UInt64 → Option UInt64, │
│   digitOf, as an axiom            │ ─────────▶ │   an axiom that does not reduce   │
│   the statements of its theorems  │            │ digitOf.spec, a statement         │
│   FnDecl of digitOf               │            │ FnDecl of digitOf                 │
│   A's unit, interface only        │            │ A's interface, for B's compile    │
├───────────────────────────────────┤            └───────────────────────────────────┘
│ private .olean                    │
│   digitOf's body, in a private    │  only to `import all` or a file that is not
│     definition, and digitOf.core  │  a module: the link file, which defines and
│   the proofs, the unit's object   │ ─────────▶ proves nothing
└───────────────────────────────────┘
```

In Lean's elaboration, an importer loads the public `.olean` alone, so an imported normal form is an
axiom and its Core term does not exist. In the proofs, a caller's `f.denote_eq` takes each callee's
agreement as a hypothesis, and a proof about `f` cites the callee's contract theorems. `mp` accepts
no other statement about another function, apart from one that holds by definition with every other
body sealed, such as an equation of `g.Agrees`. In the compile, `compileUnit` takes the module and a
list of `Core.Decl`, each a symbol, a signature and bounds on cost and stack, which carries a body
only for a function marked `inline`.

The repository tests the boundary at the level of files. `scripts/test-multimodule.sh` edits a body
in `MultiA` and checks that the private part of its `.olean` changes, that the public `.olean` stays
byte for byte the same and that Lake rebuilds no importer, so the public file cannot hold the body.
`MultiImporter.lean` checks from the importer's side that `unfold` fails on an imported normal form
and that the Core term cannot be named, and each check catches a seeded bug.

Two kinds of function cross the boundary with more than a declaration. A function marked `inline`
publishes its Core body in its declaration for the inliner, and an accessor, an `inline` function
that names a place in its argument, publishes that place. A compiled unit carries the bodies of its
module's generic functions, from which the link compiles each instance once, but the compile of an
importer reads only declarations. `mp` commands refuse to run in a module that uses `import all`.

| name | where |
|---|---|
| `Core.Decl`, `Core.Interface` | `Millipede/Core/Decl.lean` |
| the tests of what an importer sees | `Millipede/Examples/Features/MultiImporter.lean`, `scripts/test-multimodule.sh` |
| what an importer sees, and what a proof may cite | the module doc of `Millipede/Meta/Command.lean` |
| the design of modules and declarations | `doc/agents/DESIGN.md`, the section on modules and declarations |
| the refusal of `import all` | `doc/decisions.md`, Modularity |

## Facts checked before the compile

Several properties of a function are checked or proved by the elaborator and cross the module
boundary in its declaration record, `FnDecl`, as its contract does. They follow the pattern of
units of measure, a type or clause that the elaborator reads and checks, and of them only labels
reach Core.

- A label is written as `Labeled ℓ T`, an abbreviation of `T`, so Millipede's type checker never
  compares labels. The elaborator checks the flow of labels after the linearity check and
  publishes the labels of the parameters and the result in `FnDecl.labels`. Labels are the one
  such fact that reaches Core. Each function's labels and its callees' published labels travel
  as `Fn.labels` and `Decl.labels`, the compile checks them again with `LabelCheck.module` after
  the checks of types and borrows, and `lower` ignores them, so nothing after that check sees a
  label.
- An event budget, written as `events [stdio ≤ 2]`, lives in `FnDecl.budgets?`, which only the
  elaborator reads, and `mp def` proves it of the Core term as `f.events_le`. The compile reads
  nothing of it, since an event is the same in Core and on the machine.
- An extern's contract becomes `f.Assumption`, a predicate on events that only proofs read.
  `mp program` joins a program's assumptions as `p.Assumed`, and `mp build` copies each contract
  into the ledger.
- A guard, declared with `mp guard`, is an instance of `Guarded` that the elaborator finds by
  instance search, and `atomic` and a write of a frozen field are flags of `FnDecl`. They give the
  theorems `f.keeps` and `f.atomic` over the normal form and change neither the Core term nor the
  compile.
- A trace invariant and a protocol's monitor are stated over the Lean root and the trace, and the
  theorems of `Link/Traces.lean` carry them to the machine through the headline's equality of
  traces.

The driver adds one such fact of its own. It computes a function's cost in the sizes of its
arguments, `Core.Decl.sizeCost`, from the code, and a caller's compile reads it from the
declaration to charge the callee, so it crosses the module boundary as the declared cost and stack
do.

| name | where |
|---|---|
| `Labeled`, the elaborator's check of labels | `Millipede/Meta/Labeled.lean`, `Millipede/Meta/Label.lean` |
| `LabelCheck.module`, `LabelSound.statement` | `Millipede/Compile/LabelCheck.lean`, `Millipede/Compile/LabelSoundFn.lean` |
| event budgets | `Millipede/Meta/Events.lean`, `Millipede/Compile/Events.lean`, `Millipede/Link/Events.lean` |
| extern contracts, `p.Assumed`, trace invariants | `Millipede/Meta/Foreign.lean`, `Millipede/Meta/Program.lean`, `Millipede/Meta/Trace.lean` |
| guards and `f.keeps`, `f.atomic` | `Millipede/Meta/Guard.lean`, `Millipede/Meta/Relation.lean`, `Millipede/Meta/Atomic.lean` |
| trace properties on the machine | `Millipede/Link/Traces.lean` |
| `Core.Decl.sizeCost` | `Millipede/Core/Decl.lean`, `Driver.bounds` in `Millipede/Compile/Driver.lean` |

## The link

The link is the one phase that reads every module's object, so it runs in a file that is outside the
module system's boundary and does nothing else. `mp program` declares a reactor in a module, naming
the root's type, `init`, `step` and the modules whose units make up the program. `mp build` then
runs in a Lean file that is not a module, which imports the program's module and therefore sees the
private parts, and which defines and proves nothing, since `mp def`, `mp prove`, `mp unit` and `mp
program` refuse to run there.

`mp build` compiles each instance of a generic function once, in the unit that defines the function,
links the units with `Link.linkUnits`, and writes the executable and the object of each instance.
Beside the executable it writes a ledger, a text file that names the trusted models, the C
functions with their declared costs and stacks, the contracts of the externs that the program's
proofs assume of the world, and the bounds on stack and instructions. The command-line linker
`millipede-link` joins ELF objects and writes no ledger.

| name | where |
|---|---|
| `mp program`, `mp build` | `Millipede/Meta/Program.lean` |
| `mp emit` | `Millipede/Meta/Unit.lean` |
| `millipede-link` | `Millipede/Object/Main.lean` |
| `Build.ledger`, the ledger `mp build` writes | `Millipede/Link/Program.lean` |
| `millipede-e2e`, which writes a ledger | `Millipede/Tests/E2EMain.lean` |

## Run time

At run time the loader maps the executable and the machine runs it, and nearly everything the
earlier phases built is gone. `lower` erased the types and ghost data, a `requires` clause runs no
code, and the normal forms, typed terms and proofs never reach the executable. What the proofs leave
behind is the headline theorem's guarantee about the run, that the machine
never gets stuck, that its trace of extern calls matches the program's, and that it keeps the
declared bounds on stack and instructions when the declarations of `init` and `step` bound them.

A program reaches the world only through extern calls, which are system calls and calls of C
functions. The semantics answers each call from an oracle given the events before it, and the
headline holds for every oracle, so it says nothing about what the kernel or a C function actually
answers.

| name | where |
|---|---|
| the headline theorem and what it guarantees | `doc/PROOFS.md` |

## The boundaries and what enforces them

The following table lists each boundary, what crosses it and what enforces it.

| boundary | what is added | what is dropped or hidden | what enforces it |
|---|---|---|---|
| Lean's elaborator to the kernel | names, implicit arguments, instances | surface syntax | the kernel's check |
| `checkBody` | unique ids, scalar types | units of measure, forms outside Millipede | Millipede's elaborator |
| translation to the typed term | the indices | nothing | the kernel's type check |
| erasure | nothing | the indices | `Erases`, checked by the kernel |
| partial evaluation | nothing | the term, leaving a Lean function | the kernel's check that `f` is the denotation |
| sealing within a module | nothing | the bodies of earlier functions | irreducibility and `checkSealed` |
| a module's public part | nothing | normal forms' values, proofs, Core terms, objects | Lean's module system, private names, and Millipede's extensions, which export only declarations and interfaces |
| Lean's compiler | native code | noncomputable definitions and `f.core` | `noncomputable` and compilation turned off |
| the elaborator's checks of budgets, guards and atomicity | statements about the normal form | nothing | the kernel's check of `mp def`'s proofs |
| the label check | labels in Core's functions and declarations | the type `Labeled`, an abbreviation | `LabelCheck.module` over Core, whose guarantee is `LabelSound.statement` |
| `lower` | layout in memory | types, ghost data, labels | the proof of `lower` |
| the link | addresses, the reactor's code | module boundaries | the proof of the link, and a file outside the module system |
| run time | events of the world | everything but the bytes | the machine |

## Words

The following table gives the words this note uses, with the nearest idea from a conventional
compiler.

| word | meaning | nearest conventional idea |
|---|---|---|
| phase distinction | a boundary between stages across which information is added, erased or hidden | compile time against run time |
| environment | Lean's map from names to constants, with imports and extension state | a symbol table that persists across modules |
| axiom | a constant with a type and no value | an external declaration in a header |
| `.olean` | a module's serialised environment, split into public, server and private files | a `.cmi`, or a precompiled header, with a private part beside it |
| meta code | code that runs while a module is elaborated | a compiler plugin or a procedural macro |
| inductive family | an inductive type with indices, whose constructors choose them | an OCaml GADT |
| parameter | an argument of an inductive type that every constructor passes through | a generic parameter of a type |
| index | an argument of an inductive type that each constructor chooses | a GADT's type argument, refined by each constructor |
| de Bruijn index | a variable named by the number of binders between it and its own | a frame offset counted from the innermost scope |
| large elimination | a type defined by recursion on a value of an inductive type | a template metafunction or an associated type |
| `Prop` | the type of propositions, whose proofs compiled code never uses | an assertion checked once and then trusted |
| erasure | the map from typed terms to untyped ones | lowering a typed AST to an untyped IR |
| denotation | an evaluator into the values of the host language | a reference interpreter |
| normal form | the denotation partially evaluated at one term | an interpreter specialised to one program |
| kernel | Lean's small type checker, which checks every declaration | the one trusted verifier pass |

## Questions

Questions about this note and their answers are added here as they come.
