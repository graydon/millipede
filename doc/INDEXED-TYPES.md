# Indexed types in the typed terms

This note is for a reader who has built conventional compilers but not one in a dependently typed
language. It explains how Millipede's typed terms carry their invariants in their types, and what
that buys the elaborator and its proofs. Each section ends with a table of the definitions it names
and where they are.

## The typed term

A Millipede program is written in Lean with the command `mp def`, whose elaborator turns each
function body into a term of Core, the compiler's own term language. The compiler translates Core
down through two lower languages, Flat and Lin, whose values are untyped machine words, and then to
machine code. Next to the Core term, `mp def` writes a typed term of the body, of the type
`Exp callees result scope c`, declared as follows.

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
| `Typed.Exp` | `Millipede/Translate/Term.lean:1180` |
| `Typed.Code` | `Millipede/Translate/Term.lean:59` |
| `Typed.Callee` | `Millipede/Translate/Term.lean:739` |

## One term with two meanings

The typed term has two meanings, which one theorem relates. Its erasure `Exp.erase` forgets the
types and gives the Core term `f.core` that the compiler translates. Its denotation `Exp.den` is an
evaluator that runs the term on Lean values in the `Option` monad, and the partial evaluation of
the denotation at the term gives the normal form `f`, an ordinary Lean function that proofs about
the program are about. Specialising an interpreter to one program in this way is Futamura's first
projection, with Lean as the target language.

```
            mp def, in the elaborator
Lean syntax ─────────────────────────▶ typed term t : Exp callees result scope c
                                            │                          │
                                  Exp.erase │                          │ Exp.den, partially
                                            ▼                          ▼ evaluated
                               f.core : Core.Exp            f : Lean function into Option
                                            │                          │
                               the compiler │                          │ the program's
                                            ▼                          ▼ specs and proofs
                                     machine code            proofs about the program

        Exp.agrees: where f gives a result, the Core meaning of f.core gives its encoding
```

The soundness theorem `Exp.sound` is proved once, by induction on typed terms, and `Exp.agrees`
takes it to a whole function, with `Exp.agreesFx` for a function that calls the outside world. Each
function's own proof `f.denote_eq` is one of these theorems applied to the function's typed term.
It also needs `Erases`, which says that the Core body is the term's erasure, that the signatures
match and that each join is well formed, and the kernel checks these by evaluation, as it checks
that `f` unfolds to the denotation. For a function of 10 statements, writing the typed term and
partially evaluating its denotation take about 0.14 s, and `denote_eq` 0.3 s.

The elaborator that writes typed terms is metaprogram code outside the trusted base. It builds terms
as Lean expressions, such as the chain of `Var.succ` around `Var.zero` that names a variable, and the
kernel checks the declaration of `f.denote_eq` that contains the term. An elaborator bug that builds
an ill-typed term makes that check fail, so it stops `mp def` from proving the function. A bug that
builds a well-typed term with the wrong meaning is not caught, since `f` and `f.core` then agree
with each other while both differ from the source, and only the program's own proofs about `f`
would show it.

| name | where |
|---|---|
| `Exp.erase`, `Exp.den`, `normalForm` | `Millipede/Translate/Term.lean:1261`, `:1342`, `:1399` |
| `Exp.sound` | `Millipede/Translate/Sound.lean:1163` |
| `Erases`, `Exp.agrees`, `Exp.agreesFx` | `Millipede/Translate/Sound.lean:1634`, `:1688`, `:1708` |
| `storeVar`, which builds a `Var` | `Millipede/Meta/Translate.lean:168` |
| the measurements | `doc/decisions.md`, the table at lines 653 to 689 and the paragraph at line 691 |

## Invariants carried by the type of the tree

In a conventional compiler an IR is one type, and well-formedness is a property that a separate
pass checks and that later passes trust. The data structure can represent an ill-formed program, so
code that walks it either checks again or has cases that should never happen. This style is called
extrinsic typing, because the typing is a relation laid over untyped trees.

An inductive family puts the invariant into the type of the tree itself. No constructor of `Exp`
builds a term that uses an unbound variable or applies an operation to an operand of the wrong
type, so a value of type `Exp callees result scope c` is well scoped and well typed by
construction. This style is called intrinsic typing, and Lean's kernel acts as the verifier, since
it checks every declaration against the types of the constructors it uses. Some invariants of
typed terms are still checked separately, as the last section describes.

Millipede has both styles side by side, which makes the difference concrete. A variable of Core is
`var (idx : Nat)`, and Core's evaluator looks it up with `cells[idx]?`, which gives `none` for an
index out of range. A variable of a typed term is a `Var scope c`, built from `zero`, the innermost
variable, and `succ`, one binder further out, so it is a de Bruijn index together with the evidence
that it is in range and has type `c`. Its lookup `Var.get` has the type
`Var scope c → Store scope → c.lean` and no case for failure, because no `Var` points outside its
scope.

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
| `Core.Atom.var`, `Core.Exp` | `Millipede/Core/Syntax.lean:25`, `:127` |
| `Core.Atom.eval` | `Millipede/Core/Sem.lean:222` |
| `Typed.Var` | `Millipede/Translate/Term.lean:118` |
| `Typed.Var.get` | `Millipede/Translate/Term.lean:132` |
| `Typed.Place`, whose scope is a parameter and whose type is an index | `Millipede/Translate/Term.lean:332` |

## Types computed from values

The computation of types from values is what gives a scope index a meaning when the term runs.
`Store` is defined by recursion on a list of codes and gives a Lean type, the nested tuple of their
values, so the store of a scope whose innermost variable is a `u64` and whose next is a `bool` is
`UInt64 × Bool × Unit`. `Fun` likewise maps a list of codes and a result type to the curried
function type over them. Defining a type by recursion on a value of an inductive type is called a
large elimination, and it plays the part that templates play in C++ and associated types in Rust,
except that it is an ordinary recursive function on an ordinary list.

These functions are where the cost of the style concentrates. A value of `Store (c :: scope)` has to
be unfolded to a pair before a proof can take its first component, and rewriting the list inside
the type changes the type of every value that mentions it, which then needs a cast. `simp` handles
such goals badly, so the project's rule is that functions computing types are unfolded only by the
partial evaluation that writes a normal form, and never in a proof about a program.

| name | where |
|---|---|
| `Typed.Store` | `Millipede/Translate/Term.lean:103` |
| `Typed.Fun` | `Millipede/Translate/Term.lean:183` |
| the rule | `doc/agents/STYLE.md`, Lean rule 2, and the module doc of `Term.lean`, lines 22 to 24 |

## The arguments and their uses

Each of the four arguments of `Exp` rules out one kind of malformed body, and each is used at a
known place in the denotation or the soundness proof.

| argument | what a term cannot do | where it is used |
|---|---|---|
| `callees` | call a function outside the list | `call` takes the evidence `g ∈ callees`, which the proof of `Exp.sound` turns into the callee's agreement with `setting.agree.of_mem mem`; the arguments' types come from the callee's parameters, through `Args scope g.params` |
| `result` | return a value of the wrong type from anywhere in the body | `ret` takes an `Atom scope result`, whatever the type `c` of the term around it |
| `scope` | name an unbound variable, or use one at the wrong type | `letIn` types its body in the scope `c :: scope`, and `Var.get` has no failure case |
| `c` | apply an operation to operands of the wrong type | `bin` takes two atoms of `s.code` and has the type `(binResult op s).code`, and the denotation hands each value on as a `c.lean` |

`callees` does more than check names. A `Callee` holds the callee's parameters, result and symbol,
and its normal form as a Lean constant, which the denotation of a call applies without unfolding.
So the normal form of a caller calls the normal form of its callee by name, as object code calls a
symbol.

A callee imported from another module has no body in the caller's environment at all. `mp def`
declares the normal form `@[no_expose]` and noncomputable and keeps the Core term private, so the
public `.olean` that an importer loads holds the callee's name, type and contract and nothing of
its body, and an edit of the body leaves that file byte for byte the same. The compiler likewise
compiles a module against a list of `Core.Decl`, each a symbol, a signature and bounds on cost and
stack, which carries a body only for a function marked `inline`.

A callee defined earlier in the same module is the one case where the body is present, because
Lean elaborates a module in one environment. There `mp def` seals the body instead. It makes each
normal form irreducible once its own proofs are made, and the kernel checks each later proof again
with the bodies of the module's other functions as opaque constants.

The soundness theorem is stated for a `Setting callees`, which holds the evidence that each
callee's Core meaning agrees with its normal form, so the proof of `f.denote_eq` reads its callees
only through their agreements. A proof about the normal form `f` reads them only through their
contracts, and the compiled call names the callee's symbol and signature.

The continuations of the denotation are indexed the same way. A `Kont result scope c A` has one
continuation for each way a term can end, a `return`, a `break`, a `continue` or reaching its end.
The one for `return` takes a `result.lean` and the one for the end takes a `c.lean`, so a returned
value and a term's own value cannot be confused. A `guard`, the obligation of a `requires` clause,
takes its predicate as a `Store scope → Prop`, so a precondition is stated over the Lean values of
the variables in scope.

| name | where |
|---|---|
| `Exp.bin`, `Exp.call`, `Exp.letIn`, `Exp.ret`, `Exp.guard` | `Millipede/Translate/Term.lean:1184`, `:1208`, `:1214`, `:1242`, `:1249` |
| `Kont` | `Millipede/Translate/Term.lean:995` |
| `Setting` | `Millipede/Translate/Sound.lean:1087` |
| `calleeOf`, which builds a `Callee` from the callee's name | `Millipede/Meta/Translate.lean:831` |
| what an importer sees, and the sealing within a module | the module doc of `Millipede/Meta/Command.lean`, lines 38 to 52 |
| the tests of what an importer sees | `Millipede/Examples/MultiImporter.lean`, `scripts/test-multimodule.sh` |
| `Core.Decl`, `compileUnit` | `Millipede/Core/Decl.lean:40`, `Millipede/Compile/Driver.lean:499` |
| `Exp.sound`'s case for a call | `Millipede/Translate/Sound.lean:1244` |

## Invariants left to checks

Not every invariant goes into the indices. A join is a node around an `if` or a `match` that is
followed by more statements, whose branches give back the variables they assign so that what
follows runs once. `Exp.ok` says that each join and each loop names every variable of the scope that
its branches or body assign, and it is a `Bool` function on terms that the kernel evaluates as part
of `Erases`. `Args.ok` and `Param.wf` are `Bool` functions too, and records such as `Callee` and
`Ctor` carry proofs as fields beside their data, which their docs mark as a mix of data and
evidence.

My reading, which no decision records, is that these properties stay outside the indices because
each would have to be threaded through the type of every constructor and kept by every function that
builds terms, while a decidable check costs one evaluation. The shape of a `match` shows a related
trade, which `doc/decisions.md` does record. A `match` is a chain of terms, one for each
constructor, so that the typed term stays one inductive type and `Exp.sound` stays one induction,
and `Exp.ok` checks that the links of the chain agree.

The compiler itself never sees a typed term. Everything after `mp def` works on Core, whose syntax
carries types as data and has no indices, and on Flat and Lin below it. The typing of Core is
extrinsic, since the checker `Check.fn` is a function over terms without indices, and
`TypeSound.fn_fits` proves that a function that passes it gives back values that fit its signature.
Again by my reading, a pass such as inlining or lowering over intrinsically typed terms would have
to prove equations between indices in the middle of transforming code, and the extrinsic style
keeps those proofs apart from the pass.

| name | where |
|---|---|
| `Exp.ok` | `Millipede/Translate/Term.lean:1325` |
| `Ctor` | `Millipede/Translate/Term.lean:1144` |
| the chain of arms | `doc/decisions.md`, lines 576 to 586 |
| `Check.fn` | `Millipede/Compile/Check.lean:368` |
| `TypeSound.fn_fits` | `Millipede/Compile/TypeSoundFn.lean:188` |

## Words

The following table gives the words this note uses, with the nearest idea from a conventional
compiler.

| word | meaning | nearest conventional idea |
|---|---|---|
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

Is a call compiled and proved against the callee's body? It is not. An importer's environment and
the compile of an importer hold no body of an imported callee, apart from the Core body of a
function marked `inline`. Within one module the bodies are present but sealed, and every proof that
reaches a callee goes through its agreement or its contract, as the section on the arguments
describes.

How does an importer hold a callee that has no body? A Lean environment is a map from names to
constants, together with the module's imports and the state of environment extensions, such as the
registry of `mp` functions. The kernel checks each declaration against the environment as it stands
and then adds it, and later terms refer to it by name. A constant is one of eight kinds, and several
of them have no value, so a constant with a name and a type and nothing else is ordinary.

| kind | value | what the kernel does with it |
|---|---|---|
| definition | a term, with hints for unfolding | unfolds it on demand |
| theorem | a proof | treats it as a fact and seldom unfolds it |
| opaque | a term | never unfolds it |
| axiom | none | treats it as a constant of its type that does not reduce |
| inductive type, constructor, recursor | none | gives them built-in rules, such as a recursor reducing at a constructor |
| quotient | none | gives the quotient primitives built-in rules |

In a module, Lean adds two versions of each constant. The private version is the real definition or
theorem, which the defining module uses and which goes into its `.olean.private`. The exported
version goes into the public `.olean`, which is all that a plain `import` loads. A theorem is
exported as an axiom with its statement, and a definition that is added while the environment is
not exporting is exported as an axiom with its type. `mp def` declares each normal form
`@[no_expose]` and so gets the second case, which the seeded bug of `MultiImporter.lean` confirms,
since without `@[no_expose]` an importer's `unfold` of the normal form succeeds.

An importer therefore holds a callee's normal form as an axiom, which it can name, apply and state
theorems about, but which neither the kernel nor any tactic can reduce, because the importer's
environment holds nothing to reduce. The importer trusts that the defining module's build checked
the real definition, as a linker trusts an object file, and the split is close to an OCaml `.cmi`
without its `.cmx`, which is what carries bodies across modules for inlining. A module that wrote
`import all` would load the private versions too, which is why `mp` commands refuse to run in one.
The module doc of `Millipede/Meta/Command.lean` says that the public part also records the axioms
each declaration depends on, so that every normal form and theorem depends on the same three
standard axioms, and `Millipede/Tests/Axioms.lean` checks that list for the headline theorem.

| name | where |
|---|---|
| `ConstantInfo` | the toolchain's `src/lean/Lean/Declaration.lean:430` |
| the exported version of a constant | the toolchain's `src/lean/Lean/AddDecl.lean:101` to `:126` |
| the module system in this build | `experimental.module = true` in `lakefile.toml` |
| the refusal of `import all` | `doc/decisions.md`, line 91 |
