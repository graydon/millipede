# The elaborator: normal forms, proofs and automation

These notes cover how `mp def` builds a function's normal form and proves its theorems, and how a
proof by hand names its goals. `doc/REFERENCE.md` describes what a user writes, and `doc/PROOFS.md`
describes the proofs of the compiler.

## The verified translation

- `f.denote_eq` follows from one theorem proved once, `Typed.Exp.agrees` of
  `Millipede/Translate/Sound.lean`. A body is elaborated to a typed term, an inductive of
  `Millipede/Translate/Term.lean` with two meanings: its erasure, which is the Core term `f.core`,
  and a typed denotation into Lean values in the `Option` monad, whose partial evaluation by `dsimp`
  in `Millipede/Meta/Translate.lean` is the normal form `f`. Where the denotation gives a result,
  the Core meaning of the erasure gives its encoding, in every environment where each callee agrees
  with its own normal form. `f.denote_eq` is that theorem at the function's term, with `f.core` and
  `f` equal to the erasure and the denotation by `rfl`.
- A call names the callee's normal form as a constant and reads it only through the callee's
  `g.Agrees`, so the theorem's premises are the callees' agreements and `checkSealed` judges the
  proofs as any other.
- `mp def` refuses a body that no typed term covers, so every function with a normal form has
  `f.denote_eq`. Typed terms cover scalars, `()`, arrays, structures with or without ghost data,
  refinements, enums and `Result`s at any indices; field and element reads and writes and `replace`;
  `if`, `match` and range loops with `break`, `continue` and `return`; reference parameters; slices,
  readers and writers; generic bodies; and calls of functions and externs.
- Symbolic evaluation of each Core term does not scale: it splits each `if` into both paths for the
  rest of the body, so its cost doubles with each `if` in sequence, and its proof terms make the
  kernel's check cost more than the tactic. These times of `scripts/bench/elaborate.sh` on modules
  of `scripts/bench/gen.py` show the difference, with a module paying about 3 s once for the first
  `checkSealed` of each kind of theorem:

  | module | translation | symbolic evaluation |
  |---|---|---|
  | 20 statements, 5 `if`s | 9.8 s | 60 s, `denote_eq` not proved |
  | 40 statements | 7.8 s | over 400 s |
  | 40 statements, 2 loops of 8 iterations | 9.3 s | 240 s, `denote_eq` not proved |
  | 10 `if`s in sequence, each calling an extern | 7.6 s | 173 s, nothing proved |

  For a function of 10 statements after the first of its module, the typed term and its partial
  evaluation take 0.14 s and `denote_eq` 0.3 s; at 40 statements, 0.6 s and 0.9 s.

- The translation assigns `Eq.refl` and leaves the check to the kernel, because the elaborator's
  `rfl` unfolds decidability instances and times out.
- A normal form that a typed term defines has opaque reducibility hints, so the kernel compares a
  call by its arguments before it unfolds the callee. With the usual hints, five calls of
  10-statement functions took four minutes and failed `checkSealed`.
- The typed denotation computes Lean types from type codes, which `simp` is never asked to see
  through, so no proof about a program unfolds it.

## The shape of the normal form

- The denotation is in continuation-passing style, with four continuations for `return`, `break`,
  `continue` and the end of the term. A continuation copied into both branches of an `if` would
  double the normal form with each `if`, and monad laws hold only up to propositional equality, so a
  direct denotation gives binds that no `rfl` equates with the normal form.
- An `if` copies what follows into both branches only when nothing follows in its block or one
  branch always leaves the block. Any other `if` joins: its branches give back the variables they
  assign as a tuple, and the kernel checks with `Exp.ok` that the tuple names every variable a
  branch assigns. A join whose branch may `return` is read after it with `Loop.afterIf`, and one
  inside a loop whose branch may `break` or `continue` with `Loop.afterLeave`, whose `return` is
  `throw ()` in a loop without `return`, since `vcgen` reads `throw` and not `none`.
- A `match` is a chain of typed terms, one per constructor in tag order, so that the typed term
  stays one inductive type and `Exp.sound` stays one induction. Each link erases to the Core `match`
  with dummy arms before its tag, `Exp.ok` checks that the next link matches the same variable at
  the next tag, and `Ctor.split` says the link's Lean `match` takes its arm exactly when Core does.
  The partial evaluation leaves one Lean `match`.
- A loop is `Loop.run range limit init body` over the variables it assigns, carried as a tuple in
  declaration order, which mirrors the Core loop step for step, so `Loop.eval_agrees` covers every
  loop. The normal form tests the static bound as Core does, because without the test a loop past
  its bound returns in the normal form while Core is stuck, and `denote_eq` would be false. A loop
  without `return` returns `Empty`, and after one with `return` the normal form tests `Loop.after`.
- A `requires` clause or an accessor's precondition is a guard that erases to what it guards and
  whose denotation is `if pre then … else throw ()`. The test is the predicate's instance unfolded,
  or classical where there is none, wrapped in `id` at the predicate's type so that `split` matches
  it.
- A field is a node carrying the projection and the constructor, with evidence that holds by
  evaluating the instance `deriving Data` writes, so `Eq.refl` proves it. A reference parameter is
  two cells, as Core lays them out: its own, of code `Code.ref`, and the target below the
  parameters.
- A call passes arguments by value as atoms or by reference as places borrowed in `let`s around the
  call. `genArgs` binds the computed arguments first, left to right, and then the borrows, so an
  argument written after a borrow, as in `peek (&b) (b.len - 1)`, is computed before it. A place
  without elements resolves to the same path whatever lies above it, `Place.resolve_static`, so the
  denotation agrees with Core with no fact of disjointness. Places with elements would resolve after
  a callee's write to an earlier place, so `Exp.ok` allows a place with elements only when it is the
  call's one place passed by reference.
- A structure with ghost data is built and updated by its checked constructor, `Op.ghost`. `dsimp`
  does not enter proofs, so the partial evaluation evaluates a structure under each projection that
  still names a typed term.
- Checked arithmetic `+?`, `-?` and `*?` lowers through `Exp.checked` and `checkedK` to `Result`
  without `let` bindings inside `checkedResult`, because `partialEval` runs `dsimp` with
  `zeta := false` and must unfold the result code directly. On `usize`, addition and multiplication
  require sums and products below `2^32` in `checkedK`, so the typed denotation stays independent
  of target word width.
- A slice's typed code `Code.span` pairs a `Core.Path` with a `Typed.Fields` chain from the root
  cell variable in `Place.span` and `Args.span`. Both top-level arrays and static array fields of
  variables and references then use `Fields.span_at` and `Fields.setK_span_at` in the soundness
  proof, and `Meta/Translate.lean` unfolds `Typed.Fields.get` and `Typed.Fields.setK` during partial
  evaluation.
- A shared borrow `&⟨…⟩` binds the constructed structure to a temporary before the statement via
  `requireExt`, just as `&"…"` does for string literals, and `genericCall` defers unannotated
  anonymous constructors and borrows of them until other arguments determine type parameters.
- `autoTactic` passes the structure declarations reachable from an `atomic` function's exclusive
  parameters to `grind`, and `Meta/Data.lean` provides `Data.Fits` instances on `Result` and pair
  types over `Data.Fits` payloads, so `grind` equates rebuilt records when an `atomic` function
  lends one field of a parameter to an atomic callee without altering global `deriving Data`
  attributes.

## The proofs `mp def` attempts

- A function's `safe` and `contract` hold in every environment that meets its callees' specs, while
  `denote_eq` takes each callee's agreement with its normal form. The postcondition of `g.coreSpec`
  says the result is the normal form's wherever it gives one. A normal form tests its precondition
  first, so `g.pre_of_isSome` says a result means the precondition held, and a caller whose normal
  form gave a result called `g` only where `g`'s spec applies.
- `mp def` proves `f.safe` from `f.denote_eq` and either `f.spec` or a triple saying only that the
  normal form gives a result, which `vcgen` proves with the invariant `True` for each loop. An
  unproved `f.safe` is an error once `f.spec` is proved, and before that it waits for `mp prove`.
  `f.safe` of a function without `ensures` is not tried from that triple, which is then `f.spec`.
- Each proof has its own heartbeat bound, `mp.proofHeartbeats`, and running out leaves the theorem
  unproved with a message. The tactic of `f.spec` runs without error recovery, so a false
  specification stops at the first condition `grind` cannot prove, which the message shows.
- `vcgen` is handed `Spec.bind_ite`, which verifies the statements after an `if` once, under the
  hypothesis `x = some r` that names the `if`'s result. It loses nothing, since the `wp` of an
  `Option` program is a test of its result. Without it the conditions double with each `if` in
  sequence: 10 `if`s took over 900 s, and take 5.8 s with it. `grind` reads the hypothesis with
  `Option.bind_eq_some_iff`, the checked operations' definitions, and, for each callee `g`, that a
  result of `g` meets `g.Post`, from `g.spec` and `g.pre_of_isSome` by `Triple.post_of_eq_some`.
- `grind` leaves its proofs in place, because an auxiliary theorem would state a hypothesis naming
  the callee, and `checkSealed` refuses a statement about another function.
- `grind` may instantiate to generation 32 rather than 8, because each write of a run derives its
  fact from the one before, and a run of six writes passed the default.
- `mp.autoProve`, true by default, may be set false for one `mp def`, which then leaves its
  specification to `mp prove` without trying the automation. The generated functions of the layout
  commands and `Lib/Bytes.lean` use it, where a failing `grind` costs seconds and hides the goal.
- `f.pre_of_isSome` first applies `Millipede.pre_of_isSome_guard`, which unifies with the test at
  the head of the normal form. `simp` alone reached its step limit on the LZ4 encoder.
- `Proofs.loopWorlds` counts every loop of a block but skips loops inside a `match` arm.

## Sizes in proofs

- `usize` is another name for `Nat`, added by `Lean.addAlias` in `Meta/Ops.lean`, because `omega`
  matches a comparison's type against `Nat` syntactically. A goal shows `Nat` where the source says
  `usize`. A notation would make `usize` a token, and so a keyword wherever `.usize` is written.
- `mp def` ends a function's precondition with `x < 2 ^ 32` for each size `x` it takes by value, at
  the right end of the chain of conjuncts. `g.Agrees` holds for every Lean argument where the normal
  form gives a result, while the Core contract covers only arguments that fit their types, so the
  normal form's test must bound each size. Reading the bound from the type would need an invariant
  that every value of a run fits its type, carried through every case of `Exp.sound`; that invariant
  is open work, and `doc/decisions/effects.md` lists a limit that waits on it.
- The bound is the numeral `2 ^ 32`, which `sizeMax` names and `omega` reads, and not `Word.max`,
  because a pure function's contract names no width and a size fits a 32-bit word only below it.
  When 64-bit sizes exist, a function that asks for them has a width in its contract and its bound
  becomes `x ≤ Word.max`.
- A size inside a structure argument is not bounded by the precondition, so such a structure needs a
  ghost field that bounds it, as `Links.codes` and `Cache.fits` do. A callee whose `usize` parameter
  no precondition bounds leaves every caller's `safe` and contract unproved, with the goal `decide
  (y + 1 ≤ 2 ^ width.bits) = false`.

## Named constants in proofs

- A size or limit is a named `abbrev`, which a body reads as its value but a contract keeps as
  a name, and `omega` and `simp` read a name as an unknown, though `grind` unfolds an `abbrev`.
  `mp def` therefore states `f.Pre` and `f.Post` with each named constant replaced by its value,
  and `mp_vcgen` runs `mp_unfold_consts` on every goal, which does the same to the goal and its
  hypotheses, so that a loop invariant's constants are numbers too. The automation of `mp def`
  leaves its goals as they are, since `grind` unfolds an `abbrev` itself. A proof that unfolds a
  contract, its own or a callee's, by `vcgen`, `simp` or `unfold`, reads numbers, and no proof
  names a constant to unfold it.
- `VcNames.constValue?` recognises a named constant as an `abbrev` without universe parameters, of
  `Nat`, `Int` or a fixed-width integer type, whose value is a numeral, a character literal, a
  scalar coercion or `+`, `-`, `*`, `/`, `%`, `^`, a bitwise operation, a shift or a negation of
  numerals, characters and other named constants. Character coercions outside bodies allow
  definitions such as `abbrev tag : UInt64 := '#'`, and `VcNames.constValue?` handles `Char.ofNat`,
  `Char.toNat` and `Coe` nodes so specifications unfold them to their codes too. Constants of
  Lean's modules and of `Millipede.Meta` and `Millipede.Core` keep their names, because lemmas such
  as those about `sizeMax` and `UInt8.size` are stated of the names. So does a `def`, such as the
  prime of Poly1305: lemmas about it are stated of the name, and `rw` matches a `def` only as
  written, where it sees through an `abbrev`. Unfolding every `def` of a number broke the proof of
  `polyBlock`, whose `rw` with a lemma about `prime` found the number in its place.
- Constant folding in `Meta/Check.lean` evaluates concrete binary, checked, comparison, boolean,
  bitwise negation and scalar conversion expressions on constants before Core when their operands
  contain no generic placeholder and `Core.BinOp.apply`, `Core.CheckedOp.apply` or `Core.UnOp.apply`
  succeeds under 32-bit width rules. Expressions that fail an obligation or exceed `usize` 32-bit
  bounds remain unfolded so safety obligations still refuse them. `Nat` constants resolve directly
  with `.toUInt64` and the other scalar conversions, while `.toUInt64` above `2^32 - 1` stays a
  literal of `UInt64` without failing 32-bit `usize` checks.
- The replacement is up to unfolding definitions, so the kernel checks the theorems unchanged. The
  cost is that `f.Pre` and `f.Post`, as the generated statements show them, hold the numbers, and
  the source alone holds the names. Goal-only unfolding leaves the names in a contract that a proof
  unfolds later, as a callee's precondition at a call or the function's own postcondition after a
  loop, and custom equation lemmas for `f.Pre` add theorems of their own to every function.

## Invariants and names in proofs by hand

`doc/REFERENCE.md` describes the `invariant` clause, the goal and hypothesis names of `mp_vcgen` and
`mp_case`. These are the reasons behind them.

- The clause is Lean's own `invariant` clause of `for`, so no syntax is added.
  `Meta/LoopClause.lean` elaborates it after the normal form is built, where nothing in the body
  shadows its names.
- A loop with a clause is `Loop.runWith`, equal to `Loop.run` by definition, so `denote_eq` and the
  compiled code are unchanged. `Loop.runWith_spec` states the four parts of the proof as premises,
  each behind a label `Loop.Origin`, which `Meta/VcNames.lean` reads to name the goal and then
  clears, since `vcgen` itself names goals only by position.
- Lean's `forIn` rule asks a loop that stops early for the invariant at the whole range. A rule that
  asked for it where the loop stopped would need the reason it stopped, which the state does not
  hold.
- A goal is named by its part of the proof and then its branches, so a proof addresses a subtree by
  a prefix and a path's end by a suffix. A name in the middle of a path is not matched, so
  `loop_step` does not also address `obligation.loop_step`. An arm of a `match` on a call's result
  carries the callee's name, because a function often matches several calls and `ok` alone would not
  say which. Using branch kinds instead of numbering branches or quoting an `if`'s condition keeps
  names stable under edits.
- `Meta/Branch.lean` wraps each branch in `Branch.arm name x`, which is `x` by definition and a
  `@[spec]` rule, so plain `vcgen` sees the goals it saw before. `mp_vcgen` passes
  `Branch.arm_spec`, whose label `Branch.Taken` names the goal. A `match` with one arm or on several
  values, an `if` on a proposition, and a branch not of `Option` type carry no name.
- Names are strings in `Loop.Names`, `Loop.Origin` and `Branch.arm`, because a program's term holds
  them and the code audit refuses a term that mentions `Lean.Name`.
- A hypothesis is named after the callee rather than the bound variable, because a `match` on a call
  binds none. A repeated name is numbered from its second time, so an edit changes a name only when
  it adds the same callee or branch ahead of it on the path. Facts of index checks, values a `match`
  arm binds and final values of `&mut` arguments stay anonymous, and a proof that bound anonymous
  hypotheses by position with `rename_i` breaks when some gain names.
- `mp_vcgen` closes contradictory goals syntactically, because `contradiction` on every goal used up
  the LZ4 encoder's heartbeats, and leaves `decide p = true` unrewritten because rewriting it to
  `p` makes `grind` instantiate far more lemmas.
- In a proof by hand, an invariant given to plain `vcgen` is elaborated where a binder of the body
  may shadow its names, and `‹_›` of unknown type takes the first hypothesis.

## The time to elaborate

- The partial evaluation and the automatic `spec` proofs, where the slowest modules spend most of
  their time, stay as they are, because `scripts/meta/generated.txt` stores their results.
- `checkSealed` builds its sealed kernel environment from the one just after the imports rather than
  from the file's checked environment, because the file's environment waits until the kernel has
  checked every declaration so far, one after another in the background, and a proof of a few
  milliseconds could wait five seconds. Only a refusal waits for the retry in the checked
  environment. The retry is needed: a lemma Lean realizes on demand, such as the splitter of a plain
  definition's `match`, can use auxiliary constants that the elaborator's environment does not find
  but the kernel's holds, as `smallFirst` of `Tests/Meta.lean` shows. `doc/decisions.md`, under
  "Modularity", states why no check is dropped.
- The first proof of a module that needs a callee `g`'s arguments to fit its Core types proves the
  private theorem `g.admits_mp`, that arguments meeting `g`'s precondition fit its signature, and
  every later call cites it. It mentions only `g`'s precondition and signature, so `checkSealed`
  checks it with every body sealed. A generic callee has none, and neither has a callee whose
  theorem fails, so their calls prove the fit at the call. `admitsTactic` discharges `Data.Fits`
  values and slices, including enum fields inside nested records, arrays of enums, and records with
  ghost fields, with `Data.admits_of_fits` and `Effect.admitsPassed_slice` using `mp_admits_disch`,
  calling `mp_split_admits` only when an enum or `Result` without `Data.Fits` stays unclosed, so
  `calleeAgreement` does not split `Data.Fits` enums per callee.
- `Core.CostSized.factOf` extracts slice bounds through `let` bindings, `seq` blocks, base places
  of subslices, and array constructors, so `for x in s` over reader views such as `restSlice` and
  `takeSlice`, or over computed subslices, is costed linearly in the base slice's symbolic length
  instead of `sizeMax`.
- The automatic attempt at `spec` runs `grind` with `verbose := false`, because the diagnostics of a
  failed attempt at `putBytes` of `Examples/Features/WireA` ran to 7 MB and took 85 s to print.
- Every module of a program loads the shared object of `MillipedeElab`, the modules the elaborator
  runs or cites, so none starts until those are compiled and linked, about 135 s into a clean
  build, while the proofs about the compiler build beside the programs. `scripts/build-profile.sh`
  prints the times and the critical path. The longest chain after the shared object runs through
  `Lib/Bytes`, `CtA`, `Poly1305`, `Aead` and the WireGuard modules, where `WgHandshake` and
  `WgRecv` take about 105 and 90 s, and the next through `Lib/Writer`, `BitReader`, `Huffman`, `Inflate`, `Deflate` and
  `GzipTool`. The LZ4 codec has a function for each part of a sequence, and its modules
  `Lz4Decode` and `Lz4Encode` take about 35 and 120 s.

## String literals

- A string literal, `"text"`, `#b"…"` or `#x"…"`, is expanded by the checker into the array literal
  `#v[…]` of its bytes before the array literal is checked, so the typed body, the Core term and
  every proof are those of the array written out. `Tests/MetaLiterals` checks that each form and its
  twin written as `#v[…]` have the same Core body, and `scripts/test-generated.sh` stores the
  generated statements of these tests and of the examples written with literals.
- An expected array type fixes the literal's length, and a mismatch names both lengths. With no
  array type expected the first byte is written `(b : UInt8)`, so the array's elements are bytes,
  where a bare numeral would be a word.
- `&"…"` binds the literal to a temporary `let` that runs before the statement, through the same
  list of statements that an accessor's `require` uses, and borrows the temporary. A literal has no
  effect, so evaluating it before the statement keeps the statement's meaning.
- Outside a body `#b"…"` and `#x"…"` expand to the `Vector UInt8 n` of their bytes, so a contract
  can state test vectors in hex. `"text"` stays Lean's `String` there, because Lean gives that
  syntax its own meaning.
- A fill, `.replicate n x` or `Vector.replicate n x`, and a join `a ++ b` of literals are expanded
  by the same path into one array literal, so a fill adds nothing to Core either. The spelling is
  Lean's own, which keeps a contract's meaning of it the same as a body's. A fill copies only a
  numeral or a character, since copying an expression with effects would run them `n` times, and
  `++` joins only literals, since a join of arrays held in variables would be a copy that Core does
  not have. At most one fill takes its count `_` from the expected array type.
  `Tests/MetaLiterals` compares each form with its twin written out.

## Private functions

- `mp def` reads the visibility as Lean's `Visibility.isInferredPublic` does outside a `public
  section`, so a function without a mark is private, and it refuses one without a mark inside a
  `public section`, so that a module's interface is the functions it marks `public`, whatever its
  sections. The accessors that `mp bitfield` and `mp flags` make and the constant of `mp table`
  are written `public mp def`, as the structure and the model definitions beside them are public.
  `mp def` names a private function as Lean names a private declaration, `mkPrivateName` of its
  full name. Every name it
  derives, `f.Pre`, `f.spec` and the rest, is then private too, with no other change to how the
  declarations are made, and Lean keeps all of them from the module's public part. The Core term's
  name strips the prefix first, so a function never gets two.
- The records of a private function and of its contract theorems are exported only at the private
  level of the olean, which a file that only links imports, and the unit's interface at the
  exported level leaves its declaration out. `M.interface` is that public interface. The full
  interface stays beside the object, because the link's proofs index the unit's exports.
- The unit's object keeps a private function's symbol global, since `FnPlaced.global` and the
  link's proof of resolution take every symbol of a unit to be global. Its name, `_private.M.0.f`,
  is unique to its module, and no other module's compile can call it, since it sees no
  declaration. `mp emit` writes the symbol as a local one, where a system linker could otherwise
  link C to it, and `mp build` refuses a unit that imports another unit's private symbol. Making
  the symbol local in the unit's object itself needs the link's proofs to resolve a relocation to
  a local symbol of the same object, which is left for later.
- Lean does not refuse a public declaration that `addDecl` adds under `withExporting` and that
  names a private constant: a public `f.Post` naming a private `g.Post` failed only in its equation
  lemmas, with a message about `rfl`, and the examples' public contracts name private constants of
  their own, such as Lean's auxiliary proofs, without complaint. So `mp def` checks the public
  contract and the normal form's type itself for private Millipede functions and the names made
  for them, and names the function. A public `inline` function's body is
  Core data in the interface, which Lean does not check, so `mp def` refuses one that calls a
  private function, rather than leaving the importer's compile to fail.
- The refusal in `mp def` holds whatever a source file says, and `scripts/lib/lean-code.pl`, which
  `scripts/test-modularity.sh` and the pre-commit hook run, refuses the `public section` itself in
  a file that declares an `mp def`, so the examples, the library and the tests mark each
  declaration that an importer, a program, a C harness or a test names. The elaborator's messages
  name a private function by its full private name, `_private.M.0.f`, so the tests whose
  `#guard_msgs` quote a function's name mark that function `public`.
- Automatic inlining of small private functions lives in `Compile/Inline.lean` through `canInline`
  and `autoInlineLimit`, set to 32 Core nodes measured by `expNodes`, instead of setting
  `Core.Fn.inline` in `mp def`. Leaving `Core.Fn.inline` false keeps `Decl.inlineBody` as `none`
  and leaves every module interface, generated `f.core` constant and `scripts/meta/generated.txt`
  entry unchanged.
- `canInline` accepts a concrete function with `isPrivateSym`, no refusal from `InlineShape` and at
  most `autoInlineLimit` Core nodes, while `Inline.module` substitutes once over `m.fns.take i`.
  Single-pass substitution keeps expansion linear on call chains, public non-`inline` functions are
  never substituted, and unsubstitutable private functions skip auto-inlining silently without
  warning.
- `Millipede/Tests/FrontInline.lean` and `Millipede/Tests/MetaAutoInline.lean` test small private
  auto-inlining, the 32-node limit, public non-`inline` non-inlining and interface invariance, and
  `scripts/test-multimodule.sh` verifies that `MultiPrivA.countDigits` links and runs with `digitVal`
  kept local in the object while private contract edits rebuild no importer. `MultiPrivA.countDigits`
  emits zero call instructions on x86-64 by auto-inlining `digitVal`.

## Known limits

- A numeral on the left of a wrapping operation is slow to elaborate and to check: `180000 -% a -%
  b` took a WireGuard function 115 s, and `(now -% born) +% a +% b ≥ 180000` takes 3 s.
- A multiplication by a large numeral makes the kernel's check slow: `t * 1000000` with a
  precondition takes about 40 s where `t * 1000` takes under one. The cause is not found.
- A constant loop bound such as `0...<255` over a body that reads an array ran the kernel out of
  depth on `denote_eq` and on the equation lemmas, while a bound `min` with a parameter does not.
- An `if` before a loop has the loop verified once in each branch, which doubles the cases of a
  proof by hand.
- A join of branches that call the world keeps only that events were appended, so straight-line code
  with `if` expressions keeps more facts in an effectful function than `if` statements do.
- The kernel's checks of `f.safe` and `f.cost_le` cost 1 to 3 s a function, because `decide` reduces
  the interval analysis; a reflective check of the same analysis would cut that.
- `grind` times out on a dozen nested field assignments in one function, and sixteen `put`s in one
  function took 42 s to prove, so long runs of writes are split into helpers.
- A record of fourteen fields made every goal carry them all and took a module three minutes, and a
  literal loop of hundreds of iterations unrolls into goals that take minutes.
- Passing a lemma's list arguments as `_` can send the unifier through `List.map` and the program's
  definitions to the recursion limit, so proofs give those arguments.
- A derived `DecidableEq` of a public inductive is written `deriving @[expose] DecidableEq`, since
  without it `decide` in an importing module is stuck in the kernel. The key-value monitor compares
  phases with `Phase.exits` rather than with equality for the same reason.
- In a contract, a parameter of type `UInt8` or `UInt64` reads as its `Nat` value while a record's
  fields keep their Lean types, so a contract that applies a pure function to a byte parameter
  writes `b.toUInt8`.
- `case` and `mp_case` match a goal's tag by suffix, so a side goal can take a path's name. Side
  goals are closed before paths are dispatched by name.
- `build`, `flags`, `from` and `step` are keywords of the embedding, and a doc comment before `mp
  def` is refused, so the examples use line comments.

## Toolchain-upgrade checkpoints

- `Millipede/Meta/` depends only on Lean core and `Std`, without `Qq`, and keeps two custom
  mechanisms: `Check.lean`, because Lean's `do` elaborator erases places, `&mut`, borrows,
  linearity, and checked versus wrapping arithmetic, and `checkSealed` in `Sealed.lean`, which
  enforces intra-module sealing alongside Lean's cross-module hiding.
- Four parts of `Millipede/Meta/` read Lean internals and are checked first on any toolchain
  upgrade: `Foreign.lean`, which reads Lean's macro, elaborator, and parser tables; `Check.lean`,
  which walks Lean `do`-notation syntax directly; `keepNewConstantsPrivate`, `addEqnLemmas`, and
  export flags, which track Lean's module visibility rules under `scripts/test-multimodule.sh`;
  and `spec` and `safe`, which depend on `vcgen` and `grind` behaviour.
