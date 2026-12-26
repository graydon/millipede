# Style

This file holds the owner's standing rules for how Millipede's prose and Lean are written. They
apply from the first commit of the new repository. The prose rules cover design documents,
module and declaration docs, error messages, reports to the owner and replies. The Lean rules
cover every source file.

The reference for prose is the owner's Rust reference manual, `style/rust-reference-sample.texi`,
together with three design documents the owner approved, `style/sample-language.md`,
`style/sample-memory.md` and `style/sample-arenas.md`. Read the manual's reference chapter before
writing a document. The three samples show the cadence wanted; where their content differs from
`DESIGN.md`, `DESIGN.md` is right. The manual is the owner's own work, marked all rights reserved,
so it is never committed or quoted at length in the repository.

The reference for Lean is `style/readable-lean-example.md`, a before-and-after of one theorem and
its records that the owner approved.

## Prose

Docs and comments are read by someone who knows Lean but not this project, and who reads cold.

- Say what a thing is and what it does, in the present tense. Define a term once, in a plain
  sentence where it first matters, and then repeat the noun. Use nothing before it is defined.
- Join a definition to its reason or consequence in one sentence, with "which", "so", "because"
  or "when". Sentences average about 18 words and vary in length. A run of one-fact sentences
  reads as a list, and the owner finds that as hard to read as a run-on sentence.
- A paragraph is one to four sentences on one thing. Tell behaviour in the order it happens.
  Introduce an example with one flat sentence, and take the example from a test, so that it is
  known to compile.
- Leave out history: the phase that built a thing, what it replaced, what it used to be and who
  decided it. Git holds the history. Plans and their differences from what is built go to their
  own files, each with at most one closing pointer.
- Leave out detail the reader does not need to use the thing. Lead with purpose and behaviour,
  and put mechanism in a later paragraph if a reader needs it.
- Use no parenthetical asides, inline cross-references, slogans, triads, "X, not Y" antitheses,
  colon-led openers, bold lead-ins, rhetorical questions or closing summaries. Headings are noun
  phrases. A list is for things that are a list, and a sentence introduces it.
- State only what the code and tests confirm today. Prefer deleting a qualifier to adding one;
  a caveat that matters gets its own sentence.
- Present the project as an experiment with three hypotheses, and make no claim that its
  programs withstand attackers in general.

Every document an agent writes is read cold by a second agent before it lands. The reader
reports false or too-strong claims, forward references and the faults above.

### Four faults, rewritten

History. Before: "the array is borrowed (`&mut`) around the statement, not copied into the
join's tuple and back (before: three more copies of the array, `2562 * κ.word` outside the
branches)." After: "A statement `if` that writes one cell of an array borrows the array, so the
array is not copied when the branches join."

Asides and references. Before: "A loop body may assign the enclosing block's mutable variables
(`let mut` variables, `&mut` references and slices, the root's fields): in Core the loop
*carries* them (`Exp.loop`, its frame of loop-carried state): …" After: "A loop body may assign
variables bound outside the loop, and after the loop each of them holds the last value assigned
to it."

Staccato. Before: "Every value has a type. The type fixes how the value is laid out in memory.
It also says whether the value may be copied." After: "Every value has a type, which fixes how
the value is laid out in memory and whether it may be copied."

Slogan. Before: "**Liveness is linearity, not a ghost key set.** `Pool`'s keys are linear and
sealed (…): `alloc` mints one, `free` consumes one, and `Exp.wf` (…) rejects …" After: "A key is
linear and only `alloc` can create one, so each key is freed at most once, and the checker
rejects a use of a key after `free`."

## Reports to the owner

The owner is a concrete thinker with a career in production compilers and little formal
training, and a short span for long argument and lists of conjuncts. Reports are plain and
high-level, in the prose style above. A report says what changed against the goals, and measures
progress by the open assumptions of the headline theorem, not by commits or lines landed. It
says plainly when something failed, when a statement turned out false, or when an estimate grew.

## Lean

1. Recurse structurally over plain inductive types. Well-founded recursion does not unfold in
   the kernel, and `decide` gets stuck on it.
2. Write no functions that compute types where `simp` must see through them.
3. Declarations added by an elaborator need `enableRealizationsForConst`. `autoImplicit` is off.
4. Proofs use kernel reduction (`rfl`, `decide`). Compiled evaluation (`#eval`) is for tests.
5. Only the elaborator directory imports `Lean`. Every file is in Lean's module system: it starts
   with `module` and imports with `public import` only what its own public declarations need.
   Declarations are private by default, and a declaration that importers use is marked `public`,
   with `@[expose]` only when importers must unfold its body. A module of Millipede functions
   exports only its interface, so no file puts its declarations in a blanket `public section`.
   The compiler's own Lean modules and the elaborator may keep `@[expose] public section` while
   they are migrated, and a file of elaborators uses `public meta section`. A theorem about a
   private body proved by `rfl` is written `:= (rfl)`.
6. Check every API name against the installed toolchain's source or with `#check`, because
   training data lags the toolchain. Deprecation warnings are work items.
7. Each test suite is shown to catch a seeded bug. A test that compares two programs checks that
   they still compile differently, since an optimisation can make them identical and the test
   vacuous.
8. Proofs are short and driven by automation and shared lemmas.
   - For induction or case analysis over a recursive definition that ends in arithmetic, first
     try `induction x <;> intro …` then `all_goals grind [f, g, …]`, listing the definitions to
     unfold. Write cases by hand only for what remains.
   - Pass definitions to `grind [...]` per call. Do not tag recursive definitions `@[grind]`
     globally. A `grind` call that takes over a second is replaced by explicit rewrites.
   - Compare candidate tactics before writing a chain of `have` and `rw`.
   - When a block of three or more lines repeats, write the general lemma before the second copy.
   - Side conditions over instruction lists are discharged by `simp` with `@[simp]` lemmas per
     instruction, not by enumerating cases.
   - Do not `cases` or `subst` an equation with a large concrete term on one side. Prove an
     inversion lemma and rewrite with it.
   - Bounds left as side goals are closed by `omega` and a targeted `simp only` before
     `simp_all`, which halved the proof time of the AEAD's functions.
   - A linear equality between sums is proved as a lemma over fresh `Nat` variables whose context
     holds nothing else. `omega` reads every hypothesis, and with many equations of large
     coefficients in the context it stalled for minutes on one column of a field product that
     took a second as a lemma of its own.
   - State lemmas and hypotheses in simp normal form.
   - A proof over about 60 lines is a sign that a lemma is missing.
   - Models use `List`, `Nat` and `BitVec`. Code over `ByteArray` is proved equal to the model.
   - A recursive function over a large inductive pays several seconds to generate its equation
     lemmas. Give it one arm per constructor without overlapping patterns, and generate its
     equations once, in one module, rather than in each module that unfolds it.
9. Program proofs use `Std.WP` with `vcgen`.
10. What an `mp def` does is stated as its contract, `requires P ensures Q`, and a caller cites the
    callee's contract instead of unfolding it.
    - A contract of a function that can fail says when it succeeds as well as what its success
      means, so that a function that always fails does not meet it. The LZ4 encoder's first
      contract, `result = ok k → …`, was met by `return err ()`.
    - A contract states what the callee leaves unchanged that a caller relies on, such as a
      writer's end, because a caller learns nothing that a contract does not say.
    - Consecutive calls state their contracts as one relation, such as "appends these bytes", and
      a `trans` lemma composes them, rather than each call's post having its own shape.
12. Shape a program for its proof before proving it. Splitting code is cheap; a proof over code of
    the wrong shape costs build time on every later edit.
    - A loop whose body is a state machine is written as one `mp def` per state, each with a
      contract stating that state's step of a pure function `step`. The loop's invariant says the
      variables are the machine after the input read so far, and its proof cites one contract per
      arm. Written as one body, the LZ4 decoder's proof took about 230 s; split, it takes 33 s.
      WireGuard's reactor step, proved whole, ran past 20 minutes; split, each part takes seconds.
    - A function with more than one effectful branch or loop in sequence is split before it is
      proved, because its path goals multiply: `putLiterals`, with two `if`s and a loop, took 34 s
      as one function and 23 s as two.
    - A function makes at most two calls whose contracts are over the same large record, and a
      loop over an array field of a record is a call to a proved helper over the array. WireGuard's
      `netOnce`, with three such calls, ran over three minutes; split in two, it takes 4 s each.
    - A callee is passed the sub-records it needs, not a record with many `Bool` fields, on which
      `grind` splits every combination until it reaches its limit.
    - A loop that writes its output byte by byte states its invariant as one predicate over the
      whole output, such as "bytes below `i` are the input combined with the key stream", with a
      lemma for one step, so each step's proof is one `refine`.
    - Facts about the machine are lemmas over the pure model, with few parameters. One bridge
      lemma relates the code's view, such as arrays, cursors and positions, to the model. A lemma
      that takes both the code's arrays and the machine's fields is fusing the two layers, and its
      argument list shows it.
    - A loop invariant is a `Prop` structure. The part of it that covers an early return does not
      depend on the loop index, so a return meets it over the whole range.
    - A proof dispatches its path goals by name, `case <path> => exact lemma …`, and runs
      automation only on side goals, guarded so that it does not spend seconds failing on a path
      goal. Trying lemmas in turn with `first | apply a | apply b | …` is the enumeration of cases
      that item 8 warns against.
    - A specification of an external format is checked against the format's own document. The
      producer's side is a serialiser that reads as the document, the parser is proved to invert
      it on well-formed input, and the document's constraints are a `WellFormed` structure that the
      producer is proved to meet. A round trip through a spec can pass while the spec accepts
      what real implementations reject: the LZ4 spec omitted the format's end-of-block rules.
11. Write Lean for a reader who knows compilers but not this proof.
    - A theorem's doc states its claim first, in plain words that stand alone, and then the idea
      of the proof.
    - A structure's doc says whether it is data the compiler computes with, proof-only evidence,
      or a mix, and which fields are which. Every field has a one-line doc.
    - Things that travel together are a record passed explicitly, so each signature is
      self-contained. A data bundle is a record the code itself takes or returns. More than three
      or four hypotheses become a `Prop` structure grouped by meaning, and a conclusion of more
      than two or three conjuncts becomes one too. **No long argument lists in functions, theorems
      or constructors.**
    - A function returns a named record, not a tuple read with `.1` and `.2`.
    - Domain objects have descriptive names, never one letter or Greek. Project constants get a
      descriptive name or a doc. Register names stay as the assembler spells them.
    - Locals carry a short informative type ascription. Bundles are read by field, not
      destructured into short names. No implicit argument appears only in the conclusion.
    - Sections and `variable` are for truly ambient vocabulary only, one per line, each commented.
    - A module doc names its headline theorems and which lemma feeds which.
    - A proof over a few lines opens with a comment on its idea and has a comment per block.
13. A Millipede program uses the language's own forms, which exist so that contracts state what
    the code means rather than the bookkeeping of indices.
    - A parser reads a slice through a cursor, whose window carries its bounds as facts, rather
      than passing pairs of positions into a fixed array with inequalities such as `a ≤ b ∧ b ≤ n`
      in every contract and loop invariant.
    - A function that can fail returns `Result`, and one that writes its arguments only on success
      is `atomic`. A sentinel number such as `0xFFFFFFFFFFFFFFFF` for "not a number" is not used.
    - A byte that stands for a character is written as a character literal, `'='` rather than `61`,
      and fixed text is a string literal.
    - A size, limit, offset, message type or protocol constant is a named `abbrev` with a doc. A
      bare numeral is for 0, 1 and values whose meaning is plain where they stand.
    - Where a form is blocked, by a proof that does not converge or a check that refuses it, the
      plain form carries a comment naming the block, and the block is reported. The WireGuard
      configuration parser was first written as index arithmetic over ASCII codes, which no
      check refused and which read as assembly.
14. Factor shared structure and parameterise variation before writing a second copy. When two
    definitions, backends, object formats, passes, crypto routines, container operations, or
    per-instruction/per-expression proofs differ only in a few constants, widths, offsets, types,
    or lemmas, extract those differences into a small record, enum, or helper function and write
    the logic and its proof once.
