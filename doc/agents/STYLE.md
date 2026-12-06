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
   with `module`, imports with `public import`, and puts its declarations in
   `@[expose] public section`. A file of elaborators uses `@[expose] public meta section`. A
   theorem about a private body proved by `rfl` is written `:= (rfl)`.
6. Check every API name against the installed toolchain's source or with `#check`, because
   training data lags the toolchain. Deprecation warnings are work items.
7. Each test suite is shown to catch a seeded bug.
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
   - State lemmas and hypotheses in simp normal form.
   - A proof over about 60 lines is a sign that a lemma is missing.
   - Models use `List`, `Nat` and `BitVec`. Code over `ByteArray` is proved equal to the model.
   - A recursive function over a large inductive pays several seconds to generate its equation
     lemmas. Give it one arm per constructor without overlapping patterns, and generate its
     equations once, in one module, rather than in each module that unfolds it.
9. Program proofs use `Std.WP` with `vcgen`.
10. What an `mp def` does is stated as its contract, `requires P ensures Q`, and a caller cites the
    callee's contract instead of unfolding it.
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
