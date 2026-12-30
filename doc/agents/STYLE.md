# Style

This file holds the standing rules for Millipede's prose and Lean. The prose rules cover design
documents, module and declaration docs, error messages, reports to the owner, and replies. The
Lean rules cover every source file.

The reference for prose cadence is the owner's Rust reference manual,
`style/rust-reference-sample.texi`, together with `doc/REFERENCE.md`. The manual is the owner's
own work, marked all rights reserved, so it is excluded from git and never committed or quoted at
length.

The worked reference for Lean is `style/readable-lean-example.md`, a before-and-after example of
bundles and theorem presentation that the owner approved.

## Prose

Docs and comments are read by someone who knows Lean but not this project, and who reads cold.

- Say what a thing is and what it does, in the present tense. Define a term once, in a plain
  sentence where it first matters, and then repeat the noun. Use nothing before it is defined.
- Join a definition to its reason or consequence in one sentence, with "which", "so", "because"
  or "when". Sentences average about 18 words and vary in length. A run of one-fact sentences
  reads as a list, and a run-on sentence is equally hard to read.
- A paragraph is one to four sentences on one thing. Tell behaviour in the order it happens.
  Introduce an example with one flat sentence, and take the example from a test so that it is
  known to compile.
- Leave out history: the phase that built a thing, what it replaced, what it used to be, and who
  decided it. Git holds the history. Plans and their differences from what is built go to their
  own files, each with at most one closing pointer.
- Leave out detail the reader does not need to use the thing. Lead with purpose and behaviour,
  and put mechanism in a later paragraph if a reader needs it.
- Use no parenthetical asides, inline cross-references, slogans, triads, "X, not Y" antitheses,
  colon-led openers, bold lead-ins, rhetorical questions, or closing summaries. Headings are noun
  phrases. A list is for things that are a list, and a sentence introduces it.
- State only what the code and tests confirm today. Prefer deleting a qualifier to adding one; a
  caveat that matters gets its own sentence.
- Present the project as an experiment with three hypotheses, and make no claim that its
  programs withstand attackers in general.

Every document an agent writes is read cold by a second agent before it lands. The reader
reports false or too-strong claims, forward references, and the faults above.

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

The owner is a concrete thinker with a career in production compilers and little formal training,
and a short span for long argument and lists of conjuncts. Reports are plain and high-level, in
the prose style above. A report says what changed against the goals and measures progress by the
open assumptions of the headline theorem, while commits and lines landed come second. It says
plainly when something failed, when a statement turned out false, or when an estimate grew.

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
     globally. Replace a `grind` call that takes over a second with explicit rewrites.
   - Compare candidate tactics with `leanq try` before writing a chain of `have` and `rw`.
   - When a block of three or more lines repeats, write the general lemma before the second copy.
   - Discharge side conditions over instruction lists with `simp` and per-instruction `@[simp]`
     lemmas rather than enumerating cases.
   - Do not `cases` or `subst` an equation with a large concrete term on one side. Prove an
     inversion lemma and rewrite with it.
   - Close side bounds with `omega` and a targeted `simp only` before `simp_all`.
   - Prove linear equalities between sums as small lemmas over fresh `Nat` variables with clean
     contexts so `omega` does not scan unrelated hypotheses.
   - State lemmas and hypotheses in simp normal form.
   - A proof over 60 lines is a sign that an abstraction or lemma is missing.
   - Models use `List`, `Nat`, and `BitVec`; code over `ByteArray` is proved equal to the model.
   - Give recursive functions over large inductives one non-overlapping arm per constructor, and
     generate their equation lemmas once in one module rather than in every importing module.
9. Program proofs use `Std.WP` with `vcgen`.
10. What an `mp def` does is stated as its contract, `requires P ensures Q`, and a caller cites the
    callee's contract instead of unfolding it.
    - A contract of a fallible function says when it succeeds as well as what success means, so a
      function that always fails cannot satisfy it.
    - A contract states every unchanged quantity that a caller relies on, because callers learn
      nothing a contract omits.
    - Consecutive calls state their contracts as one relation, such as appending bytes, with a
      `trans` lemma composing them instead of bespoke postconditions per call.
11. Write Lean for a reader who knows compilers but not this proof, following
    `style/readable-lean-example.md`.
    - Every module doc opens with its purpose and theorem map. Every theorem doc states its claim
      first in standalone plain words and then the proof idea. Every `structure` doc states
      whether it holds data, proof-only evidence, or a mix, and every field carries a one-line
      `/-- ... -/` doc comment.
    - Group related inputs and hypotheses into named data and `Prop` structures. Keep theorem
      signatures to at most 6 binder groups and at most 4 explicit hypotheses. Conclude one named
      predicate or `∃ final, NamedOutcome ...` instead of an anonymous existential with three or
      more conjuncts. Functions return named records instead of tuples read via `.1` and `.2`,
      and no implicit argument appears only in the conclusion.
    - Move repeated control-flow, slicing, and state-update plumbing into reusable layer-level
      combinators instead of repeating raw PC or index arithmetic. Attach small
      frame-preservation lemmas as methods on the bundle so callers avoid repeated projection
      unfolding.
    - Name domain objects descriptively, never one letter or Greek, while architectural register
      names stay as the assembler spells them. Name intermediate states by stage, such as
      `afterPre`, `afterBranch`, and `final`. Join branches into a post-branch outcome before a
      shared tail instead of writing an inline universally quantified continuation.
    - Keep proof bodies to 60 lines or fewer and write one tactic per line with no `; `-chained
      tactic lines. Lift multi-line proof obligations to flat `have` bindings and read bundle
      fields by name instead of `obtain ⟨...⟩` of 4 or more fields. Make index parameters
      implicit to avoid runs of 4 or more `_` arguments, replace raw `▸` transport casts with
      explicit `rw` or typed helpers, and open each stage or branch with a one-line comment.
    - Restrict `section` and `variable` to vocabulary shared by every declaration in a file, one
      commented line each.
12. Shape a program for its proof before proving it. Splitting code is cheap; proving code of the
    wrong shape costs build time on every later edit.
    - Write a state-machine loop body as one `mp def` per state with a contract for that state's
      step of a pure `step` function, so the loop invariant relates variables to the pure machine
      and cites one contract per arm.
    - Split functions with multiple effectful branches or sequential loops before proving them so
      path goals do not multiply.
    - Keep at most two calls whose contracts operate over the same large record in one function,
      and factor loops over an array field into a proved helper over the array.
    - Pass callees only the sub-records they need instead of large records with many `Bool`
      fields, which cause `grind` to split excessively.
    - State a byte-writing loop's invariant as one whole-output predicate with a one-step lemma so
      each iteration closes by one `refine`.
    - Keep machine facts as lemmas over the pure model with few parameters, connected to code
      arrays and cursors by one bridge lemma instead of fusing both layers in one signature.
    - Make loop invariants `Prop` structures whose early-return clause does not depend on the loop
      index.
    - Dispatch path goals by name, `case <path> => exact lemma …`, and guard automation to side
      goals only. Avoid trying lemmas in sequence with `first | apply a | apply b | …`.
    - Check external format specifications against the format's own document. State a
      `WellFormed` predicate for the document's constraints, prove the producer meets it, and
      prove the parser inverts the serialiser on well-formed input.
13. Write Millipede programs in the language's own forms so contracts state meaning rather than
    index bookkeeping.
    - Parse slices through cursors whose window carries bounds as facts instead of passing raw
      index pairs with `a ≤ b ∧ b ≤ n` in every contract.
    - Return `Result` from fallible functions, mark write-only-on-success functions `atomic`, and
      avoid sentinel integers.
    - Write character bytes as character literals such as `'='` and fixed text as string literals.
    - Name sizes, limits, offsets, message types, and protocol constants as documented `abbrev`s,
      and reserve bare numerals for `0`, `1`, and self-evident values.
    - Keep each `requires` and `ensures` clause to at most 4 top-level conjuncts. When a function
      needs a larger state invariant or frame-preservation list (such as transcript bounds or
      unchanged session fields), name it as a documented domain `abbrev` or `Prop` predicate
      (e.g., `TranscriptBounds`, `PreAuthFrame`, `ServerRoot.Inv`) and state the contract in terms
      of those domain invariants rather than listing field-by-field equalities inline.
    - When a language form is blocked by a proof or check failure, comment the fallback with the
      blocker and report it.
14. Factor shared structure and parameterise variation before writing a second copy. When two
    definitions, backends, object formats, passes, crypto routines, container operations, or
    per-instruction or per-expression proofs differ only in constants, widths, offsets, types, or
    lemmas, extract those differences into a small record, enum, or helper function and write the
    logic and proof once.
