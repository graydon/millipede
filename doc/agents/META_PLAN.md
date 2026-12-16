# Elaborator metaprogramming notes

The refactor of `Millipede/Meta/` replaced fragile positional syntax inspection and raw term
construction without changing any generated theorem statement (`scripts/test-generated.sh` against
`scripts/meta/generated.txt`) or slowing elaboration (`scripts/test-elab-time.sh`).

## Deliberate design boundaries

Two custom mechanisms stay in `Meta/`:

- A dedicated statement and place checker (`Check.lean`), because Lean's `do` elaborator erases
  places, `&mut`, borrows, linearity, and wrapping versus checked arithmetic.
- `checkSealed` (`Sealed.lean`), because Lean's module system hides bodies across modules while
  `checkSealed` also enforces sealing within a module.

## Settled decisions and outcome

- `Qq` (`quote4`) is not used because the repository depends only on Lean core and `Std`.
- User macros inside `mp def` remain refused; `Foreign.lean` rejects foreign syntax.
- Command parsers use named syntax patterns, and built-in names (`Min.min`, `replace`, `Q.conv`,
  `Cap.narrow`, `Cursor`) resolve as constants (`Tests/MetaNames.lean`, `Tests/MetaTypes.lean`).
- `Translate.lean` builds typed terms with `mkAppM` and unifies codes with `isDefEq`; reflection
  was rejected in a spike because dependent typed terms added more code than they saved.
- `Command.lean` is split into `Command`, `Statements`, `Proofs`, and `Sealed`, building `mp def`
  statements as terms.
- Remaining tactic/syntax paths: `spec`/`safe` use `vcgen` and `grind`; the `spec`-to-`safe` and
  `contract` bridges and `pre_of_isSome` with `requires` stay tactics pending general Core lemmas;
  `deriving Data` and `mp program` elaborate generated syntax checked by `checkGenerated`.

## Toolchain-upgrade checkpoints

Four parts of `Meta/` read Lean internals and must be checked first on any toolchain upgrade:

- `Foreign.lean` reads Lean's macro, elaborator, and parser tables.
- `Check.lean` walks Lean `do`-notation syntax directly.
- `keepNewConstantsPrivate`, `addEqnLemmas`, and export flags track Lean's module visibility rules
  (`scripts/test-multimodule.sh`).
- `spec` and `safe` tactics depend on `vcgen` and `grind` behaviour.
