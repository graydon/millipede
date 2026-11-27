# Surface reference

This reference describes every form in which a Millipede program and its proofs are written: the
commands, the statements and expressions of a function's body, the tactics and attributes of
proofs, the options, the names the commands generate, and the messages they print. The forms are
available in a Lean file that imports `Millipede.Meta.MpDef`. The meaning of the language is
described in the design documents [language.md](../design/language.md),
[memory.md](../design/memory.md) and [arenas.md](../design/arenas.md), and its terms are defined
in the [glossary](glossary.md).

The reference is divided into the following parts. Each part begins with a table of its forms,
and then gives each form a short section that says what it is, what it does and what rules it
follows, with an example taken from a test.

| part | contents |
|---|---|
| [definitions.md](definitions.md) | functions, parameters, contracts, externs, capabilities, handles, data types, programs, units, generic code, interfaces |
| [statements.md](statements.md) | the statements of a block, and loops |
| [expressions.md](expressions.md) | types, places, references, slices, arithmetic, quantities, calls |
| [proofs.md](proofs.md) | the automatic attempts, `mp prove`, tactics, attributes and their options |
| [tools.md](tools.md) | the commands that report, compile and audit, and the driver `mpc` |
| [names.md](names.md) | the declarations that the commands generate |
| [library.md](library.md) | arenas, byte buffers and slice functions |
| [messages.md](messages.md) | the messages a programmer is likely to meet |

## Index

The following table lists every command, tactic and attribute, with the part that describes it.

| form | part |
|---|---|
| `mp def`, `requires`, `ensures`, `contract%`, `wrap` | [definitions.md](definitions.md) |
| `mp extern`, `noreturn` | [definitions.md](definitions.md) |
| `mp capability`, `for` | [definitions.md](definitions.md) |
| `mp program`, `invariant` | [definitions.md](definitions.md) |
| `deriving Data` | [definitions.md](definitions.md) |
| `mp flow`, `under`, `constant_time`, `returns`, `mp flow program`, `mp policy`, `endorse`, `from`, `to`, `because`, `#mp_endorsements`, `Sec` | [definitions.md](definitions.md) |
| `mp format`, `mp format read`, `mp format steps`, `uint`, `lbytes`, `bytes`, `const`, `skip`, `union`, `array`, `sized` | [definitions.md](definitions.md) |
| `mp dimension`, `mp unit` | [definitions.md](definitions.md) |
| `mp interface`, `op`, `mp implementation` | [definitions.md](definitions.md) |
| `let`, `let mut`, `:=`, `if`, `match`, `_`, `for`, `...<`, `...=`, `break`, `continue`, `return` | [statements.md](statements.md) |
| `'a'`, `&`, `&mut`, `a[lo...<hi]`, `[T; n]`, `a[i]?`, `+%`, `-%`, `*%`, `+?`, `-?`, `*?`, `/?`, `%?` | [expressions.md](expressions.md) |
| `usize`, `.toUsize` | [expressions.md](expressions.md) |
| `let mut x := s`, `x.advance`, `x.truncate`, `x.offset` (cursors) | [Cursors](#cursors) below |
| `mp prove` | [proofs.md](proofs.md) |
| `mp cost f ≤ C := proof`, `mp_cost_static` | [../design/resources.md](../design/resources.md) |
| `mp_auto`, `mp_safe`, `mp_inst_posts`, `mp_vcgen_post` | [proofs.md](proofs.md) |
| `mp_safe_setup`, `mp_loop_split`, `mp_loop_inv`, `mp_loop_lift`, `mp_check_terms`, `mp_safe_close` | [proofs.md](proofs.md) |
| `fmt_close`, `fmt_safe`, `fmt_parsed`, `fmt_written`, `fmt_checked`, `fmt_field`, `fmt_skipped`, `fmt_full`, `fmt_pre`, `fmt_norm`, `fmt_split`, `fmt_mp`, `fmt_le`, `fmt_junk` | [proofs.md](proofs.md) |
| `@[mp_auto]`, `@[mp_auto_fwd]`, `@[spec]` | [proofs.md](proofs.md) |
| `#mp_cost`, `#mp_analyse`, `#mp_report` | [tools.md](tools.md) |
| `#mp_compile`, `#mp_emit`, `mp_entry%`, `mpc` | [tools.md](tools.md) |
| `#audit`, `#audit_ledger` | [tools.md](tools.md) |

## Cursors

A cursor is a local view of a slice that only narrows. `let mut rest := s` binds a cursor `rest`
over the slice `s`, which is a slice parameter, a slice borrow or another cursor, and
`let mut rest := s[a...<b]` binds one over a part of it, with the obligation `a ≤ b ≤ s.len`.
A cursor is read as a slice, with `rest.len`, `rest[i]` and `&rest`, and `rest[i]` and
`&rest[a...<b]` carry the obligations `i < rest.len` and `a ≤ b ≤ rest.len`. When the slice
under it is mutable, `rest[i] := v` writes through the cursor.

A cursor changes only by narrowing, and each narrowing carries the obligation that the new bounds
lie inside the old ones. `rest.advance k` drops the first `k` elements, `rest.truncate k` keeps
the first `k`, and `rest := rest[a...<b]` keeps the part from `a` up to `b`. `rest.offset` is
the position of the cursor's first element in the slice under it. While a cursor is in scope,
the slice under it is written only through the cursor, so `s[0] := 1` after
`let mut rest := s` is refused. A cursor has no value of its own, so `let mut y := rest` binds a
second cursor with the same bounds, and a cursor is assigned only a part of itself.

The cursor is two hidden size variables `rest.lo` and `rest.hi`, with `rest` the slice
`s[rest.lo...<rest.hi]`, and a narrowing assigns them. A loop that narrows a cursor carries them,
and the automatic attempt adds `rest.lo ≤ rest.hi ∧ rest.hi ≤ s.len` to the invariants it tries
when `s` is a parameter. The following function from `Tests/Cursor.lean` counts the leading
spaces of a slice, and its obligations are proved automatically.

```lean
mp def leadSpaces (s : &[UInt8; N]) : usize := do
  let mut rest := s
  for _ in 0...<N do
    if rest.len == 0 then break
    if rest[0] != ' ' then break
    rest.advance 1
  rest.offset
```

## Options

An option is set for one definition with `set_option … in`, or for the rest of a file.

| option | default | part |
|---|---|---|
| `mp.flow.maxHeartbeats` | `1000000` | [definitions.md](definitions.md) |
| `mp.autoSafe`, `mp.autoSafe.maxHeartbeats`, `mp.autoSafe.kernelHeartbeats` | `true`, `200000`, `10000` | [proofs.md](proofs.md) |
| `mp.autoSpec`, `mp.unfoldPreds` | `true` | [proofs.md](proofs.md) |
| `mp.analyser`, `mp.analyser.trace` | `true`, `false` | [proofs.md](proofs.md) |
| `mp.normalForm` | `true` | [proofs.md](proofs.md) |
| `mp.warnContractSub` | `true` | [proofs.md](proofs.md) |
| `mp.selftest.doMutant` | `""` | [proofs.md](proofs.md) |
| `mp.selftest.badProof` | `""` | [proofs.md](proofs.md) |
| `mp.format.seedBug` | `0` | [proofs.md](proofs.md) |
| `mp.contract.seedBug` | `false` | [proofs.md](proofs.md) |
| `mp.flow.seedBug` | `0` | [definitions.md](definitions.md) |
| `mp.opt.inline`, `mp.opt.fold`, `mp.opt.dce`, `mp.opt.strength` | `true` | [tools.md](tools.md) |
| `mp.regalloc` | `true` | [tools.md](tools.md) |
| `mp.fnTable` | `true` | [tools.md](tools.md) |

## Library

The library's arenas, byte buffers and slice functions, with their contracts, are described in
[library.md](library.md). A program that keeps keys of an arena from one step to the next states
in its invariant which keys it holds, usually with `A.KeyStack s keys n`, which says that the
first `n` cells of the `Slots` value `keys` hold keys that the arena `s` holds. Without it, the
precondition of `alloc!` cannot be proved, and the messages of the automatic attempts point here.
