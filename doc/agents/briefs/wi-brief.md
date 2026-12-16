You are WI. Your job is to rewrite the WireGuard configuration parser of Millipede's examples in the language's own idiom. You are working in a git worktree of /workspaces/millipede.

## Why

The owner read `Examples/Wg/WgText.lean` and `Examples/Wg/WgConfig.lean` and found them written as near-assembly C. The functions:

- pass plain `usize` positions `a`/`b` into a fixed `&Arr UInt8 textSize`, where the language has slices and cursors;
- return sentinel numbers (`notNumber`, `0x1000000`, `64`, `false`), where it has `Result`;
- compare bytes against ASCII codes (`c == 61`, `c ≥ 65 && c ≤ 90`), where it has character literals (`'='`, `'A'`);
- scatter unnamed numbers for sizes, limits and magic values;
- never use `atomic`, `match` on characters, or tables.

Every one of these features exists and is documented in `doc/REFERENCE.md`, in the sections "Literals", "Arrays, pairs and results", "Matching", "Slices", "Cursors and writers", "Failure atomicity", "Tables" and "Inline functions and accessors". Read them first, along with `doc/agents/STYLE.md`.

Part of the round's purpose is to judge whether these features scale to real programs. So **where a feature blocks you, say so precisely in your report**: a missing form, a proof that blows up, a constant-time-mode refusal, a linearity problem with `Result`, or a cursor that cannot be stored. Keep the idiom wherever it works, and use the plain form only where it is blocked. Those findings are as valuable as the rewrite.

## Setup

W3's branch is being merged into main. Start with `git merge worktree-agent-a8a3ae50aa24a9eb3`, or with main once `git log main --oneline | grep 'Merge W3'` shows the merge.

## Task

Rewrite `WgText.lean` and `WgConfig.lean` (and their tests) so that:

- a span is a slice or a `Cursor UInt8`, and a value parser consumes from a cursor;
- a parser that can fail returns `Result`, and one that writes into the configuration on success is `atomic` where the rules allow it;
- bytes are compared with character literals, and a keyword is a string literal;
- sizes, limits, magic values and protocol constants are named `abbrev`s with a doc each;
- the dispatch on keywords and sections reads plainly, with `match` or a `mp table` where that fits.

The behaviour must not change.

- The `wg setconf` format, the error cases and every existing test still hold, including `scripts/test-examples.sh` (the boringtun harness and `scripts/examples/*.in`).
- Keep or strengthen the contracts that `WgSetup`, `Wg` and the monitor proofs (`wg_conforms`) cite.
- Time each declaration (WORKING.md's `leanq profile` paragraph). A function over about 30 s gets reshaped (STYLE item 12).
- Update `doc/decisions/examples.md` where it describes the parser.

## Ownership

- You own `WgText.lean` and `WgConfig.lean`, including their literal sweep and named constants.
- SW1 is sweeping literals and externs in the other `Wg*` files, and INT2 owns Core, the backends and UdpEcho. Do not edit their files.
- If a caller in another `Wg*` file must change, keep the change minimal and name it in your report.
- Merge main often.

## Timing

**Hard deadline: about 2 h 15 min from start.** Commit green states as you go, so that a partial result can merge. Each file finished is a useful unit, and WgText first is fine. Report what was converted, what blocked, timings before and after, and the line counts.
