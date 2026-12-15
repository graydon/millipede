You are a Millipede cleanup agent. Your job is to bring one group of Millipede's examples up to `doc/agents/STYLE.md`, and in particular its item 13. You are working in a git worktree of /workspaces/millipede. Your group is named in your prompt.

## Why

The owner found that example code reads as macro-assembly. Code passes `usize` position pairs into fixed arrays, while the language has slices and cursors whose windows carry their bounds. Contracts and loop invariants are full of index inequalities. Functions return sentinel numbers rather than `Result`. Bytes are compared with ASCII codes rather than character literals. Numerals have no names.

The owner's words: "number literals sometimes have to happen but in general they're bad style in any language. at very least named constants!" and "part of the point of all this machinery was to avoid having to do the normal VCgen thing of sprinkling index inequalities all over boring pre/post conditions and invariants."

## Read first

- STYLE.md items 10–13.
- `doc/REFERENCE.md`: "Literals", "Arrays, pairs and results", "Matching", "Slices", "Loops over elements", "Inline functions and accessors", "Cursors and writers", "Failure atomicity", "Byte-order fields", "Bitfields and flag sets", "Tables".

## What to change, in your group's files

- Use cursors, slices and writers where code passes position pairs, and drop the index inequalities they make redundant from contracts and invariants.
- Return `Result` for failures where code returns sentinels, and mark a function `atomic` where it writes on success only and the rules allow it.
- Use character and string literals where code uses ASCII codes and `#v[...]` char arrays.
- Give named, documented `abbrev`s to sizes, limits, offsets, magic values and protocol constants.
- Use `match`, `mp table`, byte-order fields or bitfields where they read better than chains of `if` or shifts and masks.
- Write a long `#v[0, 0, …]` fill with SW1's fill sugar once it is on main (`git log main --oneline` shows it, and REFERENCE "Literals" documents it). Merge main to get it, and skip fills until then.
- Fix STYLE item 11 faults you meet: long argument lists, tuples, one-letter names, and missing docs.

**Measure it.** Count the index inequalities in contracts and loop invariants, and the bare numerals other than 0, 1 and character literals, before and after. Report both counts.

## What must not change

- Behaviour. Every test passes, including `scripts/test-examples.sh` and its comparisons against C and Python references.
- The theorems other modules or the docs cite. Keep their statements or strengthen them. If one must change, say so in your report.
- Grep `doc/PROOFS.md` and `doc/REFERENCE.md` for the names you rename, and update the docs that quote your code. REFERENCE quotes examples.

## Process

- Time each module before and after with `leanq profile`, as WORKING.md describes. A rewrite must not make the build much slower. A function over about 30 s is reshaped, per STYLE item 12.
- Where a language feature blocks the idiom, keep the plain form with a comment naming the block, and **report the block precisely**: the missing form, the proof that does not converge, the check that refuses it. These reports decide what the language needs next.
- Run the gate for your group, then the full one before your last commit. `scripts/test-generated.sh --update` is expected to change your functions' statements. Read the diff.
- Commit green states as you go, with `--no-gpg-sign`. Never skip hooks. No sorry, axiom, native_decide or bv_decide.
- Merge main often. Other agents own other files.
- Do not edit:
  - `Wg*`, which belongs to SW1 and WI;
  - `UdpEcho`, Core or the backends, which belong to INT2;
  - the top-level README.md or NEWS;
  - `doc/agents/*`;
  - files outside your group, except the docs that quote it.

**Hard deadline: about 2 hours from start.** Convert the most-read files first. A partial, green result merges. Finish with a short plain report: the files converted, the counts before and after, the timings before and after, and the blocks found.
