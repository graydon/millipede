You are SW1. Your job is a mechanical sweep of Millipede's examples: literals, zero fills, and the signed system-call externs. You are working in a git worktree of /workspaces/millipede.

## Setup

W3's WireGuard branch is being merged into main now. Start with `git merge worktree-agent-a8a3ae50aa24a9eb3`, so you have its `Wg*` files. Once main contains W3, which you can see with `git log main --oneline | grep 'Merge W3'`, merge main instead.

Read `doc/REFERENCE.md`'s "Literals" part, `doc/decisions/elaborator.md`'s "String literals" section, and `DECISIONS.md` items 10 and 11.

## Tasks, in order

Commit and keep the gate green after each.

1. **Literals in the WireGuard files.** Replace every `#v['a', 'b', …]` char array, and every array of ASCII numbers (`#v[78, 111, 105, …]`), with `"text"` or `#b"…"`. The places:
   - WgConfig: about 16 keywords;
   - WgSetup: messages and device paths;
   - the old WgPeer messages, wherever they now live;
   - WgNoise: the `construction`/`ident` Noise strings and the `mac1----` label;
   - WgIo: the `wg: ` buffer;
   - and any others you find with `grep -rn "#v\['" Millipede` and a search for runs of printable ASCII numbers.

   Text followed by zero padding becomes a literal with `\x00` runs in `#b"…"` only where that reads better. Otherwise use the fill sugar of task 2 and write the text into it.

   **The check:** `scripts/test-generated.sh` must show **no** statement change for any swept function. The sugar expands to the same term, so any diff is a bug.
2. **A zero-fill sugar.** Long `#v[0, 0, 0, …]` arrays fill the crypto examples (`Hkdf.lean`, `Blake2s.lean`, `Aead.lean`, the `Wg*` files).
   - Find whether `mp def` already accepts a fill form such as `Vector.replicate n 0` or `.replicate`.
   - If not, add one through the same pure-sugar path LIT used in `Meta/Check.lean` (`byteLiteral`). It should expand to `#v[x, x, …]` with `n` copies of a literal `x`, with `n` from the expected type when it is omitted, if that is easy. Pick the simplest unambiguous spelling that fits Lean and the codebase.
   - Test it in `Tests/MetaLiterals.lean`, with a `#v` twin compared by `with_unfolding_all rfl` and a seeded bug. Document it in REFERENCE's "Literals" part and in `elaborator.md`.
   - Then sweep every long zero or constant fill across the examples and the library. The same check applies: no statement change.
3. **Wg on the Int64 externs.**
   - Move every `Wg*` call of the old `UInt64` system-call externs to the `Int64` ones INT added (`fdRead`, `fdWrite`, `fdClose`, `socketOpen`, `socketBind`, `socketSendTo`, `socketRecvFrom`, `openAt`, …). INT's report lists the call sites: WgIo, WgSend/WgRecv (formerly WgPeer), WgSetup and Wg.
   - Make the error tests read `r < 0`.
   - `ioctl`, `poll`, `setNonblock`, `clockTime` and `sysExit` may have no Int64 version yet. Add one in `Lib/Sys.lean` following INT's pattern where it is cheap.
   - Then delete the old `UInt64` externs and `openArg`'s `UInt64` form from `Lib/Sys.lean` and `Lib/Args.lean`, if nothing uses them any more.
   - Statements change here, which is expected. Read the `test-generated` diff, and update it only for these changes.

   The monitor's proofs (`wg_conforms`) must still hold; the extern contracts change type, so adjust the contracts and proofs that read them.

## Ownership

- You own the `Wg*` files, the literal sweep everywhere, and the old externs in `Lib/Sys.lean`/`Lib/Args.lean`.
- INT2 is working on Core and the backends for Int32 and signed intervals, and on `Examples/Net/UdpEcho.lean`. Do not touch those.
- Merge main often.

**Budget:** library growth under about 150 lines for the fill sugar and any new externs. The examples should shrink.
