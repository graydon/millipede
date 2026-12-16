You are INT2. Your job is to finish Millipede's integer types, which INT started. You are working in a git worktree of /workspaces/millipede.

## Read first

Read `doc/agents/DECISIONS.md` item 10, `doc/decisions/types.md`, `compiler.md` and `backends.md` (INT's notes), the "Types" part of `doc/REFERENCE.md`, and INT's commits (`git log --grep 'Int64\|signed' --oneline`).

## Where INT stopped

INT built `Int64` and `UInt32` through Core, intervals (partially), costs, labels, translation, lowering and the three backends, with ABI tests against gcc for `long` and `unsigned`. System calls have `Int64` externs (`fdRead`, `socketSendTo`, ...). It left out:
- `Int32`, which needs a sign-extended canonical form in a 64-bit register and changes to `wordOf` in `Compile/LowerSimInv.lean` and the canonical-form proofs; the C `int` ABI cases go with it;
- signed arithmetic, `shr` and conversions in the interval analysis, which gives up on them;
- the conversion pairs beyond u64↔i64, i64↔usize, u32↔u64 and u64→u32, and shifts on `UInt32`;
- on RV64, sign-extending a `UInt32` with its top bit set when it is passed to C, which the RISC-V convention requires;
- migrating `Examples/Net/UdpEcho.lean` to the `Int64` externs.

## Tasks, in order

Commit and keep the gate green after each.

1. **`Int32`** through every layer, with the canonical sign-extended form, ABI tests against gcc for C `int` arguments and results on all three targets, and seeded bugs (a missing sign extension must be caught).
2. **Signed intervals:** the interval analysis handles signed `+ - *`, arithmetic `shr` and the conversions, so plain signed arithmetic gets its obligations discharged as unsigned arithmetic does. Keep its lemmas small, one per case, as INT learned: a generic case analysis ran for minutes and one `congr` used 21 GB.
3. **The rest of the conversions:** every pair among `UInt8`, `UInt32`, `UInt64`, `Int32`, `Int64` and `usize`, with obligations where the value may not fit, widening without one, and bit reinterpretation between same-width types. Also shifts on `UInt32`, the RV64 sign extension, and the UdpEcho migration.

## Notes

- Write numeric bounds as literals, not `2^k`, in definitions the kernel unfolds.
- If you add a module that an elaborator-library module imports, add it to `MillipedeElab`'s roots in `lakefile.toml`; `scripts/test-elab-lib.sh` names any you miss.
- W3 owns the `Wg*` files. Do not migrate them; a later sweep will.

**Budget:** library growth under about 1,200 lines. Report each changed module's elaboration time.

**Coordination.** SW1 is sweeping literals and zero fills everywhere and moving the `Wg*` files to the Int64 externs. SW1 also owns deleting the old externs from `Lib/Sys.lean`/`Lib/Args.lean`. You own Core, intervals, lowering, the backends, the ABI tests, and `Examples/Net/UdpEcho.lean`. Merge main often.
