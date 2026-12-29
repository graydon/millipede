# Next steps

This file lists the open compiler, cost, proof-automation, language, and deferred algebraic crypto
items. Open claims are tracked in `doc/claims/`, which is currently empty, and `doc/PROOFS.md`
describes the compiler proofs.

## Tighter cost bounds

All six targets have three-axiom headlines and C headlines with no open claims, while the
declared step bound remains conservative in four ways.

- Unify `mp def`'s `cost` clause with `Core.Decl.sizeCost` so the elaborator checks user clauses
  against the driver's declaration instead of a separate `Core.Fn.costBound` model.
- Bound each Lin instruction by its own selected code length instead of the target's global
  `SelKit.maxInstrLen`, and charge loop-body calls per loop iteration instead of per function
  tick.
- Propagate caller `sizeCost` across multiple call levels, and extend `Core.Exp.sized` to nested
  loops over slices and loops over slices held in struct fields.
- Derive tighter generic instance bounds directly from lowering's per-node span and length bounds.

## Programs that call C

`linkUnits` accepts C functions at fixed addresses through `cSymbols`, while `mp build` has no
surface syntax to pass them. Add syntax once a runnable target such as boot ROM routines
exercises it.

## Proofs of programs and constant time

Three proof-automation and constant-time items remain open.

- Extend Core constant-time leakage-trace noninterference from `Core/Leakage.lean` and
  `Compile/CtSound.lean` through `lower`, the backend passes, and target selection to machine
  execution.
- Publish `keeps` for generic effectful functions, and allow `Lib/Codec.lean` reader and
  sticky-writer combinators under `mp.constantTime true`.
- Support interfaces or generic `inline` writers so generic serialisers such as DEFLATE can write
  values of a type parameter without copying.

## Open language and library ideas

The following language and library extensions remain open.

- `Ty.slots` has no surface syntax yet, which generational handles `Handle b` need.
- Proof-shaped library candidates include folding cursors, branded slice indices, arena-branded
  keys, wrapping sequence numbers, affine clock points, permutation-only slices, enum-indexed
  tables, scoped acquisition, and saturating `+|` and `-|` operators.
- Open language and checker items include a runtime refinement check `?` returning `Result`, a
  capability token ledger with per-function trace theorems, and the owner decision on default
  linearity for user types.

## Deferred algebraic crypto

Protocol theorems such as `Wg.noise_ikpsk2_roundtrip` and `Ssh.ssh_kex_session_id_and_keys_agree`
refine against pure RFC and FIPS specifications and parameterise on algebraic assumptions that
remain deferred unless requested later.

- `Lib/Crypto/Ed25519.lean` defers the twisted Edwards group law, the RFC 8032 canonical
  encode/decode round trip, `edVerifySpec_edSignSpec` completeness, and `S`-non-malleability.
- `Lib/Crypto/X25519.lean` defers the Montgomery-ladder group law, Diffie–Hellman commutativity,
  and RFC 7748 low-order twist characterisation.
- `Lib/Crypto/MlKemSpec.lean` and `MlDsa.lean` defer bounded-noise decapsulation correctness and
  full algebraic soundness of FIPS 203 and FIPS 204.
- `Lib/Crypto/Poly1305.lean` defers the ε-almost-Δ-universal collision bound over
  `GF(2^130 - 5)`.
