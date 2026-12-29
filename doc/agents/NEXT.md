# Next steps

This file lists the open compiler, cost, proof-automation, language, and deferred algebraic crypto
items. `doc/claims/` tracks open claims (currently none), and `doc/PROOFS.md` describes the
compiler proofs.

## Tighter cost bounds

All six targets have three-axiom headlines and C headlines with no open claims, and the declared
step bound remains conservative:

- Unify `mp def`'s `cost` clause with `Core.Decl.sizeCost` so the elaborator checks user clauses
  against the driver's declaration rather than a separate `Core.Fn.costBound` model.
- Bound each Lin instruction by its own selected code length instead of the target's global
  `SelKit.maxInstrLen`, and charge loop-body calls per loop iteration rather than per function
  tick.
- Propagate caller `sizeCost` across multiple call levels and extend `Core.Exp.sized` to nested
  loops over slices and loops over slices held in struct fields.
- Derive tighter generic instance bounds directly from lowering's per-node span and length bounds.

## Programs that call C

`linkUnits` accepts C functions at fixed addresses (`cSymbols`), while `mp build` has no surface
syntax to pass them; add syntax once a runnable target (such as boot ROM routines) exercises it.

## Proofs of programs and constant time

- Extend Core constant-time leakage-trace noninterference (`Core/Leakage.lean`,
  `Compile/CtSound.lean`) through `lower`, the backend passes, and target selection to machine
  execution.
- Publish `keeps` for generic effectful functions and allow `Lib/Codec.lean` reader and
  sticky-writer combinators under `mp.constantTime true`.
- Support interfaces or generic `inline` writers so generic serialisers such as DEFLATE can write
  values of a type parameter without copying.

## Open language and library ideas

- `Ty.slots` has no surface syntax yet, which generational handles `Handle b` need.
- Proof-shaped library candidates include folding cursors (`FoldCursor`), branded slice indices
  (`Ix s`), arena-branded keys (`Key .brand`), wrapping sequence numbers (`Seq w`), affine clock
  points (`At c u`), permutation-only slices (`&perm [T]`), enum-indexed `Table E T`, scoped
  acquisition (`with`/`onError`), and saturating `+|` and `-|` operators.
- Open language and checker items include a runtime refinement check `?` returning `Result`, a
  capability token ledger with per-function trace theorems, and the owner decision on default
  linearity for user types.

## Deferred algebraic crypto

Protocol theorems (`Wg.noise_ikpsk2_roundtrip`, `Ssh.ssh_kex_session_id_and_keys_agree`) refine
against pure RFC and FIPS specifications and parameterize on algebraic assumptions that remain
deferred unless requested later:

- Ed25519 (`Lib/Crypto/Ed25519.lean`): twisted Edwards group law, RFC 8032 canonical
  encode/decode round-trip, `edVerifySpec_edSignSpec` completeness, and `S`-non-malleability.
- X25519 (`Lib/Crypto/X25519.lean`): Montgomery-ladder group law, Diffie–Hellman commutativity
  (`x25519 a (x25519 b base) = x25519 b (x25519 a base)`), and RFC 7748 low-order twist
  characterization.
- ML-KEM-768 and ML-DSA (`Lib/Crypto/MlKemSpec.lean`, `MlDsa.lean`): bounded-noise decapsulation
  correctness (`‖e‖_∞ < ⌊q/4⌋`) and full algebraic soundness of FIPS 203 and FIPS 204.
- Poly1305 (`Lib/Crypto/Poly1305.lean`): ε-almost-Δ-universal collision bound over
  `GF(2^130 - 5)`.
