# Evaluation of a Slack Nebula node in Millipede

> Status: Deferred. Re-verify upstream `slackhq/nebula` post-quantum and hybrid wire formats
> (`cert/v2`, `ix1_mlkem`, `hybrid-msg4`) against a tagged release before starting
> implementation.

This evaluation is grounded in [Millipede/Examples/Wg/](../../Millipede/Examples/Wg),
[Millipede/Examples/Ssh/](../../Millipede/Examples/Ssh),
[Millipede/Lib/Crypto/](../../Millipede/Lib/Crypto), [Millipede/Lib/](../../Millipede/Lib),
[scripts/examples/sys.c](../../scripts/examples/sys.c), and `slackhq/nebula` v1.10+ with ASN.1
`cert/v2` and PQC pull requests `#2124`, `#2126`, and `#2131`.

## Protocol notes and spec-stability warnings

Four details from `slackhq/nebula` shape how a Millipede implementation would be structured.

1. `header/header.go` defines a fixed 16-byte binary header: 1-byte `version` set to 1, 1-byte
   `type` (`Handshake = 0`, `Message`, `RecvError`, `LightHouse`, `Test`, `CloseTunnel`), 1-byte
   `subtype`, 1-byte `reserved`, big-endian 4-byte `remoteIndex`, and big-endian 8-byte
   `messageCounter`. Exact numeric ordinals must be pinned against the target `slackhq/nebula`
   commit before coding.
2. `cert/v1` uses Protobuf, while `cert/v2` in Nebula v1.10+ uses ASN.1 DER. `cert/v1` carries
   `RawNebulaCertificate` and `RawNebulaCertificateDetails` with packed big-endian IPv4 CIDR
   pairs and lacks canonical encoding. `cert/v2` adopts ASN.1 DER for canonical deterministic
   encoding, multi-IP and IPv6 CIDRs, and algorithm agility, wrapping `details` as a raw
   `OCTET STRING` so signatures cover exact DER bytes. Supporting both versions requires a
   minimal Protobuf codec for `handshake.proto`, `nebula.proto`, and `cert/v1`, plus a minimal
   ASN.1 DER codec for `cert/v2`.
3. Upstream post-quantum and hybrid migration is active across pull requests `#2124`, `#2126`,
   and `#2131` and the `flynn-noise-mlkem` and `hybrid-msg4` branches. The classical handshake is
   `ix_psk0`, using X25519, SHA-256, and either AES-256-GCM or ChaCha20-Poly1305 with
   `handshake.proto`. The PQ work adds a 4-message confirm handshake, pending KEM responder caps,
   signature-omitted v2 fingerprints for hybrid curves, and candidate suites including
   `MLKEM1024_MLDSA87`, hybrid `Ed25519_MLKEM768_MLDSA65`, and CNSA 2.0
   `P384_MLKEM1024_MLDSA87`. Wire framing, fingerprint rules, and suite IDs shift across PRs, so
   Tier 3 proof obligations should wait for a tagged release commit.
4. Anti-replay uses a circular `uint64`-word bitmap in `bits.go` whose `ReplayWindow` expanded
   from 1024 to 8192 entries, compared with WireGuard's 2048-byte array in
   [WgReplay.lean](../../Millipede/Examples/Wg/WgReplay.lean).

## Implementation scope tiers

The table below divides Nebula into three incremental implementation tiers.

| Tier | Interop target and features | Deferred or out of scope |
|---|---|---|
| Tier 1 MVP peer | 16-byte `header` codec; classical `Noise_IX_25519_ChaChaPoly_SHA256` (`ix_psk0`); `Curve25519` and `Ed25519` certs using `cert/v2` DER first or `cert/v1` Protobuf; CA signature, validity window, subnet/group containment, and SHA-256 blocklist; minimal `handshake.proto`; fixed-capacity static hostmap and local-index table; replay window; TUN I/O and static allow-list firewall; `TestRequest`, `TestReply`, `CloseTunnel`, and `RecvError`. | `AES-256-GCM`, Lighthouse protocol, NAT hole punching, relays, stateful conntrack, `P-256`, PQ/hybrid handshakes, live `SIGHUP` reload. |
| Tier 2 production classical peer | Adds `AES-256-GCM` default cipher; Lighthouse client over `nebula.proto`; `punchy` NAT hole punching; rehandshake, rekey, and teardown; full stateful group-based L3/L4 host firewall with fixed-capacity `conntrack`; dual v1 and v2 cert interop. | Lighthouse server mode, `RelayVpnIp` transit relays, `P-256` FIPS mode, PQ/hybrid. |
| Tier 3 PQ and hybrid peer | Tracks a pinned upstream PQ release in two sub-tiers: Tier 3a reuses Millipede-native crypto for `Ed25519_MLKEM768_MLDSA65` or `MLKEM1024_MLDSA87`; Tier 3b adds `P384_MLKEM1024_MLDSA87` only if CNSA 2.0 is mandatory. Includes pending-KEM responder caps, hybrid v2 fingerprint rules, and no-fallback suite negotiation. | Relays unless needed; tracking unpinned upstream drafts. |

Keeping Lighthouse server mode and transit relays out of Tier 1 and Tier 2 simplifies the
anti-spoofing and firewall trust model because the node never forwards third-party overlay
packets.

## Building-blocks inventory

### Existing Millipede modules

| Component | Millipede module | Status |
|---|---|---|
| SHA-256 and HMAC-SHA256 | [Sha256.lean](../../Millipede/Lib/Crypto/Sha256.lean) | Proved against FIPS 180-4 and RFC 2104 for Noise-SHA256, cert fingerprints, blocklist, and HKDF. |
| SHA-512 and SHA-3/SHAKE | [Sha512.lean](../../Millipede/Lib/Crypto/Sha512.lean), [Sha3.lean](../../Millipede/Lib/Crypto/Sha3.lean) | Proved against FIPS 180-4 and FIPS 202, backing Ed25519, ML-KEM, and ML-DSA. |
| ChaCha20-Poly1305 | [Aead.lean](../../Millipede/Lib/Crypto/Aead.lean), [AeadProof.lean](../../Millipede/Lib/Crypto/AeadProof.lean), [Poly1305.lean](../../Millipede/Lib/Crypto/Poly1305.lean), [Rfc8439.lean](../../Millipede/Lib/Crypto/Rfc8439.lean) | Proved for both `aeadSeal_opens` and `aeadOpen_some_iff` with `out' = out` on tag mismatch. |
| X25519 | [X25519.lean](../../Millipede/Lib/Crypto/X25519.lean), [Rfc7748.lean](../../Millipede/Lib/Crypto/Rfc7748.lean), [Field25519.lean](../../Millipede/Lib/Crypto/Field25519.lean) | Proved against `Rfc7748` functional specs; DH commutativity remains deferred in [NEXT.md](../agents/NEXT.md). |
| Ed25519 | [Ed25519.lean](../../Millipede/Lib/Crypto/Ed25519.lean) | Proved against pure specs; algebraic group law and `edVerifySpec_edSignSpec` remain deferred in [NEXT.md](../agents/NEXT.md). |
| AES-256-CTR | [Aes.lean](../../Millipede/Lib/Crypto/Aes.lean) | Proved against FIPS 197 and SP 800-38A; GHASH and GCM remain to be added. |
| ML-KEM-768 | [MlKem.lean](../../Millipede/Lib/Crypto/MlKem.lean), [MlKemSpec.lean](../../Millipede/Lib/Crypto/MlKemSpec.lean), [MlKemNtt.lean](../../Millipede/Lib/Crypto/MlKemNtt.lean) | Proved against pure FIPS 203 specs including modulus check and implicit rejection; ML-KEM-1024 needs `k = 4`, and bounded-noise decapsulation remains deferred in [NEXT.md](../agents/NEXT.md). |
| ML-DSA-44/65/87 verify | [MlDsa.lean](../../Millipede/Lib/Crypto/MlDsa.lean) | Proved against pure FIPS 204 verification specs with constant-time and overflow proofs. |
| Pure parsers and CT codecs | [Parser.lean](../../Millipede/Lib/Parser.lean), [Codec.lean](../../Millipede/Lib/Codec.lean) | Ready for 16-byte headers, varints, TLV/DER, L3/L4 headers, `ctEq`, `WireCodec`, and `Canonical` non-malleability combinators. |
| Fixed-size containers | [SortedVec.lean](../../Millipede/Lib/SortedVec.lean), [Ring.lean](../../Millipede/Lib/Ring.lean), [Links.lean](../../Millipede/Lib/Links.lean), [Pool.lean](../../Millipede/Lib/Pool.lean), [Map.lean](../../Millipede/Lib/Map.lean) | Fixed-capacity tables with zero heap, including `Map.toAssoc`. |
| Syscall, TUN, and UDP shims | [Sys.lean](../../Millipede/Lib/Sys.lean) and [sys.c](../../scripts/examples/sys.c) | Direct `mp extern syscall`s for pure-slice Linux syscalls plus hardened `sys.c` with `copy_cstr`, `mp_open_beneath`, and `SysShimSpec`. |

### Reusable patterns from existing examples

Patterns from `Examples/Wg/` and `Examples/Ssh/` carry over directly.

- `Wg.lean` and `WgProto.lean` provide the reactor loop over `poll`, `readClock`, batch UDP and
  TUN reads, and `Reactor.prefixInvariant` lifted via `Headline.Holds`.
- [WgReplay.lean](../../Millipede/Examples/Wg/WgReplay.lean) provides a proved circular replay
  window that can be widened from 2048 to 8192 entries or bit-packed into 128 `UInt64` words.
- [WgRoute.lean](../../Millipede/Examples/Wg/WgRoute.lean) provides proved IPv4 and IPv6 CIDR
  longest-prefix matching for certificate containment and firewall rules.
- `WgText.lean`, `WgConfig.lean`, `WgSetup.lean`, `WgIo.lean`, and
  [WgTable.lean](../../Millipede/Examples/Wg/WgTable.lean) provide configuration parsing, TUN and
  socket setup, and the copy-out peer-table idiom.
- `Ssh/Keys.lean`, `Base64.lean`, `Crypto.lean`, `UserAuthCrypto.lean`, and `Sftp.lean` provide
  PEM decoding, `WireCodec` canonical proof patterns, hybrid ML-KEM+X25519 plumbing, and
  per-field `Secret` key custody.

### New modules required

Eleven new modules or extensions would be needed across the three tiers.

1. `HkdfSha256`, about 80 to 120 LOC, wrapping `Lib/Crypto/Sha256.hmacSha256` into `kdf1`, `kdf2`,
   and `kdf3` for Noise SHA-256, since [Lib/Crypto/Hkdf.lean](../../Millipede/Lib/Crypto/Hkdf.lean)
   uses BLAKE2s.
2. `AES-256-GCM` GHASH for Tier 2, about 600 to 900 LOC, adding constant-time `GF(2^128)`
   multiplication and J0/tag encryption over `Lib/Crypto/Aes.lean`.
3. Minimal Protobuf wire codec, about 800 to 1,400 LOC including proofs, covering varints,
   length-delimited fields, packed `uint32`, `int64`, `bool`, `bytes`, and `string`, while
   rejecting duplicate, unknown, non-minimal, or out-of-order fields on signed `cert/v1`.
4. Minimal ASN.1 DER codec, about 1,000 to 1,700 LOC including proofs, enforcing strict DER
   encoding on `SEQUENCE`, `OCTET STRING`, `BIT STRING`, `INTEGER`, `BOOLEAN`,
   `PRINTABLESTRING`, and `OPTIONAL` for `cert/v2`.
5. Nebula 16-byte `header` and `Noise_IX` (`ix_psk0`) state machine, about 700 to 1,100 LOC,
   including certificate payload embedding, index allocation, control frames, and rekey cutover.
6. Certificate validator and fixed-capacity CA pool, about 400 to 600 LOC, covering CA pools,
   SHA-256 blocklists, validity timestamps, `isCA`, issuer lookup, CIDR and group containment,
   curve checks, and PEM loading.
7. Fixed-capacity hostmap and pending-handshake tables with explicit full-table rejection or
   eviction policies and per-CA-peer caps matching PR `#2126`.
8. Flat configuration loader, about 500 to 800 LOC, avoiding a full YAML 1.2 parser while keeping
   wire interoperability identical.
9. Tier 2 Lighthouse client, `punchy` scheduler, and stateful L3/L4 group firewall with
   fixed-capacity `conntrack` over `Lib/Map.lean`, about 1,200 to 1,900 LOC combined.
10. Tier 3 `ML-KEM-1024` (`k = 4`, about 300 to 500 LOC) and `Noise_IX1+mlkem` / `hybrid-msg4`
    state machine (about 600 to 1,000 LOC), plus 3,000 to 6,000+ LOC of constant-time prime-field
    ECC if Tier 3b `P-384` or `P-256` is required.
11. Small `sys.c` and `Lib/Sys.lean` additions for IPv6 UDP underlay sockets if dual-stack
    underlay support is needed.

## Level-of-effort estimate

The table below calibrates each tier against `Examples/Wg/` and `Examples/Ssh/`.

| Tier | Impl and VC/CT LOC | Codec, protocol, and trace proof LOC | Subtotal excl. deferred algebraic crypto | Key risks |
|---|---:|---:|---:|---|
| Tier 1 MVP peer | 3,500–4,500 | 2,500–4,000 | 6,000–8,500 LOC | Add 1,000–1,400 LOC to support both `cert/v1` and `cert/v2`. |
| Tier 2 production peer | 3,000–4,500 | 2,800–4,500 | +5,800–9,000 LOC (12K–17.5K total) | `AES-256-GCM` GHASH and firewall plus conntrack trace theorems dominate. |
| Tier 3a PQ/hybrid | 1,200–2,000 | 1,200–2,200 | +2,400–4,200 LOC (14.5K–21.5K total) | Assumes pinned upstream spec; add 500–1,000 LOC if oversized PQ certs need UDP fragmentation. |
| Tier 3b CNSA 2.0 (`P-384`/`P-256`) | 3,000–5,000 | 2,500–4,500 | +5,500–9,500 LOC | Dominated by constant-time NIST Weierstrass ECC, ECDSA, and ECDH. |

Six vertical milestones stage the work cleanly.

1. M1 builds `HkdfSha256`, the 16-byte header, `cert/v2` DER or `cert/v1` Protobuf, and the
   certificate validator, tested against `nebula-cert` vectors.
2. M2 adds `Noise_IX`, ChaCha20-Poly1305, static hostmap, replay window, and a reactor loop
   interoperating with Go `nebula`.
3. M3 lifts Tier 1 invariants onto `Headline.Holds` traces: certificate containment, IP
   anti-spoofing, replay protection, canonical cert non-malleability, and bounded tables.
4. M4 adds `AES-256-GCM`, the stateful group firewall, `conntrack`, and default-deny trace
   theorems.
5. M5 adds the Lighthouse client, `punchy`, rekeying, and untrusted-control-plane isolation
   theorems.
6. M6 pins a PQ `slackhq/nebula` release and adds `ML-KEM-1024`, `hybrid-msg4` or `ix1_mlkem`,
   and downgrade-resistance plus pending-KEM cap theorems.

## End-to-end theorems

All trace theorems lift onto compiled machine traces via `Link.Headline.Holds.prefixTraces_of_invariant`
in [Millipede/Link/Traces.lean](../../Millipede/Link/Traces.lean) and `Reactor.prefixInvariant`.
They share the standard trust base of the Lean kernel, target ISA and syscall models, remaining
`scripts/examples/sys.c` shims, the `getrandom` entropy oracle, and Core `LabelSound` and
`CtSound` until compiler-level constant-time preservation lands per
[doc/agents/NEXT.md](../agents/NEXT.md).

### Properties shared with WireGuard

- Transport nonce uniqueness and anti-replay ensure strictly increasing per-session counters
  below the reject threshold, marking received counters only after AEAD open succeeds so no
  counter triggers two TUN writes.
- AEAD soundness and zero-key-leakage combine `aeadOpen_some_iff`, per-field `Secret` key
  custody, and `LabelSound.statement` to prevent private keys or unencrypted TUN packets from
  reaching UDP, stdout, or stderr.
- Handshake functional refinement proves `Noise_IX_25519_*_SHA256` initiator and responder derive
  swapped identical transport keys, parameterised on X25519 Diffie–Hellman commutativity.
- Key expiry and ephemeral zeroization prove that rekey and close scrub old session keys and
  handshake ephemeral buffers to zero.
- Two-peer compiled-binary coupling proves two compiled Nebula peers over reordering UDP agree on
  session keys and deliver only authenticated TUN packets.

### Properties unique to Nebula

| ID | Theorem | Concrete guarantee | Difficulty |
|---|---|---|---|
| N1 | CA certificate chain and constraint containment | Every peer installed in `hostmap` carries a valid CA signature over exact raw cert bytes by a frozen root CA in `caPool` with `isCA = true`, matching issuer SHA-256, valid time window containment, CIDR containment, `cert.groups ⊆ ca.groups`, and `sha256(cert) ∉ blocklist`. | Medium, 400–600 LOC |
| N2 | Canonical Protobuf and ASN.1 DER non-malleability | `decode b1 = some c → decode b2 = some c → b1 = b2`, rejecting duplicate or out-of-order fields, trailing garbage, non-minimal lengths or integers, non-canonical booleans, and extra unused bits to rule out parser differentials and blocklist bypasses. | Medium, 400–700 LOC per codec |
| N3 | Certificate-bound overlay IP anti-spoofing | Every inbound TUN write came from a freshly AEAD-opened `Message` frame of peer `p` whose CA-verified cert authorizes `srcIP(pkt)`, and outbound `dstIP(pkt)` resolves uniquely via `Longest` to `p` with `srcIP(pkt)` authorized by `self.cert`. | Low–medium, 250–400 LOC |
| N4 | Stateful group firewall default-deny and conntrack soundness | Over every compiled trace prefix, an inbound packet reaches TUN only when an explicit frozen inbound rule matches protocol, port, cert IPs, cert groups, and CA identity, or when an unexpired `conntrack` entry matches the exact reversed 5-tuple created by an allowed outbound packet, and symmetrically outbound. | Medium–high, 600–1,000 LOC |
| N5 | PQ and hybrid handshake downgrade resistance | Under a PQ policy, no trace prefix accepts a classical `ix_psk0` message, installs transport keys without binding ML-KEM encaps/decaps into transcript hash `h` and `msg4`, or mixes a classical cert into a PQ session. | Medium, 250–400 LOC on state machine |
| N6 | Lighthouse and hole-punching isolation | Malicious `LightHouse`, `Test`, or `RecvError` packets cannot insert or overwrite `hostmap` identities, certs, groups, or overlay IPs, cannot bypass firewall rules or trigger TUN writes, and cannot exceed UDP probe rate bounds. | Medium, 300–500 LOC |
| N7 | Fixed-memory and bounded-table DoS resilience | Static stack bounds hold alongside non-interference across `hostmap`, `localIndex`, `pendingHandshakes`, `pendingKemResponders`, `conntrack`, and `lighthouseCache`, so malformed datagrams leave established sessions untouched and saturated tables fail closed. | Medium, 350–550 LOC |

## Comparison with WireGuard

| Dimension | WireGuard (`Examples/Wg/`) | Slack Nebula |
|---|---|---|
| Protocol surface | Compact and frozen: one binary format, Noise `IKpsk2`, ChaCha20-Poly1305, X25519, no PKI, no discovery, no firewall. | Three to five times larger: 16-byte header, Protobuf, ASN.1 DER, PEM, CA pool and blocklist, two ciphers, Lighthouse discovery, hole punching, and stateful L3/L4 group firewall. |
| Spec stability | Stable whitepaper with no wire churn. | Classical v1 and v2 are stable in v1.10+, while PQ and hybrid drafts remain active upstream. |
| Crypto reuse | Reuses `Lib/Crypto/` (`Aead`, `Blake2s`, `Hkdf`, `X25519`). | Adds `HkdfSha256`, `AES-256-GCM` GHASH in Tier 2, `ML-KEM-1024` in Tier 3a, and `P-384` ECC only for Tier 3b. |
| Security guarantees | Authenticated tunnel with CryptoKey `AllowedIPs` routing, anti-replay, and UDP cookie anti-amplification, already built and proved. | Adds CA-enforced PKI containment, canonical certificate parsing, default-deny stateful group firewalling, untrusted-lighthouse isolation, and PQ-hybrid downgrade resistance over compiled machine traces. |

## Strategy when resumed

1. Build Tier 1 with `chachapoly`, `Curve25519` and `Ed25519`, and `cert/v2` DER, about 6,000 to
   8,500 LOC, proving N1 through N3 and N7.
2. Expand to Tier 2, adding N4 stateful group firewall verification, `AES-256-GCM`, and N6
   Lighthouse and `punchy` isolation.
3. Defer Tier 3a until `slackhq/nebula` freezes its `hybrid-msg4` wire specification, and omit
   Tier 3b `P-384` unless CNSA 2.0 compliance is required.
