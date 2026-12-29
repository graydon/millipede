# Evaluation: Implementing & Verifying a Slack Nebula Node in Millipede

> **Status: Deferred.** Postponed for a future workstream. Re-verify upstream `slackhq/nebula`
> PQ/hybrid wire formats (`cert/v2`, `ix1_mlkem`, `hybrid-msg4`) against a tagged release before
> starting implementation.

Grounded in [Millipede/Examples/Wg/](../../Millipede/Examples/Wg),
[Millipede/Examples/Ssh/](../../Millipede/Examples/Ssh),
[Millipede/Lib/Crypto/](../../Millipede/Lib/Crypto),
[Millipede/Lib/](../../Millipede/Lib),
[scripts/examples/sys.c](../../scripts/examples/sys.c), and `slackhq/nebula` (including v1.10+
ASN.1 `cert/v2` and PQC PRs `#2124`, `#2126`, `#2131`).

---

## Key Protocol Notes & Spec-Stability Warnings (`slackhq/nebula`)

Before scoping, four details from `slackhq/nebula` matter materially for Millipede:

1. **Header layout (`header/header.go`):** Fixed 16-byte binary header: `version:1` (`Version = 1`), `type:1` (`Handshake = 0`, `Message`, `RecvError`, `LightHouse`, `Test`, `CloseTunnel`), `subtype:1`, `reserved:1`, `remoteIndex:4` (big-endian), `messageCounter:8` (big-endian). *(Pin exact `MessageType`/`SubType` numeric ordinals directly against the target `slackhq/nebula` commit before coding.)*
2. **`cert/v1` is Protobuf, whereas `cert/v2` (Nebula v1.10+) is ASN.1 DER — NOT Protobuf:**
   - **v1 (`cert.proto`):** `RawNebulaCertificate { Details, Signature }` and `RawNebulaCertificateDetails { Name, Ips (packed BE uint32 IP/mask pairs, IPv4 only), Subnets, Groups, NotBefore, NotAfter, PublicKey, IsCA, Issuer (SHA-256) }`. Lacks canonical encoding.
   - **v2 (ASN.1 DER):** Switched away from Protobuf specifically for canonical deterministic encoding, multi-IP / IPv6 CIDRs, and algorithm agility (with `details` wrapped as raw `OCTET STRING` so signature verification operates on the exact signed DER bytes). Supporting *both* v1 and v2 therefore requires **two** small codecs (minimal Protobuf for `handshake.proto` / `nebula.proto` / `cert/v1`, plus minimal ASN.1 DER for `cert/v2`).
3. **Ongoing PQ / hybrid migration (`slackhq/nebula` PRs `#2124`, `#2126`, `#2131`, branches `flynn-noise-mlkem`, `hybrid-msg4`):**
   - Classical handshake is `ix_psk0` (Noise `IX` with `psk0`, X25519 + SHA-256 + `aes` [AES-256-GCM default] or `chachapoly` [ChaCha20-Poly1305]; `handshake_ix.go` stages 0/1/2; `handshake.proto` carries `NebulaHandshake` / `NebulaHandshakeDetails { Cert, InitiatorIndex, ResponderIndex, Cookie, Time }`).
   - PQ/hybrid work adds a 4-message confirm handshake (`hybrid-msg4`), hybrid KEM protocols with adversarial fuzzers (`#2124`), configurable per-CA-verified-peer pending KEM responder caps (`#2126`), omitting signatures from v2 fingerprints for hybrid curves (`#2131`), `RecombineValidatedKey` to skip redundant KEM key validation, and candidate suites including `MLKEM1024_MLDSA87` (pure PQ, no classical component), hybrid `Ed25519_MLKEM768_MLDSA65`, and CNSA 2.0 `P384_MLKEM1024_MLDSA87` (`Noise_IX1` / `ix1_mlkem`).
   - **Spec stability warning:** Wire framing, hybrid fingerprint definition (`#2131`), message count (`msg4`), responder DoS limits, and suite IDs shift across upstream PRs. Do not freeze Tier 3 proof obligations until targeting a tagged release commit.
4. **Anti-replay & rekeying:** Circular `uint64`-word bitmap (`bits.go`); `ReplayWindow` expanded from `1024` to `8192` in newer releases (vs WireGuard's `2048` byte-array window in [WgReplay.lean](../../Millipede/Examples/Wg/WgReplay.lean)).

---

## 1. Implementation Scope Tiers & Interop Targets

| Tier | Interop Target & Features | Explicitly Deferred / Out of Scope |
|---|---|---|
| **Tier 1 — MVP Peer** | `header` v1 parser/serializer; classical `Noise_IX_25519_ChaChaPoly_SHA256` (`ix_psk0`) with `chachapoly` cipher; `Curve25519` / `Ed25519` certs (`cert/v1` Protobuf **or** `cert/v2` ASN.1 DER — pick **v2 first** for canonical bytes + IPv6, add v1 only if legacy interop needed); CA signature + `notBefore`/`notAfter` + subnet/group containment + SHA-256 blocklist; minimal `handshake.proto`; static hostmap (`static_host_map`, fixed capacity); local-index lookup; replay window; basic TUN I/O + static allow-list firewall; `TestRequest`/`TestReply` + `CloseTunnel` + `RecvError`. | `AES-256-GCM`, Lighthouse protocol, NAT hole punching, relays, stateful conntrack, `P-256`, PQ/hybrid handshakes, live `SIGHUP` reload. |
| **Tier 2 — Production Classical Peer** | Adds `AES-256-GCM` (`cipher: aes`, Nebula's default for stock-config interop); **Lighthouse client** (`nebula.proto`: `HostQuery`, `HostQueryReply`, `HostUpdateNotification`, `HostPunchNotification` with `VpnIp`/`IpAndPorts`); **`punchy`** NAT hole punching (`respond`, periodic UDP punches); **rehandshake/rekey** & tunnel teardown (`connection_manager`); **full stateful group-based L3/L4 host firewall** (`proto`/`port`/`host`/`group`/`groups` [AND]/`cidr`/`ca_name`/`ca_sha`/`any` + fixed-capacity `conntrack` with TCP/UDP/default timeouts); dual v1+v2 cert interop (`initiating_version`). | **Optional / separate add-ons:** Lighthouse *server* role (`am_lighthouse`), **relays** (`am_relay`, `relays`, `RelayVpnIp` forwarding), `P-256` FIPS mode, PQ/hybrid. |
| **Tier 3 — PQ / Hybrid Peer** | Tracks `slackhq/nebula`'s PQ migration (`ix1_mlkem` / `hybrid-msg4` per `#2124`/`#2126`/`#2131`), **strongly favoring two sub-tiers**:<br>• **3a (Millipede-native crypto):** `Ed25519_MLKEM768_MLDSA65` or pure-PQ `MLKEM1024_MLDSA87` (reuses existing `Ed25519`, `X25519`, `MlKem`[+1024], `MlDsa`[`mlDsaVerify87`]).<br>• **3b (CNSA 2.0):** `P384_MLKEM1024_MLDSA87` (only if NIST P-384 interop is mandatory — adds large ECC work).<br>Includes pending-KEM-responder caps (`#2126`), hybrid v2 cert fingerprint rules (`#2131`), and strict no-fallback suite negotiation. | Relays unless needed; tracking unstable upstream drafts continuously (pin a release commit). |

**Core vs. optional boundary:** Lighthouse *server* mode and relays are optional for an end-node client/peer, and keeping `RelayVpnIp` out of Tier 1/2 dramatically simplifies the anti-spoofing and firewall trust model.

---

## 2. Building-Blocks Inventory

### A. Already Have (Ready or Minor Glue)
| Component | Millipede Module | Status / Gap |
|---|---|---|
| **SHA-256 & HMAC-SHA256** | [Sha256.lean](../../Millipede/Lib/Crypto/Sha256.lean) | **Proved** vs FIPS 180-4 / RFC 2104 (`sha256`, `hmacSha256`). Used for Noise-SHA256, cert fingerprints, blocklist, HKDF. |
| **SHA-512 & SHA-3 / SHAKE128/256** | [Sha512.lean](../../Millipede/Lib/Crypto/Sha512.lean), [Sha3.lean](../../Millipede/Lib/Crypto/Sha3.lean) | **Proved** vs FIPS 180-4 / FIPS 202. Backs Ed25519, ML-KEM, ML-DSA. |
| **ChaCha20-Poly1305** | [Aead.lean](../../Millipede/Lib/Crypto/Aead.lean), [AeadProof.lean](../../Millipede/Lib/Crypto/AeadProof.lean), [Poly1305.lean](../../Millipede/Lib/Crypto/Poly1305.lean), [Rfc8439.lean](../../Millipede/Lib/Crypto/Rfc8439.lean) | **Proved** seal→open (`aeadSeal_opens`) and converse `aeadOpen_some_iff` with `out' = out` on tag mismatch. |
| **X25519** | [X25519.lean](../../Millipede/Lib/Crypto/X25519.lean), [Rfc7748.lean](../../Millipede/Lib/Crypto/Rfc7748.lean), [Field25519.lean](../../Millipede/Lib/Crypto/Field25519.lean) | **Proved** vs `Rfc7748` functional spec; DH commutativity remains deferred in [NEXT.md](../agents/NEXT.md). |
| **Ed25519** | [Ed25519.lean](../../Millipede/Lib/Crypto/Ed25519.lean) | **Proved** vs pure specs (`edDerivePk`, `edSign`, `edVerify`); algebraic group law / `edVerifySpec_edSignSpec` deferred in [NEXT.md](../agents/NEXT.md). |
| **AES-256-CTR (block core)** | [Aes.lean](../../Millipede/Lib/Crypto/Aes.lean) | **Proved** `aes256Expand`, `aes256Encrypt`, `aes256CtrXor` vs FIPS 197 / SP 800-38A. **No GHASH / GCM.** |
| **ML-KEM-768** | [MlKem.lean](../../Millipede/Lib/Crypto/MlKem.lean), [MlKemSpec.lean](../../Millipede/Lib/Crypto/MlKemSpec.lean), [MlKemNtt.lean](../../Millipede/Lib/Crypto/MlKemNtt.lean) | **Proved** vs pure FIPS 203 specs (including `ek` modulus check and FO implicit rejection); hardcoded to `k = 3` (ML-KEM-1024 needs `k = 4`), bounded-noise decapsulation deferred in [NEXT.md](../agents/NEXT.md). |
| **ML-DSA-44/65/87 (verify)** | [MlDsa.lean](../../Millipede/Lib/Crypto/MlDsa.lean) | **Proved** `mlDsaVerify44`, `mlDsaVerify65`, `mlDsaVerify87` vs pure FIPS 204 verification specs with CT and overflow proofs. |
| **Pure parsers & CT codecs** | [Parser.lean](../../Millipede/Lib/Parser.lean), [Codec.lean](../../Millipede/Lib/Codec.lean) | Ready for 16-byte `header`, varints, TLV/DER, L3/L4 header parsing, `ctEq`, `WireCodec`, and `Canonical` non-malleability combinators. |
| **Fixed-size containers** | [SortedVec.lean](../../Millipede/Lib/SortedVec.lean), [Ring.lean](../../Millipede/Lib/Ring.lean), [Links.lean](../../Millipede/Lib/Links.lean), [Pool.lean](../../Millipede/Lib/Pool.lean), [Map.lean](../../Millipede/Lib/Map.lean) | Fixed-capacity tables with zero heap, including `Map.toAssoc` functional model. |
| **Syscall / TUN / UDP shims** | [Sys.lean](../../Millipede/Lib/Sys.lean) + [sys.c](../../scripts/examples/sys.c) | Direct `mp extern syscall`s for pure-slice Linux syscalls plus hardened `sys.c` (`copy_cstr`, `mp_open_beneath`, `SysShimSpec`). |

### B. Direct Reuse from `Examples/Wg/` (and `Examples/Ssh/`)
- **From `Wg/`:**
  - `Wg.lean` + `WgProto.lean` pattern: reactor loop (`poll` + `readClock` + batch UDP/TUN reads + `Reactor.prefixInvariant` lifted via `Headline.Holds`).
  - [WgReplay.lean](../../Millipede/Examples/Wg/WgReplay.lean): proved `fresh` / `mark` / `clearFrom` circular window — widen constant `2048 → 8192` (or bit-pack `8192` bits = 128 `UInt64`s to match Nebula's `bits.go`).
  - [WgRoute.lean](../../Millipede/Examples/Wg/WgRoute.lean): proved IPv4/IPv6 CIDR longest-prefix match (`Routes`, `addRoute`, `dstKey`, `srcKey`) — reuse for cert containment and firewall rules.
  - `WgText.lean` / `WgConfig.lean` / `WgSetup.lean` / `WgIo.lean`: config parsing, `openTun`, `openSocket`, `readClock`, `getrandom`, CLI handling.
  - [WgTable.lean](../../Millipede/Examples/Wg/WgTable.lean): copy-out / call / copy-back peer-table idiom + `AllInv` / `view_lift`.
- **From `Ssh/`:**
  - `Keys.lean` / `Base64.lean` pattern: PEM decoding (`-----BEGIN NEBULA CERTIFICATE-----`, etc.) and `WireCodec` canonical proof style.
  - `Crypto.lean` / `UserAuthCrypto.lean` / `Sftp.lean` patterns: hybrid KEX plumbing (`MlKem` + `X25519` + `Sha256`), `Ed25519` verification wiring, per-field `Secret` key custody, and `Lib/Codec` readers/writers.

### C. Must Build (New Modules)
1. **`HkdfSha256` (~80–120 LOC):** [Lib/Crypto/Hkdf.lean](../../Millipede/Lib/Crypto/Hkdf.lean) is BLAKE2s-only; wrap `Lib/Crypto/Sha256.hmacSha256` into `kdf1/2/3` for Noise `SHA256`.
2. **`AES-256-GCM` GHASH (~600–900 LOC, Tier 2):** Constant-time `GF(2^128)` multiplication (no secret-indexed lookup tables) + `ghash` + J0/tag encryption reusing `Lib/Crypto/Aes.aes256Encrypt` and `aes256CtrXor`.
3. **Minimal Protobuf wire codec (~400–700 LOC impl + 400–700 LOC canonicality/round-trip proofs):** Varint, length-delimited, packed `uint32` (BE pairs for v1 IPs/subnets), `int64`, `bool`, `bytes`, `string`, rejecting duplicate/unknown/non-minimal/out-of-order fields for signed `cert/v1` (and strict parsing for `handshake.proto` / `nebula.proto`).
4. **Minimal ASN.1 DER codec (~500–800 LOC impl + 500–900 LOC canonicality/round-trip proofs):** Strict DER `SEQUENCE`, `OCTET STRING`, `BIT STRING`, `INTEGER`, `BOOLEAN`, `PRINTABLESTRING`, `OPTIONAL` — rejecting indefinite length, non-minimal lengths, non-zero unused bits, non-minimal integers, non-canonical `BOOLEAN` (`∉ {0x00, 0xff}`). *(Required for `cert/v2`, including PQ.)*
5. **Nebula `header` (16 B) + `Noise_IX` / `ix_psk0` state machine (~700–1,100 LOC):** Handshake stages 0/1/2 (classical) + cert payload embedding + local/remote index allocation + `Test`/`CloseTunnel`/`RecvError` + rekey/cutover.
6. **Cert validator & CA pool (~400–600 LOC):** Fixed-capacity CA pool (e.g., 8–16 CAs), blocklist table (e.g., 64–256 SHA-256 digests), validity timestamps, `isCA`, issuer fingerprint lookup, IP/subnet CIDR containment, group containment, curve check, PEM loader.
7. **Fixed-capacity hostmap & pending-handshake table (no heap):** E.g., `maxPeers = 64` (or 16 like `Wg`), `maxLocalIdx = 128`, `maxPending = 32` (with per-CA-peer cap per PR `#2126`), explicit eviction/rejection policy when full.
8. **Config loader (~500–800 LOC):** Simplified YAML subset or flat `Key = value` (like `WgConfig.lean`) — avoid a full YAML 1.2 parser in Millipede.
9. **Tier 2 additions:**
   - **Lighthouse client + `punchy` (~500–800 LOC):** `HostQuery`, `HostQueryReply`, `HostUpdateNotification`, `HostPunchNotification`, bounded query cache + rate-limited punch scheduler.
   - **Stateful group-based L3/L4 firewall + fixed-capacity `conntrack` (~700–1,100 LOC):** IPv4/IPv6 + TCP/UDP/ICMP header parser, rule table, fixed group-ID interning, `conntrack` table using `Lib/Map.lean` with TCP/UDP/default expiry and explicit full-table policy.
10. **Tier 3 additions:**
    - **`ML-KEM-1024` (~300–500 LOC delta):** Parameterize or instantiate `Lib/Crypto/MlKem.lean` for `k=4`, `η1=2`, `η2=2`, `du=11`, `dv=5`, `ek=1568 B`, `dk=3168 B`, `ct=1568 B`.
    - **`Noise_IX1+mlkem` / `hybrid-msg4` (~600–1,000 LOC):** 4-message confirm handshake, pending KEM responder state slots, hybrid v2 fingerprint (`#2131`), suite negotiation lock.
    - **If Tier 3b (`P-384`) or FIPS `P-256` is required:** **+3,000–6,000+ LOC** (constant-time prime-field `GF(p)`, short Weierstrass ECC, ECDH, ECDSA verify/sign, low-S canonicalization) — none exists in Millipede today.
11. **Small `sys.c` / `Lib/Sys.lean` updates:** IPv6 UDP socket support if dual-stack underlay is needed (`Wg` is IPv4 underlay only).

---

## 3. Level-of-Effort Estimate

| Tier / Milestone | Impl + VC/CT LOC | Codec / Protocol / Trace Proof LOC | Subtotal (excl. Deferred Algebraic Crypto) | Notes / Key Risks |
|---|---|---|---|---|
| **Tier 1 — MVP Peer** (`chachapoly`, `Curve25519`/`Ed25519`, `cert/v2` DER [*or* `v1` Protobuf], static hostmap, basic firewall) | ~3,500–4,500 | ~2,500–4,000 | **~6,000–8,500 LOC** | Add **+1,000–1,400 LOC** if supporting *both* `cert/v1` and `cert/v2` in Tier 1. |
| **Tier 2 — Production Peer** (+ `AES-256-GCM`, Lighthouse client, `punchy`, rekey, full stateful group firewall + conntrack) | ~3,000–4,500 | ~2,800–4,500 | **+~5,800–9,000 LOC** *(cumul. **~12K–17.5K LOC**)* | `AES-256-GCM` GHASH and firewall+conntrack trace theorem dominate. |
| **Tier 3a — PQ / Hybrid (`Ed25519_MLKEM768_MLDSA65` or `MLKEM1024_MLDSA87`)** | ~1,200–2,000 | ~1,200–2,200 | **+~2,400–4,200 LOC** *(cumul. **~14.5K–21.5K LOC**)* | Assumes pinned upstream spec; add **+500–1,000 LOC** if UDP fragmentation/reassembly is needed for oversized PQ certs/CTs. |
| **Tier 3b — CNSA 2.0 (`P-384` / `P-256`)** | ~3,000–5,000 | ~2,500–4,500 | **+~5,500–9,500 LOC** | Dominated by constant-time NIST Weierstrass ECC + ECDSA + ECDH. |

**Suggested staging (vertical slices):**
1. **M1:** `HkdfSha256` + `header` (16 B) + `cert/v2` DER (or `cert/v1` Protobuf) + cert validator + unit tests against `nebula-cert` vectors.
2. **M2:** `Noise_IX` (`ix_psk0`) + `chachapoly` + static hostmap + replay window + `Wg`-style reactor loop interoperating with stock Go `nebula`.
3. **M3:** Tier 1 `Headline.Holds` trace theorems (cert containment, IP anti-spoofing, replay, canonical cert non-malleability, bounded tables).
4. **M4:** `AES-256-GCM` + full stateful group firewall + `conntrack` + firewall default-deny/conntrack trace theorem.
5. **M5:** Lighthouse client + `punchy` + rekey + isolation/anti-amplification trace theorem.
6. **M6:** Pin PQ `slackhq/nebula` release → `ML-KEM-1024` + `hybrid-msg4` / `ix1_mlkem` + downgrade-resistance & pending-KEM cap theorems.

---

## 4. End-to-End Theorems Provable About a Millipede Nebula Node

All trace theorems below lift cleanly via `Link.Headline.Holds.prefixTraces_of_invariant` ([Millipede/Link/Traces.lean](../../Millipede/Link/Traces.lean)) and `Reactor.prefixInvariant` onto compiled machine traces — trusting the Lean kernel, target ISA/syscall model, remaining `scripts/examples/sys.c` shims, `getrandom` entropy oracle, and `LabelSound.statement` / `CtSound` at Core (until compiler-level CT leakage preservation lands per [doc/agents/NEXT.md](../agents/NEXT.md)).

### A. Properties Shared with WireGuard
- **Transport nonce uniqueness & anti-replay:** Strictly increasing per-session `messageCounter` below reject threshold; every received counter marked **only after** AEAD open succeeds; no counter causes two TUN writes.
- **AEAD seal/open soundness & zero-key-leakage:** `aeadOpen_some_iff` leaves `out` untouched on tag mismatch; per-field `Secret` key custody plus `LabelSound.statement` prevents private/session keys or unencrypted TUN packets from reaching UDP/stdout/stderr.
- **Handshake functional refinement & key agreement:** `Noise_IX_25519_*_SHA256` initiator/responder produce swapped identical transport keys (parameterized on X25519 DH commutativity).
- **Key expiry & ephemeral zeroization:** Rekey/close scrubs old session keys and handshake ephemeral buffers (`∀ i < 32, buf'[i] = 0`).
- **Two-peer compiled-binary coupling:** Two compiled Millipede Nebula peers over reordering UDP agree on session keys and every TUN packet delivered came from an authenticated peer.

### B. Properties Uniquely Compelling for Nebula

| # | Theorem | Concrete Statement / Guarantee | Difficulty |
|---|---|---|---|
| **N1** | **CA Certificate Chain & Constraint Containment Soundness** | Every peer record installed in `hostmap` implies: valid CA signature (`Ed25519.edVerifySpec` / `MlDsa.mlDsaVerifySpec`) over exact raw cert bytes by a frozen root CA in `caPool` with `isCA = true` and matching `issuer` SHA-256; validity window containment (`ca.notBefore ≤ cert.notBefore`, `cert.notAfter ≤ ca.notAfter`, `cert.notBefore ≤ now ≤ cert.notAfter`); IP/subnet CIDR containment; `cert.groups ⊆ ca.groups`; and `sha256(cert) ∉ blocklist`. | **Medium** (~400–600 LOC) |
| **N2** | **Canonical Protobuf (v1) & ASN.1 DER (v2) Non-Malleability on Signed Cert Bytes** | `decode b1 = some c → decode b2 = some c → b1 = b2` (no duplicate/out-of-order fields, trailing garbage, non-minimal lengths/integers, non-canonical `BOOLEAN`, or extra unused bits), eliminating Go-vs-Millipede parser differentials and blocklist-bypass malleability. | **Medium** (~400–700 LOC per codec) |
| **N3** | **Certificate-Bound Overlay IP Anti-Spoofing** | Every inbound TUN `write` packet came from a freshly AEAD-opened `Message` frame of peer `p` whose CA-verified cert contains `srcIP(pkt) ∈ p.cert.ips ∪ p.cert.subnets` (and outbound `dstIP(pkt)` resolves uniquely via `Longest` to `p` with `srcIP(pkt) ∈ self.cert.ips`). | **Low–Medium** (~250–400 LOC) |
| **N4** | **Stateful Group-Based Firewall Default-Deny & Conntrack Soundness (`Headline.Holds`)** | Over every prefix of the compiled binary trace, an inbound IP packet is written to TUN only if either an explicit frozen inbound rule matches `(proto/port, p.cert.ips, p.cert.groups, p.cert.caName, p.cert.caSha)` or an unexpired `conntrack` entry matches the exact reversed 5-tuple created by an allowed outbound packet; same symmetrically for outbound. | **Medium–High** (~600–1,000 LOC) |
| **N5** | **PQ / Hybrid Handshake Downgrade Resistance** | When policy requires PQ/hybrid mode, no trace prefix accepts a classical `ix_psk0` message, installs transport keys without executing ML-KEM encaps/decaps bound into the Noise transcript hash `h` (plus `msg4`), or mixes a classical-only cert into a PQ session. | **Medium** (~250–400 LOC on state machine) |
| **N6** | **Lighthouse & Hole-Punching Isolation (Untrusted Control Plane)** | Any `LightHouse` or `Test`/`RecvError` packet — even from a malicious lighthouse — cannot insert or overwrite a `hostmap` identity/cert/group/overlay-IP entry, bypass firewall rules or cause a TUN write, or exceed UDP probe amplification bounds. | **Medium** (~300–500 LOC) |
| **N7** | **Fixed-Memory / Bounded-Table DoS Resilience Under Floods** | Static stack/memory bound (`Headline.Holds.stack`) + non-interference across `hostmap`, `localIndex`, `pendingHandshakes`, `pendingKemResponders`, `conntrack`, and `lighthouseCache`: malformed datagrams leave established sessions untouched and full tables fail closed. | **Medium** (~350–550 LOC) |

---

## 5. Candid Comparison: Slack Nebula vs. Stock WireGuard in Millipede

| Dimension | Stock WireGuard (`Examples/Wg/`) | Slack Nebula (Millipede Target) |
|---|---|---|
| **Protocol & attack surface** | **Tiny & frozen:** 1 binary format, 1 Noise pattern (`IKpsk2`), 1 cipher (`ChaCha20-Poly1305`), 1 curve (`X25519`), 0 PKI, 0 discovery, 0 firewall. | **3–5× larger:** 16 B header + Protobuf (`handshake`, `nebula`, `cert/v1`) + ASN.1 DER (`cert/v2`) + PEM + CA pool/blocklist + 2 ciphers (`aes`/`chachapoly`) + discovery/hole-punching + stateful L3/L4 group firewall. |
| **Spec stability** | Rock-solid (whitepaper unchanged for years). | Classical v1/v2 is stable (`v1.10+`); **PQ/hybrid (`ix1_mlkem` / `hybrid-msg4` / `#2124`–`#2131`) is a moving target.** |
| **Crypto reuse** | Reuses `Lib/Crypto/` (`Aead`, `Blake2s`, `Hkdf`, `X25519`). | Needs `HkdfSha256`, `AES-256-GCM` GHASH (Tier 2), `ML-KEM-1024` (Tier 3a), and P-384 ECC only if CNSA 2.0 is required. |
| **Flagship end-to-end security story** | Strong crypto + CryptoKey `AllowedIPs` + replay + UDP cookie anti-amplification (already built and proved). | *"Zero-trust PKI-enforced, canonical-cert, default-deny stateful group firewall, untrusted-lighthouse-isolated, bounded-memory, PQ-hybrid downgrade-resistant VPN — down to compiled machine bytes."* |

### Recommended Strategy When Resumed
1. Build **Nebula Tier 1 (`chachapoly` + `Curve25519`/`Ed25519` + `cert/v2` DER)** as the proof-of-concept (**~6–8.5K LOC**) targeting **N1–N3 + N7**.
2. Expand to **Tier 2** (**N4** stateful group firewall — the single highest-value theorem unique to Nebula — plus `AES-256-GCM` & **N6** lighthouse/punchy isolation).
3. Defer **Tier 3a (`MLKEM1024_MLDSA87` / `Ed25519_MLKEM768_MLDSA65`)** until `slackhq/nebula` freezes its `hybrid-msg4` / `#2124`–`#2131` wire spec, and avoid **Tier 3b (`P-384`)** unless CNSA 2.0 compliance requires it.
