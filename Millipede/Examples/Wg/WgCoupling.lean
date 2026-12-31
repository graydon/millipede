module

public import Millipede.Examples.Wg.Wg
public import Millipede.Examples.Wg.WgHandshake
public import Millipede.Examples.Wg.WgResponder
public import Millipede.Examples.Wg.WgNoise
public import Millipede.Lib.Crypto.Rfc8439

/-!
## Two-Peer WireGuard UDP Coupling (`C5`)

Couples two independently compiled `wg` instances (`wg_initiator ↔ wg_responder`) over a
reordering/dropping UDP medium (no `InOrder` assumption on type-4 transport datagrams), composing:
- `C1` (`WgResponder.noise_ikpsk2_roundtrip`) for matching `(sendKey, recvKey)` derivation,
- `Rfc8439.aeadOpen_aeadSeal` / `Rfc8439.aeadOpen_some_iff` for transport AEAD integrity/decryption,
- `C2` (`Wg.wg_routes_conforms`) for `AllowedIPs` longest-prefix routing on both peers,
- `C3` (`Wg.wg_conforms`, `Wg.wg_conforms_send4_bound`) for counter monotonicity,
  `rejectAfterMessages` bounds, and anti-replay.
-/

namespace Millipede.Examples.Wg

open Millipede.Lib.Crypto Millipede.Lib.Crypto.Rfc8439
open Millipede.Link Millipede.Sim

/-- A reordering and dropping UDP medium between two peers, where every `recvName` event on the
receiver matches some `sendName` event in the sender's trace with identical payload bytes and no
ordering constraint on type-4 transport datagrams. -/
public def UdpDeliveredFrom (tSender tReceiver : List Event) : Prop :=
  ∀ er ∈ tReceiver,
    er.call.name = recvName →
      ∃ es ∈ tSender, es.call.name = sendName ∧ es.call.bytesIn = er.answer.bytesOut

/-- Two independently compiled `wg` instances together with prefix traces coupled over a
reordering and dropping UDP medium. This is a mix of data and proofs. -/
public structure CoupledWgPair where
  /-- compiled initiator instance -/
  initPeer : CompiledWg
  /-- compiled responder instance -/
  respPeer : CompiledWg
  /-- prefix trace of the initiator machine -/
  traceI : List Event
  /-- prefix trace of the responder machine -/
  traceR : List Event
  /-- `traceI` is a prefix trace of `initPeer` -/
  prefixI : initPeer.machine.PrefixTraces initPeer.start traceI
  /-- `traceR` is a prefix trace of `respPeer` -/
  prefixR : respPeer.machine.PrefixTraces respPeer.start traceR
  /-- UDP datagrams received by `respPeer` were sent by `initPeer` -/
  udpIR : UdpDeliveredFrom traceI traceR
  /-- UDP datagrams received by `initPeer` were sent by `respPeer` -/
  udpRI : UdpDeliveredFrom traceR traceI

/-- Coupled `Noise_IKpsk2` and RFC 8439 transport outcome for a two-peer WireGuard session
providing complementary 32-byte keys with AEAD roundtrip and tag-authentication guarantees.
This is proof-only evidence. -/
public structure CoupledSessionKeys (dhSpec : NoiseDhSpec) (inp : NoiseHandshakeInputs)
    (kSend kRecv : List Nat) : Prop where
  /-- end-to-end `Noise_IKpsk2` key agreement -/
  roundtrip : NoiseRoundtrip dhSpec inp kSend kRecv
  /-- any plaintext sealed under `kSend` opens back to itself under any counter -/
  sealOpen :
    ∀ c pt : List Nat,
      ∀ cnt : Nat,
        c = kSend →
          aeadOpen c (wgNonceSpec cnt) [] ((aeadSeal c (wgNonceSpec cnt) [] pt).take pt.length)
              ((aeadSeal c (wgNonceSpec cnt) [] pt).drop pt.length) =
            some pt
  /-- any ciphertext authenticated under `kRecv` carries the exact Poly1305 tag -/
  openTag :
    ∀ c ct recvTag pt : List Nat,
      ∀ cnt : Nat,
        c = kRecv →
          aeadOpen c (wgNonceSpec cnt) [] ct recvTag = some pt →
          tag c (wgNonceSpec cnt) [] ct = recvTag
  /-- any ciphertext authenticated under `kRecv` decrypts to the ChaCha20 keystream plaintext -/
  openPlain :
    ∀ c ct recvTag pt : List Nat,
      ∀ cnt : Nat,
        c = kRecv →
          aeadOpen c (wgNonceSpec cnt) [] ct recvTag = some pt →
          pt = encrypt c 1 (wgNonceSpec cnt) ct

/-- Full two-peer coupling outcome combining monitor acceptance, counter bounds, `AllowedIPs`
routing, and `Noise_IKpsk2` + AEAD transport integrity. This is proof-only evidence. -/
public structure CoupledOutcome (pair : CoupledWgPair) (dhSpec : NoiseDhSpec)
    (inp : NoiseHandshakeInputs) : Prop where
  /-- initiator trace is accepted by `protocol` -/
  acceptsI : protocol.Accepts pair.traceI
  /-- responder trace is accepted by `protocol` -/
  acceptsR : protocol.Accepts pair.traceR
  /-- initiator type-4 send counters stay below `rejectAfterMessages` -/
  send4BoundI : Send4Bounded pair.traceI
  /-- responder type-4 send counters stay below `rejectAfterMessages` -/
  send4BoundR : Send4Bounded pair.traceR
  /-- initiator TUN writes obey longest-prefix `AllowedIPs` routing -/
  routesI : TunWritesRouted pair.traceI
  /-- responder TUN writes obey longest-prefix `AllowedIPs` routing -/
  routesR : TunWritesRouted pair.traceR
  /-- complementary transport keys with AEAD roundtrip and authentication -/
  sessionKeys : ∃ kSend kRecv, CoupledSessionKeys dhSpec inp kSend kRecv

/-- Two independently compiled `wg` instances coupled over a reordering and dropping UDP medium
preserve monitor acceptance, counter bounds, `AllowedIPs` longest-prefix routing, and
`Noise_IKpsk2` plus RFC 8439 AEAD transport integrity. Proved by combining the per-peer trace
conformance theorems with `noise_ikpsk2_roundtrip` and the RFC 8439 AEAD roundtrip and
authentication lemmas. -/
public theorem wg_session_coupled (pair : CoupledWgPair) (dhSpec : NoiseDhSpec)
    (inp : NoiseHandshakeInputs) (valid : NoiseHandshakeValid dhSpec inp) :
    CoupledOutcome pair dhSpec inp := by
  refine
    ⟨wg_conforms pair.initPeer pair.prefixI, wg_conforms pair.respPeer pair.prefixR,
      wg_conforms_send4_bound pair.initPeer pair.prefixI,
      wg_conforms_send4_bound pair.respPeer pair.prefixR,
      wg_routes_conforms pair.initPeer pair.prefixI, wg_routes_conforms pair.respPeer pair.prefixR,
      ?_⟩
  obtain ⟨kSend, kRecv, hrt⟩ := noise_ikpsk2_roundtrip dhSpec inp valid
  refine
    ⟨kSend, kRecv, hrt, fun c pt cnt hc => ?_, fun c ct recvTag pt cnt hc hopen => ?_,
      fun c ct recvTag pt cnt hc hopen => ?_⟩
  · have hlen : c.length = 32 := by
      rw [hc]
      exact hrt.kSendLen
    exact Rfc8439.aeadOpen_aeadSeal c (wgNonceSpec cnt) [] pt hlen (length_wgNonceSpec cnt)
  · exact ((Rfc8439.aeadOpen_some_iff c (wgNonceSpec cnt) [] ct recvTag pt).mp hopen).1
  · exact ((Rfc8439.aeadOpen_some_iff c (wgNonceSpec cnt) [] ct recvTag pt).mp hopen).2

end Millipede.Examples.Wg
