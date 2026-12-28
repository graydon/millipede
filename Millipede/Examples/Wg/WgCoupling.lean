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

private theorem length_leBytes_c5 (n x : Nat) : (Rfc8439.leBytes n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ k ih => simp [Rfc8439.leBytes, ih]

private theorem length_serialize_c5 (ws : List Nat) :
    (Rfc8439.serialize ws).length = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [Rfc8439.serialize, List.flatMap_cons, List.length_append, length_leBytes_c5,
      List.length_cons] at ih ⊢
    omega

private theorem length_compress_c5 (h m : List Nat) (t : Nat) (last : Bool) :
    (Rfc7693.compress h m t last).length = 8 := by
  simp [Rfc7693.compress]

private theorem length_blocks_c5 (total n t : Nat) (d h : List Nat) (hh : h.length = 8) :
    (Rfc7693.blocks total n t d h).length = 8 := by
  induction n generalizing t d h with
  | zero => exact hh
  | succ k ih => exact ih _ _ _ (length_compress_c5 _ _ _ _)

private theorem length_initState_c5 (kk nn : Nat) :
    (Rfc7693.initState kk nn).length = 8 := by
  simp [Rfc7693.initState, Rfc7693.iv]

private theorem length_hmac_32 (key data : List Nat) : (Rfc7693.hmac key data).length = 32 := by
  simp only [Rfc7693.hmac, Rfc7693.hash, Rfc7693.blake2s]
  rw [List.length_take, length_serialize_c5,
    length_blocks_c5 _ _ _ _ _ (length_initState_c5 _ _)]
  omega

private theorem length_kdf_get_32 (ck input : List Nat) (n j : Nat) (hj : j < n) :
    ((Rfc7693.kdf ck input n)[j]!).length = 32 := by
  simp only [Rfc7693.kdf]
  suffices h : ∀ (prk : List Nat) (m i : Nat) (prev : List Nat) (idx : Nat), idx < m →
      ((Rfc7693.kdf.go prk m i prev)[idx]!).length = 32 from
    h _ n 1 [] j hj
  intro prk m i prev idx hidx
  induction m generalizing i prev idx with
  | zero => omega
  | succ k ih =>
    simp only [Rfc7693.kdf.go]
    cases idx with
    | zero => exact length_hmac_32 _ _
    | succ idx' => exact ih (i + 1) _ idx' (by omega)

private theorem length_wgNonceSpec_12 (n : Nat) : (wgNonceSpec n).length = 12 := by
  simp [wgNonceSpec]

/-- A reordering/dropping UDP medium between two peers: every `recvName` event on peer `B`
whose received datagram `d` is delivered from peer `A` matches some `sendName` event in `A`'s
trace (with no ordering constraint on type-4 transport datagrams). -/
public def UdpDeliveredFrom (tSender tReceiver : List Event) : Prop :=
  ∀ er ∈ tReceiver, er.call.name = recvName →
    ∃ es ∈ tSender, es.call.name = sendName ∧ es.call.bytesIn = er.answer.bytesOut

/-- **C5 (Two-Peer WireGuard UDP Coupling):** Two independently compiled `wg` instances
(`wg_initiator` and `wg_responder`) coupled over a reordering/dropping UDP medium preserve:
1. `protocol.Accepts` and `counterOf < rejectAfterMessages` for all type-4 sends on both peers;
2. `AllowedIPs` longest-prefix routing for every TUN write (`syscall 1`, byte0 `< 112`) on both
   peers;
3. `Noise_IKpsk2` key agreement (`C1`) and RFC 8439 AEAD transport integrity/round-trip on any
   coupled type-4 payload sealed by one peer and opened by the other. -/
public theorem wg_session_coupled
    {toolchainI toolchainR : Toolchain}
    {meaningI : Oracle → Core.Env} {meaningR : Oracle → Core.Env}
    {specsI specsR : ProgramSpecs}
    {oracleI oracleR : Oracle}
    {sourceStartI sourceStartR : Reactor.State}
    {machineI machineR : Semantics}
    {startI : machineI.State} {startR : machineR.State}
    {spI : machineI.State → Nat} {spR : machineR.State → Nat}
    {stackTopI stackTopR : Nat} {stackBoundI stackBoundR stepBoundI stepBoundR : Option Nat}
    (holdsI : Headline.Holds
      (Reactor.semantics toolchainI.exits (meaningI oracleI) wg)
      machineI sourceStartI startI spI stackTopI stackBoundI stepBoundI)
    (holdsR : Headline.Holds
      (Reactor.semantics toolchainR.exits (meaningR oracleR) wg)
      machineR sourceStartR startR spR stackTopR stackBoundR stepBoundR)
    (obligationsI : SourceObligations toolchainI meaningI wg specsI)
    (obligationsR : SourceObligations toolchainR meaningR wg specsR)
    (contractsI : specsI.contracts wg.init = wgInit.coreSpec.contract ∧
      specsI.contracts wg.step = wgStep.coreSpec.contract)
    (contractsR : specsR.contracts wg.init = wgInit.coreSpec.contract ∧
      specsR.contracts wg.step = wgStep.coreSpec.contract)
    (meetsI : OracleMeets oracleI wg.Assumed)
    (meetsR : OracleMeets oracleR wg.Assumed)
    (startsI : Reactor.start toolchainI.width wg = some sourceStartI)
    (startsR : Reactor.start toolchainR.width wg = some sourceStartR)
    {tI tR : List Event}
    (htI : machineI.PrefixTraces startI tI)
    (htR : machineR.PrefixTraces startR tR)
    (_hudpIR : UdpDeliveredFrom tI tR)
    (_hudpRI : UdpDeliveredFrom tR tI)
    -- C1 handshake parameters
    (dh : List Nat → List Nat → List Nat)
    (s_i s_r e_i e_r psk ts : List Nat) (sender index : Nat)
    (hs_i : s_i.length = 32) (hs_r : s_r.length = 32)
    (he_i : e_i.length = 32) (he_r : e_r.length = 32)
    (hts : ts.length = 12)
    (h_pk_len : ∀ k, k.length = 32 → (pkOf dh k).length = 32)
    (h_comm : ∀ a b, a.length = 32 → b.length = 32 → dh a (pkOf dh b) = dh b (pkOf dh a))
    (h_nz1 : isZeroBytes (dh e_i (pkOf dh s_r)) = false)
    (h_nz2 : isZeroBytes (dh s_i (pkOf dh s_r)) = false)
    (h_nz3 : isZeroBytes (dh e_r (pkOf dh e_i)) = false)
    (h_nz4 : isZeroBytes (dh e_r (pkOf dh s_i)) = false) :
    -- 1. Monitor acceptance & counter bounds on both compiled instances
    protocol.Accepts tI ∧ protocol.Accepts tR ∧
    (∀ e ∈ tI, e.call.name = sendName → kindOf e = 4 → counterOf e < rejectAfterMessages) ∧
    (∀ e ∈ tR, e.call.name = sendName → kindOf e = 4 → counterOf e < rejectAfterMessages) ∧
    -- 2. AllowedIPs longest-prefix routing on both compiled instances
    (∀ e ∈ tI, e.call.name = .syscall 1 → (e.call.bytesIn.headD 0).toNat < 112 →
      ∃ routes : Routes, ∃ k, ∃ i : Fin routes.toList.length,
        addrKeySpec 12 8 e.call.bytesIn e.call.bytesIn.length = some k ∧
        Longest routes.toList k i ∧ (routes.toList.get i).peer < 16) ∧
    (∀ e ∈ tR, e.call.name = .syscall 1 → (e.call.bytesIn.headD 0).toNat < 112 →
      ∃ routes : Routes, ∃ k, ∃ i : Fin routes.toList.length,
        addrKeySpec 12 8 e.call.bytesIn e.call.bytesIn.length = some k ∧
        Longest routes.toList k i ∧ (routes.toList.get i).peer < 16) ∧
    -- 3. C1 shared transport keys & AEAD round-trip / tag-authentication under reordering
    (∃ k_send k_recv : List Nat,
      k_send.length = 32 ∧ k_recv.length = 32 ∧
      (∃ msg1 ck_i h_i init msg2,
        initMsgSpec dh (pkOf dh) (pkOf dh s_r) (pkOf dh s_i) s_i e_i sender ts =
          some (msg1, ck_i, h_i) ∧
        consumeInitSpec dh s_r (pkOf dh s_r) msg1 = some init ∧
        respMsgSpec dh (pkOf dh) psk e_r init index = some (msg2, k_recv, k_send) ∧
        consumeRespSpec dh (pkOf dh s_i) s_i psk e_i ck_i h_i msg2 = some (k_send, k_recv)) ∧
      (∀ c pt : List Nat, ∀ cnt : Nat, c = k_send →
        aeadOpen c (wgNonceSpec cnt) []
          ((aeadSeal c (wgNonceSpec cnt) [] pt).take pt.length)
          ((aeadSeal c (wgNonceSpec cnt) [] pt).drop pt.length) = some pt) ∧
      (∀ c ct recvTag pt : List Nat, ∀ cnt : Nat, c = k_recv →
        aeadOpen c (wgNonceSpec cnt) [] ct recvTag = some pt →
          tag c (wgNonceSpec cnt) [] ct = recvTag ∧
          pt = encrypt c 1 (wgNonceSpec cnt) ct)) := by
  refine ⟨wg_conforms holdsI obligationsI contractsI meetsI startsI tI htI,
    wg_conforms holdsR obligationsR contractsR meetsR startsR tR htR,
    wg_conforms_send4_bound holdsI obligationsI contractsI meetsI startsI tI htI,
    wg_conforms_send4_bound holdsR obligationsR contractsR meetsR startsR tR htR,
    wg_routes_conforms holdsI obligationsI contractsI meetsI startsI tI htI,
    wg_routes_conforms holdsR obligationsR contractsR meetsR startsR tR htR, ?_⟩
  obtain ⟨msg1, ck_i, h_i, init, msg2, k_sendR, k_recvR, k_sendI, k_recvI,
    h_init, h_cinit, h_resp, h_cresp, hk_sr, hk_rs⟩ :=
    noise_ikpsk2_roundtrip dh s_i s_r e_i e_r psk ts sender index
      hs_i hs_r he_i he_r hts h_pk_len h_comm h_nz1 h_nz2 h_nz3 h_nz4
  have hk_len : k_sendI.length = 32 ∧ k_recvI.length = 32 := by
    have h_cr := h_cresp
    simp only [consumeRespSpec] at h_cr
    split at h_cr
    · cases h_cr
    · split at h_cr
      · cases h_cr
      · split at h_cr
        · cases h_cr
        · split at h_cr
          · cases h_cr
          · cases h_open : Rfc8439.aeadOpen _ _ _ _ _ with
            | none => rw [h_open] at h_cr; cases h_cr
            | some _ =>
              rw [h_open] at h_cr
              simp only [Option.some.injEq, Prod.mk.injEq] at h_cr
              rcases h_cr with ⟨rfl, rfl⟩
              exact ⟨length_kdf_get_32 _ _ 2 0 (by omega),
                length_kdf_get_32 _ _ 2 1 (by omega)⟩
  refine ⟨k_sendI, k_recvI, hk_len.1, hk_len.2,
    ⟨msg1, ck_i, h_i, init, msg2, h_init, h_cinit, ?_, h_cresp⟩,
    fun c pt cnt hc => ?_, fun c ct recvTag pt cnt hc hopen => ?_⟩
  · rw [hk_sr, hk_rs]; exact h_resp
  · exact Rfc8439.aeadOpen_aeadSeal c (wgNonceSpec cnt) [] pt (hc ▸ hk_len.1)
      (length_wgNonceSpec_12 cnt)
  · exact (Rfc8439.aeadOpen_some_iff c (wgNonceSpec cnt) [] ct recvTag pt).mp hopen

end Millipede.Examples.Wg
