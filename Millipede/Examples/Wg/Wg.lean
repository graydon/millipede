module

public import Millipede.Examples.Wg.WgTable
public import Millipede.Examples.Wg.WgSetup
public import Millipede.Link.Traces

/-!
# A WireGuard endpoint over UDP

`wg IFNAME CONFIG` is a WireGuard endpoint for up to 16 peers, a tunnel endpoint that runs until
it is killed or its device is closed. `CONFIG` is a configuration in the format of `wg setconf`,
which `Examples/Wg/WgConfig.lean` describes, and the device is the TUN interface `IFNAME`, or the
inherited descriptor that the configuration names for tests. `wg` sends its first initiation to
each peer with an endpoint as it starts, and answers the initiation of any peer of the
configuration, taking the address it came from as that peer's endpoint. Each IPv4 or IPv6 packet
read from the device is sealed in a transport message of the current session of the peer whose
`AllowedIPs` hold its destination with the longest prefix, and sent to that peer's endpoint; each
transport message received whose counter is fresh and whose tag holds has its packet written to
the device, when the routing table gives its source to the peer that sent it; an empty one is a
keepalive. The datagrams themselves travel over IPv4 only.

The sessions follow the limits of the WireGuard paper. A session that has sent
`rekeyAfterMessages` messages or is `rekeyAfterTime` old starts a new handshake, and its keys
are used no more once it has sent `rejectAfterMessages` messages or is 180 seconds old. An
initiation is sent again, with new keys, after `rekeyTimeout` and a random delay of up to 255
milliseconds, until `rekeyAttemptTime` has passed, and a packet that no session can carry starts
a new attempt and is kept, the latest one only, until a session can carry it. An empty message
answers a received one after `keepaliveTimeout` with nothing sent, and `PersistentKeepalive`
sends one at its interval. The previous session's messages are still
received after a new session starts. A session that `wg` answered an initiation for becomes
current only when its first transport message arrives, so `wg` sends nothing in it before. When
the two peers' initiations cross, `wg` answers the peer's and still takes the response to its own,
but does not send its own again, as boringtun does. `wg` writes `session PP i N` or
`session PP r N` to standard output as the `N`th session of the peer in slot `PP` starts, as its
initiator or its responder, and exits with 2 when the configuration cannot be read, with 1 when a
system call fails, and with 0 when the device is closed.

`wgInit` sets the peers up with `Examples/Wg/WgSetup.lean` and sends the first initiations. Each
`wgStep` waits with `poll` until the socket or the device is readable or the next timer of a peer
is due, reads the clock, takes up to 32 datagrams from the socket and 32 packets from the device,
each with one system call on a non-blocking descriptor, and runs every peer's timers, with the
functions of `Examples/Wg/WgTable.lean` on the table of peers. A cookie reply to an initiation is
taken, and gives the next initiations their second MAC, but `wg` sends none itself.

The contracts of `wgInit` and `wgStep` say that the monitor `protocol` of `Examples/Wg/WgProto.lean`
runs over the events of each call from the state that `phaseOf` reads from the root before it to
the state it reads after it, whatever the network sends, and `wg_conforms` carries this to every
prefix of the compiled program's trace: a session as initiator starts only after an initiation
and a datagram of a response's type after it, and one as responder only after a response sent and
a datagram of a transport message's type after it, each at most once for each handshake message
sent, and the counters of the transport messages of one session strictly increase from 0 and stay
below `rejectAfterMessages`, so no nonce repeats under a session's keys. The program runs on
x86-64 only, because the primitives it calls are compiled for no other target.
-/

set_option experimental.vcgen true
set_option mp.constantTime true

namespace Millipede.Examples.Wg

open Millipede Millipede.Lib Millipede.Lib.Sys Millipede.Lib.Args

/-- The state of the monitor, which the root holds. -/
@[expose] public def phaseOf (r : WgRoot) : Phase := view r.iface r.rx r.peers

/-- The state with nothing received, no datagram and peers that have done nothing is the
monitor's start. -/
theorem view_start {iface : Iface} {rx : Rx} {peers : Vector Peer 16} (count : iface.recvs = 0)
    (first : rx.datagram[0] = 0) (idle : ∀ j (h : j < 16), peers[j].mon.phase = .idle) :
    view iface rx peers = protocol.start := by
  simp only [view, ctxOf, count, first, start_eq, Phase.mk.injEq]
  refine ⟨?_, rfl⟩
  funext j
  split
  · exact idle j ‹_›
  · rfl

/-- The first byte of a buffer is the head of its bytes. -/
theorem getElem_zero_eq_2048 (v : Vector UInt8 2048) : v[0] = v.toList.headD 0 :=
  getElem_zero_eq v (by decide)

/-- Bytes laid over a buffer whose first byte is 0 begin with the first of them, or with 0 when
there are none. -/
theorem headD_layBytes {l out : List UInt8} (zero : l.headD 0 = 0) (full : l ≠ []) :
    (Core.layBytes l out).headD 0 = out.headD 0 := by
  cases l with
  | nil => exact absurd rfl full
  | cons a l => cases out <;> simp_all [Core.layBytes]

-- Receive a datagram on `fd` into `d` and its sender's address into `src`: its length, or a
-- negated error number, such as when none is waiting. The first byte of `d` is the
-- datagram's, or 0 when it is empty.
set_option mp.autoProve false in
mp def receive (fd : UInt64) (d : &mut Arr UInt8 2048) (src : &mut Arr UInt8 16)
    ensures ∃ e, events = [e] ∧ e.call.name = recvName ∧
      d'[0] = e.answer.bytesOut.headD 0 : Int64 := do
  d[0] := 0
  return socketRecvFrom fd (&mut d[0...<2048]) (&mut src[0...<16])

mp prove receive by
  intro ctx meets world
  have h_recv := socketRecvFrom.triple ctx
  mp_vcgen [h_recv]
  all_goals try clear h_recv meets
  all_goals
    first
    | done
    | exact True.intro
    | omega
    | ((try simp only [receive.Post, sizeMax] at *)
       (try mp_split_hyps)
       first | done | exact True.intro | omega |
         grind [getElem_zero_eq_2048, headD_layBytes])

/-- The protocol counts a datagram received and keeps its first byte. -/
theorem protocol_run_recv {g : Phase} {e : Event} (name : e.call.name = recvName) :
    protocol.run g [e] = some { g with ctx := ⟨g.ctx.recvs + 1, lastOf e⟩ } := by
  simp [protocol, name, sendName, recvName]

/-- The count of datagrams received, below its largest value, counts one more. -/
theorem toNat_succ {x : UInt64} (h : ¬ x = 0xFFFFFFFFFFFFFFFF) : (x + 1).toNat = x.toNat + 1 := by
  have : x.toNat ≠ 0xFFFFFFFFFFFFFFFF := fun e => h (UInt64.toNat_inj.mp (by simp [e]))
  have := x.toNat_lt
  simp [UInt64.toNat_add]; omega

/-- Waiting with `poll` is quiet. -/
theorem quiet_poll {e : Event} (h : e.call.name = .cfn "mp_poll") : Quiet e :=
  quiet_of_name (by simp [h]) (by simp [h]) (by simp [h])

-- Wait until the socket or the device is readable, or `wait` milliseconds pass, with the records
-- of `poll` in `fds`.
set_option mp.autoProve false in
mp def pollBoth (iface : &Iface) (fds : &mut Arr UInt8 16) (wait : UInt64)
    ensures Trace.Always Quiet events ∧ Trace.Always NoTunWrite events : Unit := do
  fds := #v[lowByte iface.udp, lowByte (iface.udp >>> 8), lowByte (iface.udp >>> 16),
    lowByte (iface.udp >>> 24), 1, 0, 0, 0, lowByte iface.dev, lowByte (iface.dev >>> 8),
    lowByte (iface.dev >>> 16), lowByte (iface.dev >>> 24), 1, 0, 0, 0]
  let _ := fdPoll (&mut fds[0...<16]) wait

mp prove pollBoth by
  intro ctx meets world
  have h_poll := fdPoll.triple ctx
  mp_vcgen [h_poll]
  all_goals try clear h_poll meets
  all_goals
    first
    | done
    | exact True.intro
    | omega
    | ((try simp only [pollBoth.Pre, pollBoth.Post, sizeMax] at *)
       (try mp_split_hyps)
       first | done | exact True.intro | omega |
         grind [NoTunWrite, noTunWrite_of_ne, Trace.always_cons, Trace.always_nil, quiet_poll])

private theorem eq_append_trans {α : Type} {a b c x y : List α}
    (h2 : c = b ++ y) (h1 : b = a ++ x) : c = a ++ (x ++ y) := by
  rw [h2, h1, List.append_assoc]

-- Receive the next datagram into `rx` and count it: its length, or a negative number when none
-- was waiting or every count is used.
set_option mp.autoProve false in
mp def receiveNext (iface : &mut Iface) (rx : &mut Rx)
    ensures iface'.routes = iface.routes ∧ (∀ e ∈ events, NoTunWrite e) ∧
      ∀ peers, protocol.run (view iface rx peers) events = some (view iface' rx' peers) :
    Int64 := do
  if iface.recvs == 0xFFFFFFFFFFFFFFFF then
    return -1
  let n := receive iface.udp (&mut rx.datagram) (&mut rx.src)
  iface.recvs := iface.recvs + 1
  return n

mp prove receiveNext by
  intro ctx meets world
  have h_recv := fun fd d src w =>
    Millipede.Effect.call_triple
      (meets "_private.Millipede.Examples.Wg.Wg.0.Millipede.Examples.Wg.receive" receive.coreSpec
        (by simp [receiveNext.specs]))
      (by intro _ _ h
          simp only [Prod.mk.injEq, List.cons.injEq, and_true, Millipede.Data.toVal_inj] at h
          simp [Prod.ext_iff, h])
      (fd, d, src) w
  dsimp only at h_recv
  mp_vcgen [h_recv]
  all_goals try clear h_recv meets
  all_goals
    first
    | done
    | exact True.intro
    | omega
    | (refine ⟨[], (List.append_nil world).symm, rfl, ?_, fun _ => rfl⟩
       intro _ h; cases h)
    | (mp_admitted_args
       (try simp (disch := mp_admits_disch) only [↓ Millipede.Data.admits_of_fits,
         Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList, Millipede.Core.Ty.admitsPassed,
         Bool.and_eq_true, receiveNext.sig, receive.sig] at *)
       (try simp only [receiveNext.Pre, receiveNext.Post, receive.Pre, receive.Post] at *)
       (try mp_split_hyps)
       (try simp only [and_true, true_and])
       first | done | exact True.intro | exact PUnit.unit | omega |
         (refine ⟨_, ‹_ = world ++ _›, ?_, ?_⟩
          · intro _ h
            simp only [‹_ = [_]›, List.mem_singleton] at h
            subst h
            exact noTunWrite_of_ne (by simp_all)
          · intro peers
            grind [protocol_run_recv, toNat_succ, view, ctxOf, lastOf]) |
         (exfalso; grind))

private theorem protocol_run_append {s₁ s₂ s₃ : Phase} {e₁ e₂ : List Event}
    (h₁ : protocol.run s₁ e₁ = some s₂) (h₂ : protocol.run s₂ e₂ = some s₃) :
    protocol.run s₁ (e₁ ++ e₂) = some s₃ := by
  simp [Trace.Monitor.run_append, h₁, h₂]

private theorem cast_sizeMax : ((2 ^ 32 - 1 : Nat) : Int) = 4294967295 := rfl

-- Receive one datagram and take it: false when none was waiting.
set_option mp.autoProve false in
mp def netOnce (iface : &mut Iface) (rx : &mut Rx) (peers : &mut Arr Peer 16)
    (peerKeys : &mut Arr PeerKeys 16) (bufs : &mut Bufs)
    requires AllInv peers
    ensures iface'.routes = iface.routes ∧ AllInv peers' ∧
      protocol.run (view iface rx peers) events = some (view iface' rx' peers') ∧
      (∀ e ∈ events, TunEvent iface.routes e) ∧ AllStampMono peers peers' : Bool := do
  let n := receiveNext (&mut iface) (&mut rx)
  if n < 0 || n > 2048 then
    return false
  takeDatagram (&mut iface) (&rx) (&mut peers) (&mut peerKeys) (&mut bufs) n.toUsize
  return true

mp prove netOnce by
  intro ctx meets world
  have h_rn := fun iface rx w =>
    Millipede.Effect.call_triple
      (meets "_private.Millipede.Examples.Wg.Wg.0.Millipede.Examples.Wg.receiveNext"
        receiveNext.coreSpec (by simp [netOnce.specs]))
      (by intro _ _ h
          simp only [Prod.mk.injEq, List.cons.injEq, and_true, Millipede.Data.toVal_inj] at h
          simp [Prod.ext_iff, h])
      (iface, rx) w
  have h_td := fun iface rx peers peerKeys bufs n w =>
    Millipede.Effect.call_triple
      (meets "Millipede.Examples.Wg.takeDatagram" takeDatagram.coreSpec (by simp [netOnce.specs]))
      (by intro _ _ h
          simp only [Prod.mk.injEq, List.cons.injEq, and_true, Millipede.Data.toVal_inj] at h
          simp [Prod.ext_iff, h])
      (iface, rx, peers, peerKeys, bufs, n) w
  dsimp only at h_rn h_td
  mp_vcgen [h_rn, h_td]
  all_goals try clear h_rn h_td meets
  all_goals
    first
    | done
    | exact True.intro
    | omega
    | ((try mp_split_hyps)
       (try simp only [netOnce.Pre, netOnce.Post, receiveNext.Pre, receiveNext.Post,
         takeDatagram.Pre, takeDatagram.Post, sizeMax] at *)
       (try mp_split_hyps)
       first | done | exact True.intro | omega |
         (mp_admitted_args
          have := Millipede.Effect.pow_bits_ge ctx.width
          (try simp (disch := mp_admits_disch) only [↓ Millipede.Data.admits_of_fits,
            Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList,
            Millipede.Core.Ty.admitsPassed, Millipede.Core.Ty.admits, Millipede.Core.Scalar.size,
            Bool.and_eq_true, Millipede.Data.toVal_usize, netOnce.sig, receiveNext.sig,
            takeDatagram.sig] at *)
          (try simp only [and_true, true_and])
          (try repeat' apply And.intro)
          all_goals
            first | done | exact True.intro | exact PUnit.unit | omega | rfl |
              (change _ ≤ _; grind) | (change _ < _; grind) |
              (have _h_lt : _ < 2 ^ ctx.width.bits := Nat.lt_of_lt_of_le (by omega)
                ‹2 ^ 32 ≤ 2 ^ ctx.width.bits›; simp [_h_lt]) |
              assumption |
              (constructor
               refine ⟨?_, ?_⟩
               · first | exact ‹_ = world ++ _› | (apply eq_append_trans <;> assumption)
               · repeat' apply And.intro
                 all_goals
                   first
                   | assumption
                   | exact allStampMono_refl _
                   | (change _ = _; grind [Wg.Iface])
                   | (exact ‹∀ p, protocol.run _ _ = some _› peers)
                   | (exact protocol_run_append (‹∀ p, protocol.run _ _ = some _› peers)
                        ‹protocol.run _ _ = some _›)
                   | (intro e he; exact tunEvent_of_noTunWrite (‹∀ e ∈ _, NoTunWrite e› e he))
                   | (intro e he; rcases List.mem_append.mp he with he1 | he2
                      · exact tunEvent_of_noTunWrite (‹∀ e ∈ _, NoTunWrite e› e he1)
                      · have h_r : _ = iface.routes := ‹_ = iface.routes›
                        rw [← h_r]; exact ‹∀ e ∈ _, TunEvent _ e› e he2)) |
              (grind)))

-- Read one packet from the device and send it to the peer the routing table gives its destination
-- to, or ask that peer for a handshake when no session can carry it: false when none was waiting.
set_option mp.autoProve false in
mp def devOnce (iface : &Iface) (rx : &Rx) (peers : &mut Arr Peer 16)
    (peerKeys : &Arr PeerKeys 16) (bufs : &mut Bufs)
    requires AllInv peers
    ensures AllInv peers' ∧
      protocol.run (view iface rx peers) events = some (view iface rx peers') ∧
      (∀ e ∈ events, NoTunWrite e) ∧ AllStampMono peers peers' : Bool := do
  let r := readDev iface.dev (&mut bufs.pkt)
  if r < 0 || r > 2048 then
    return false
  let n := r.toUsize
  if n == 0 || n > 2000 then
    return true
  let mut k : Key := ⟨false, 0, 0⟩
  if !dstKey (&bufs.pkt) n (&mut k) then
    return true
  let slot := lookup (&iface.routes) (&k)
  if slot ≥ 16 then
    return true
  sendFor (&iface) (&rx) (&mut peers) (&peerKeys) slot.toUsize (&mut bufs) n
  return true

mp prove devOnce by
  intro ctx meets world
  have h_rd := fun fd pkt w =>
    Millipede.Effect.call_triple
      (meets "Millipede.Examples.Wg.readDev" readDev.coreSpec (by simp [devOnce.specs]))
      (by intro _ _ h
          simp only [Prod.mk.injEq, List.cons.injEq, and_true, Millipede.Data.toVal_inj] at h
          simp [Prod.ext_iff, h])
      (fd, pkt) w
  have h_sf := fun iface rx peers peerKeys k bufs len w =>
    Millipede.Effect.call_triple
      (meets "Millipede.Examples.Wg.sendFor" sendFor.coreSpec (by simp [devOnce.specs]))
      (by intro _ _ h
          simp only [Prod.mk.injEq, List.cons.injEq, and_true, Millipede.Data.toVal_inj] at h
          simp [Prod.ext_iff, h])
      (iface, rx, peers, peerKeys, k, bufs, len) w
  dsimp only at h_rd h_sf
  mp_vcgen [h_rd, h_sf]
  all_goals try clear h_rd h_sf meets
  all_goals
    first
    | done
    | exact True.intro
    | omega
    | ((try mp_split_hyps)
       (try simp only [devOnce.Pre, devOnce.Post, readDev.Pre, readDev.Post, dstKey.Pre,
         sendFor.Pre, sendFor.Post, sizeMax] at *)
       (try mp_split_hyps)
       first | done | exact True.intro | omega |
         (mp_admitted_args
          have := Millipede.Effect.pow_bits_ge ctx.width
          (try simp (disch := mp_admits_disch) only [↓ Millipede.Data.admits_of_fits,
            Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList,
            Millipede.Core.Ty.admitsPassed, Millipede.Core.Ty.admits, Millipede.Core.Scalar.size,
            Bool.and_eq_true, Millipede.Data.toVal_usize, devOnce.sig, readDev.sig,
            sendFor.sig] at *)
          (try simp only [and_true, true_and])
          (try repeat' apply And.intro)
          all_goals
            first | done | exact True.intro | exact PUnit.unit | omega | rfl | (dsimp only; omega) |
              (exact Nat.succ_le_of_lt (by omega)) |
              (have _h_lt : _ < 2 ^ ctx.width.bits := Nat.lt_of_lt_of_le (by omega)
                ‹2 ^ 32 ≤ 2 ^ ctx.width.bits›; simp [_h_lt]) |
              assumption |
              (constructor
               refine ⟨?_, ?_⟩
               · first | exact ‹_ = world ++ _› | (apply eq_append_trans <;> assumption)
               · repeat' apply And.intro
                 all_goals
                   first
                   | assumption
                   | exact allStampMono_refl _
                   | (exact protocol_run_quiet ‹Trace.Always Quiet _›)
                   | (rw [Trace.Monitor.run_append, protocol_run_quiet ‹Trace.Always Quiet _›]
                      exact ‹protocol.run _ _ = some _›)
                   | (intro e he; exact ‹Trace.Always NoTunWrite _› e he)
                   | (intro e he; rcases List.mem_append.mp he with he1 | he2
                      · exact ‹Trace.Always NoTunWrite _› e he1
                      · exact ‹∀ e ∈ _, NoTunWrite e› e he2)) |
              (grind)))

-- Take up to 32 datagrams from the socket when `poll` found it readable.
set_option mp.autoProve false in
mp def drainNet (iface : &mut Iface) (rx : &mut Rx) (peers : &mut Arr Peer 16)
    (peerKeys : &mut Arr PeerKeys 16) (bufs : &mut Bufs)
    requires AllInv peers
    ensures iface'.routes = iface.routes ∧ AllInv peers' ∧
      protocol.run (view iface rx peers) events = some (view iface' rx' peers') ∧
      (∀ e ∈ events, TunEvent iface.routes e) ∧ AllStampMono peers peers' : Unit := do
  let mut more := bufs.fds[6] != 0 || bufs.fds[7] != 0
  for _ in 0...<32 invariant _ _ => iface'.routes = iface.routes ∧ AllInv peers' ∧
      protocol.run (view iface rx peers) events = some (view iface' rx' peers') ∧
      (∀ e ∈ events, TunEvent iface.routes e) ∧ AllStampMono peers peers' do
    if more then
      more := netOnce (&mut iface) (&mut rx) (&mut peers) (&mut peerKeys) (&mut bufs)

mp prove drainNet by
  intro ctx meets world
  have h_net := fun iface rx peers peerKeys bufs w =>
    Millipede.Effect.call_triple
      (meets "_private.Millipede.Examples.Wg.Wg.0.Millipede.Examples.Wg.netOnce" netOnce.coreSpec
        (by simp [drainNet.specs]))
      (by intro _ _ h
          simp only [Prod.mk.injEq, List.cons.injEq, and_true, Millipede.Data.toVal_inj] at h
          simp [Prod.ext_iff, h])
      (iface, rx, peers, peerKeys, bufs) w
  dsimp only at h_net
  mp_vcgen [h_net]
  all_goals try clear h_net meets
  all_goals
    first
    | done
    | exact True.intro
    | omega
    | ((try mp_split_hyps)
       (try simp only [drainNet.Pre, drainNet.Post, netOnce.Pre, netOnce.Post, true_and] at *)
       (try mp_split_hyps)
       (try simp only [and_true])
       first | done | exact True.intro | omega |
         (refine ⟨⟨by assumption, allStampMono_refl _⟩, [], (List.append_nil world).symm,
            Trace.Monitor.run_nil _ _, ?_⟩
          intro _ h; cases h) |
         (refine ⟨[], (List.append_nil world).symm, rfl, by assumption, Trace.Monitor.run_nil _ _,
            ?_, allStampMono_refl _⟩
          intro _ h; cases h) |
         (refine ⟨_, ‹_ = world ++ _›, ‹_ = iface.routes›, ?_, ?_,
            ‹∀ e ∈ _, TunEvent _ e›, ‹AllStampMono _ _›⟩
          · assumption
          · rw [List.append_nil]
            exact ‹protocol.run _ _ = some _›) |
         (mp_admitted_args
          (try simp (disch := mp_admits_disch) only [↓ Millipede.Data.admits_of_fits,
            Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList,
            Millipede.Core.Ty.admitsPassed, Bool.and_eq_true, drainNet.sig, netOnce.sig] at *)
          (try simp only [and_true])
          (try repeat' apply And.intro)
          all_goals
            first | done | exact True.intro | omega | assumption |
              exact allStampMono_refl _ |
              (exact allStampMono_trans ‹AllStampMono peers _› ‹AllStampMono _ _›) |
              (exfalso; simp only [sizeMax_eq] at *; omega; done) |
              (change _ = _; grind) |
              (constructor
               refine ⟨?_, ?_⟩
               · first | exact (List.append_nil world).symm | assumption |
                   (apply eq_append_trans <;> assumption)
               · repeat' apply And.intro
                 all_goals
                   first
                   | assumption
                   | exact allStampMono_refl _
                   | exact allStampMono_trans ‹AllStampMono peers _› ‹AllStampMono _ _›
                   | exact protocol_run_append ‹protocol.run _ _ = some _› ‹protocol.run _ _ = some _›
                   | (rw [List.append_nil]; exact ‹protocol.run _ _ = some _›)
                   | exact Trace.Monitor.run_nil _ _
                   | (intro _ h; cases h)
                   | (intro e he; rcases List.mem_append.mp he with he1 | he2
                      · exact ‹∀ e ∈ _, TunEvent iface.routes e› e he1
                      · have h_r : _ = iface.routes := ‹_ = iface.routes›
                        rw [← h_r]; exact ‹∀ e ∈ _, TunEvent _ e› e he2)
                   | (change _ = _; grind [Wg.Iface]))))

-- Take up to 32 packets from the device when `poll` found it readable.
set_option mp.autoProve false in
mp def drainDev (iface : &Iface) (rx : &Rx) (peers : &mut Arr Peer 16)
    (peerKeys : &Arr PeerKeys 16) (bufs : &mut Bufs)
    requires AllInv peers
    ensures AllInv peers' ∧
      protocol.run (view iface rx peers) events = some (view iface rx peers') ∧
      (∀ e ∈ events, NoTunWrite e) ∧ AllStampMono peers peers' : Unit := do
  let mut more := bufs.fds[14] != 0 || bufs.fds[15] != 0
  for _ in 0...<32 invariant _ _ => AllInv peers' ∧
      protocol.run (view iface rx peers) events = some (view iface rx peers') ∧
      (∀ e ∈ events, NoTunWrite e) ∧ AllStampMono peers peers' do
    if more then
      more := devOnce (&iface) (&rx) (&mut peers) (&peerKeys) (&mut bufs)

mp prove drainDev by
  intro ctx meets world
  have h_dev := fun iface rx peers peerKeys bufs w =>
    Millipede.Effect.call_triple
      (meets "_private.Millipede.Examples.Wg.Wg.0.Millipede.Examples.Wg.devOnce" devOnce.coreSpec
        (by simp [drainDev.specs]))
      (by intro _ _ h
          simp only [Prod.mk.injEq, List.cons.injEq, and_true, Millipede.Data.toVal_inj] at h
          simp [Prod.ext_iff, h])
      (iface, rx, peers, peerKeys, bufs) w
  dsimp only at h_dev
  mp_vcgen [h_dev]
  all_goals try clear h_dev meets
  all_goals
    first
    | done
    | exact True.intro
    | omega
    | ((try mp_split_hyps)
       (try simp only [drainDev.Pre, drainDev.Post, devOnce.Pre, devOnce.Post] at *)
       (try mp_split_hyps)
       first | done | exact True.intro | omega |
         (refine ⟨⟨by assumption, allStampMono_refl _⟩, [], (List.append_nil world).symm,
            Trace.Monitor.run_nil _ _, ?_⟩
          intro _ h; cases h) |
         (refine ⟨[], (List.append_nil world).symm, by assumption, Trace.Monitor.run_nil _ _,
            ?_, allStampMono_refl _⟩
          intro _ h; cases h) |
         (refine ⟨_, ‹_ = world ++ _›, ?_, ?_, ‹∀ e ∈ _, NoTunWrite e›,
            ‹AllStampMono _ _›⟩
          · assumption
          · rw [List.append_nil]
            exact ‹protocol.run _ _ = some _›) |
         (mp_admitted_args
          (try simp (disch := mp_admits_disch) only [↓ Millipede.Data.admits_of_fits,
            Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList,
            Millipede.Core.Ty.admitsPassed, Bool.and_eq_true, drainDev.sig, devOnce.sig] at *)
          (try repeat' apply And.intro)
          all_goals
            first | done | exact True.intro | omega | assumption |
              exact allStampMono_refl _ |
              (exact allStampMono_trans ‹AllStampMono peers _› ‹AllStampMono _ _›) |
              (exfalso; simp only [sizeMax_eq] at *; omega; done) |
              (change _ = _; grind) |
              (constructor
               refine ⟨?_, ?_⟩
               · first | exact (List.append_nil world).symm | assumption |
                   (apply eq_append_trans <;> assumption)
               · repeat' apply And.intro
                 all_goals
                   first
                   | assumption
                   | exact allStampMono_refl _
                   | exact allStampMono_trans ‹AllStampMono peers _› ‹AllStampMono _ _›
                   | exact protocol_run_append ‹protocol.run _ _ = some _› ‹protocol.run _ _ = some _›
                   | (rw [List.append_nil]; exact ‹protocol.run _ _ = some _›)
                   | exact Trace.Monitor.run_nil _ _
                   | (intro _ h; cases h)
                   | (intro e he; rcases List.mem_append.mp he with he1 | he2
                      · exact ‹∀ e ∈ _, NoTunWrite e› e he1
                      · exact ‹∀ e ∈ _, NoTunWrite e› e he2)
                   | (change _ = _; grind [Wg.Iface]))))

-- Run the timers of the peers of the configuration.
set_option mp.autoProve false in
mp def runTimers (iface : &Iface) (rx : &Rx) (peers : &mut Arr Peer 16)
    (peerKeys : &mut Arr PeerKeys 16) (bufs : &mut Bufs)
    requires AllInv peers
    ensures AllInv peers' ∧
      protocol.run (view iface rx peers) events = some (view iface rx peers') ∧
      (∀ e ∈ events, NoTunWrite e) ∧ AllStampMono peers peers' : Unit := do
  for k in 0...<16 invariant _ _ => AllInv peers' ∧
      protocol.run (view iface rx peers) events = some (view iface rx peers') ∧
      (∀ e ∈ events, NoTunWrite e) ∧ AllStampMono peers peers' do
    if k.toUInt64 < iface.peers then
      timersFor (&iface) (&rx) (&mut peers) (&mut peerKeys) k (&mut bufs)

mp prove runTimers by
  intro ctx meets world
  have h_tf := fun iface rx peers peerKeys k bufs w =>
    Millipede.Effect.call_triple
      (meets "Millipede.Examples.Wg.timersFor" timersFor.coreSpec (by simp [runTimers.specs]))
      (by intro _ _ h
          simp only [Prod.mk.injEq, List.cons.injEq, and_true, Millipede.Data.toVal_inj] at h
          simp [Prod.ext_iff, h])
      (iface, rx, peers, peerKeys, k, bufs) w
  dsimp only at h_tf
  mp_vcgen [h_tf]
  all_goals try clear h_tf meets
  all_goals
    first
    | done
    | exact True.intro
    | omega
    | ((try have := Range.bounds_of_split ‹_ = _ ++ _ :: _›)
       (try mp_split_hyps)
       (try simp only [runTimers.Pre, runTimers.Post, timersFor.Pre, timersFor.Post,
         Scalar.toNat_usize] at *)
       (try mp_split_hyps)
       first | done | exact True.intro | omega |
         (refine ⟨⟨by assumption, allStampMono_refl _⟩, [], (List.append_nil world).symm,
            Trace.Monitor.run_nil _ _, ?_⟩
          intro _ h; cases h) |
         (refine ⟨[], (List.append_nil world).symm, by assumption, Trace.Monitor.run_nil _ _,
            ?_, allStampMono_refl _⟩
          intro _ h; cases h) |
         (refine ⟨_, ‹_ = world ++ _›, ?_, ?_, ‹∀ e ∈ _, NoTunWrite e›,
            ‹AllStampMono _ _›⟩
          · assumption
          · rw [List.append_nil]
            exact ‹protocol.run _ _ = some _›) |
         (mp_admitted_args
          have := Millipede.Effect.pow_bits_ge ctx.width
          (try simp (disch := mp_admits_disch) only [↓ Millipede.Data.admits_of_fits,
            Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList,
            Millipede.Core.Ty.admitsPassed, Millipede.Core.Ty.admits, Millipede.Core.Scalar.size,
            Bool.and_eq_true, Millipede.Data.toVal_usize, runTimers.sig, timersFor.sig] at *)
          (try repeat' apply And.intro)
          all_goals
            first | done | exact True.intro | omega | assumption |
              exact allStampMono_refl _ |
              (exact allStampMono_trans ‹AllStampMono peers _› ‹AllStampMono _ _›) |
              (exfalso; simp only [sizeMax_eq] at *; omega; done) |
              (change _ = _; grind) |
              (constructor
               refine ⟨?_, ?_⟩
               · first | exact (List.append_nil world).symm | assumption |
                   (apply eq_append_trans <;> assumption)
               · repeat' apply And.intro
                 all_goals
                   first
                   | assumption
                   | exact allStampMono_refl _
                   | exact allStampMono_trans ‹AllStampMono peers _› ‹AllStampMono _ _›
                   | exact protocol_run_append ‹protocol.run _ _ = some _› ‹protocol.run _ _ = some _›
                   | (rw [List.append_nil]; exact ‹protocol.run _ _ = some _›)
                   | exact Trace.Monitor.run_nil _ _
                   | (intro _ h; cases h)
                   | (intro e he; rcases List.mem_append.mp he with he1 | he2
                      · exact ‹∀ e ∈ _, NoTunWrite e› e he1
                      · exact ‹∀ e ∈ _, NoTunWrite e› e he2)
                   | (change _ = _; grind [Wg.Iface]))))

-- Exit with 0 when `poll` reports in its record of the device that the device is closed.
set_option mp.autoProve false in
mp def exitIfClosed (fds : &Arr UInt8 16)
    ensures Trace.Always Quiet events ∧ Trace.Always NoTunWrite events : Unit := do
  if (fds[14] &&& 0x38) != 0 then
    let what : Arr UInt8 15 := "device closed  "
    fail (&what[0...<13]) 0

mp prove exitIfClosed by
  intro ctx meets world
  have h_fail := fun what status w =>
    Millipede.Effect.call_triple
      (meets "Millipede.Examples.Wg.fail" fail.coreSpec (by simp [exitIfClosed.specs]))
      (by intro a b _; exact Subsingleton.elim a b) (what, status) w
  dsimp only at h_fail
  mp_vcgen [h_fail]
  all_goals try clear h_fail meets
  all_goals
    first
    | done
    | exact True.intro
    | omega
    | ((try simp only [exitIfClosed.Pre, exitIfClosed.Post, fail.Pre, fail.Post, Slice.len,
         sizeMax] at *)
       (try mp_split_hyps)
       first | done | exact True.intro | omega |
         (refine ⟨[], (List.append_nil world).symm, by simp [Trace.always_nil]⟩) |
         (mp_admitted_args
          (try simp (disch := mp_admits_disch) only [↓ Millipede.Data.admits_of_fits,
            ↓ Millipede.Effect.admitsPassed_slice, Millipede.Core.Sig.admitsArgs,
            Millipede.Core.admitsArgList, Millipede.Core.Ty.admitsPassed, Bool.and_eq_true,
            fail.sig] at *)
          first | done | exact True.intro | omega |
            grind [Trace.always_append, Trace.always_nil]))

-- Wait for the socket, the device or the next timer of a peer of the configuration, at most 10
-- seconds, exit when the device is closed, and read the clock. The timers are read here, not by a
-- function given the table, for the reason `takeDatagram` gives.
set_option mp.autoProve false in
mp def wake (iface : &mut Iface) (peers : &Arr Peer 16) (fds : &mut Arr UInt8 16)
    ensures iface'.recvs = iface.recvs ∧ iface'.routes = iface.routes ∧
      Trace.Always Quiet events ∧ Trace.Always NoTunWrite events : Unit := do
  let mut wait : UInt64 := 10000
  for k in 0...<16 do
    if k.toUInt64 < iface.peers then
      let hs := peers[k].hs
      let timers := peers[k].timers
      let conf := peers[k].conf
      let current := isValid (&peers[k].cur)
      wait := wakeIn iface.now iface.limits.rekeyTimeout (&hs) (&timers) conf.keepalive current
        wait
  pollBoth (&iface) (&mut fds) wait
  exitIfClosed (&fds)
  let _ := readClock (&mut iface.now)

mp prove wake by
  intro ctx meets world
  have h_poll := fun iface fds wait w =>
    Millipede.Effect.call_triple
      (meets "_private.Millipede.Examples.Wg.Wg.0.Millipede.Examples.Wg.pollBoth" pollBoth.coreSpec
        (by simp [wake.specs]))
      (by intro _ _ h
          simp only [Prod.mk.injEq, List.cons.injEq, and_true, Millipede.Data.toVal_inj] at h
          simp [Prod.ext_iff, h])
      (iface, fds, wait) w
  have h_exit := fun fds w =>
    Millipede.Effect.call_triple
      (meets "_private.Millipede.Examples.Wg.Wg.0.Millipede.Examples.Wg.exitIfClosed"
        exitIfClosed.coreSpec (by simp [wake.specs]))
      (by intro a b _; exact Subsingleton.elim a b) fds w
  have h_clk := fun now w =>
    Millipede.Effect.call_triple
      (meets "Millipede.Examples.Wg.readClock" readClock.coreSpec (by simp [wake.specs]))
      (by intro _ _ h
          simp only [Prod.mk.injEq, List.cons.injEq, and_true, Millipede.Data.toVal_inj] at h
          simp [Prod.ext_iff, h])
      now w
  dsimp only at h_poll h_clk
  mp_vcgen [h_poll, h_exit, h_clk]
  all_goals try clear h_poll h_exit h_clk meets
  all_goals try exact fun _ _ _ => True
  all_goals
    first
    | done
    | exact True.intro
    | omega
    | ((try have := Range.bounds_of_split ‹_ = _ ++ _ :: _›)
       (try mp_split_hyps)
       (try simp only [wake.Pre, wake.Post, pollBoth.Pre, pollBoth.Post,
         exitIfClosed.Pre, exitIfClosed.Post, readClock.Pre, readClock.Post,
         Scalar.toNat_usize] at *)
       (try mp_split_hyps)
       first | done | exact True.intro | omega |
         (mp_admitted_args
          (try simp (disch := mp_admits_disch) only [↓ Millipede.Data.admits_of_fits,
            Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList,
            Millipede.Core.Ty.admitsPassed, Bool.and_eq_true, wake.sig, pollBoth.sig,
            exitIfClosed.sig, readClock.sig] at *)
          first | done | exact True.intro | omega |
            grind [NoTunWrite, noTunWrite_of_ne, Trace.always_append, List.append_assoc]))

-- Take what is waiting and run the timers.
set_option mp.autoProve false in
mp def serve (iface : &mut Iface) (rx : &mut Rx) (peers : &mut Arr Peer 16)
    (peerKeys : &mut Arr PeerKeys 16) (bufs : &mut Bufs)
    requires AllInv peers
    ensures iface'.routes = iface.routes ∧ AllInv peers' ∧
      protocol.run (view iface rx peers) events = some (view iface' rx' peers') ∧
      (∀ e ∈ events, TunEvent iface.routes e) ∧ AllStampMono peers peers' : Unit := do
  drainNet (&mut iface) (&mut rx) (&mut peers) (&mut peerKeys) (&mut bufs)
  drainDev (&iface) (&rx) (&mut peers) (&peerKeys) (&mut bufs)
  runTimers (&iface) (&rx) (&mut peers) (&mut peerKeys) (&mut bufs)

mp prove serve by
  intro ctx meets world
  have h_dn := fun iface rx peers peerKeys bufs w =>
    Millipede.Effect.call_triple
      (meets "_private.Millipede.Examples.Wg.Wg.0.Millipede.Examples.Wg.drainNet" drainNet.coreSpec
        (by simp [serve.specs]))
      (by intro _ _ h
          simp only [Prod.mk.injEq, List.cons.injEq, and_true, Millipede.Data.toVal_inj] at h
          simp [Prod.ext_iff, h])
      (iface, rx, peers, peerKeys, bufs) w
  have h_dd := fun iface rx peers peerKeys bufs w =>
    Millipede.Effect.call_triple
      (meets "_private.Millipede.Examples.Wg.Wg.0.Millipede.Examples.Wg.drainDev" drainDev.coreSpec
        (by simp [serve.specs]))
      (by intro _ _ h
          simp only [Prod.mk.injEq, List.cons.injEq, and_true, Millipede.Data.toVal_inj] at h
          simp [Prod.ext_iff, h])
      (iface, rx, peers, peerKeys, bufs) w
  have h_rt := fun iface rx peers peerKeys bufs w =>
    Millipede.Effect.call_triple
      (meets "_private.Millipede.Examples.Wg.Wg.0.Millipede.Examples.Wg.runTimers" runTimers.coreSpec
        (by simp [serve.specs]))
      (by intro _ _ h
          simp only [Prod.mk.injEq, List.cons.injEq, and_true, Millipede.Data.toVal_inj] at h
          simp [Prod.ext_iff, h])
      (iface, rx, peers, peerKeys, bufs) w
  dsimp only at h_dn h_dd h_rt
  mp_vcgen [h_dn, h_dd, h_rt]
  all_goals try clear h_dn h_dd h_rt meets
  all_goals
    first
    | done
    | exact True.intro
    | omega
    | ((try mp_split_hyps)
       (try simp only [serve.Pre, serve.Post, drainNet.Pre, drainNet.Post, drainDev.Pre,
         drainDev.Post, runTimers.Pre, runTimers.Post] at *)
       (try mp_split_hyps)
       first | done | exact True.intro | omega |
         (mp_admitted_args
          (try simp (disch := mp_admits_disch) only [↓ Millipede.Data.admits_of_fits,
            Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList,
            Millipede.Core.Ty.admitsPassed, Bool.and_eq_true, serve.sig, drainNet.sig,
            drainDev.sig, runTimers.sig] at *)
          (try simp only [and_true])
          first | done | exact True.intro | omega |
            (constructor
             refine ⟨?_, ?_⟩
             · apply eq_append_trans
               · assumption
               · apply eq_append_trans <;> assumption
             · refine ⟨‹_ = iface.routes›, ?_, ?_, ?_, ?_⟩
               · assumption
               · apply protocol_run_append
                 · apply protocol_run_append <;> assumption
                 · assumption
               · intro e he
                 rcases List.mem_append.mp he with he12 | he3
                 · rcases List.mem_append.mp he12 with he1 | he2
                   · exact ‹∀ e ∈ _, TunEvent _ e› e he1
                   · have h_r : _ = iface.routes := ‹_ = iface.routes›
                     rw [← h_r]
                     exact tunEvent_of_noTunWrite (‹∀ e ∈ _, NoTunWrite e› e he2)
                 · have h_r : _ = iface.routes := ‹_ = iface.routes›
                   rw [← h_r]
                   exact tunEvent_of_noTunWrite (‹∀ e ∈ _, NoTunWrite e› e he3)
               · exact allStampMono_trans ‹AllStampMono peers _›
                   (allStampMono_trans ‹AllStampMono _ _› ‹AllStampMono _ _›))))

-- Wait for the socket, the device or the next timer, read the clock, take what is waiting and run
-- the timers.
set_option mp.autoProve false in
public mp def wgStep (r : &mut WgRoot) requires AllInv r.peers
    ensures r'.iface.routes = r.iface.routes ∧ AllInv r'.peers ∧
      protocol.run (phaseOf r) events = some (phaseOf r') ∧
      (∀ e ∈ events, TunEvent r.iface.routes e) ∧ AllStampMono r.peers r'.peers : Unit := do
  wake (&mut r.iface) (&r.peers) (&mut r.bufs.fds)
  serve (&mut r.iface) (&mut r.rx) (&mut r.peers) (&mut r.peerKeys) (&mut r.bufs)

mp prove wgStep by
  intro ctx meets world
  have h_wake := fun iface peers fds w =>
    Millipede.Effect.call_triple
      (meets "_private.Millipede.Examples.Wg.Wg.0.Millipede.Examples.Wg.wake" wake.coreSpec
        (by simp [wgStep.specs]))
      (by intro _ _ h
          simp only [Prod.mk.injEq, List.cons.injEq, and_true, Millipede.Data.toVal_inj] at h
          simp [Prod.ext_iff, h])
      (iface, peers, fds) w
  have h_serve := fun iface rx peers peerKeys bufs w =>
    Millipede.Effect.call_triple
      (meets "_private.Millipede.Examples.Wg.Wg.0.Millipede.Examples.Wg.serve" serve.coreSpec
        (by simp [wgStep.specs]))
      (by intro _ _ h
          simp only [Prod.mk.injEq, List.cons.injEq, and_true, Millipede.Data.toVal_inj] at h
          simp [Prod.ext_iff, h])
      (iface, rx, peers, peerKeys, bufs) w
  dsimp only at h_wake h_serve
  mp_vcgen [h_wake, h_serve]
  all_goals try clear h_wake h_serve meets
  all_goals
    first
    | done
    | exact True.intro
    | omega
    | ((try mp_split_hyps)
       (try simp only [wgStep.Pre, wgStep.Post, wake.Pre, wake.Post, serve.Pre, serve.Post] at *)
       (try mp_split_hyps)
       first | done | exact True.intro | omega |
         (mp_admitted_args
          (try simp (disch := mp_admits_disch) only [↓ Millipede.Data.admits_of_fits,
            Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList,
            Millipede.Core.Ty.admitsPassed, Bool.and_eq_true, wgStep.sig, wake.sig,
            serve.sig] at *)
          (try simp only [and_true])
          first | done | exact True.intro | omega |
            (constructor
             refine ⟨?_, ?_⟩
             · apply eq_append_trans <;> assumption
             · refine ⟨Eq.trans (by assumption) (by assumption), ?_, ?_, ?_, ‹AllStampMono _ _›⟩
               · assumption
               · rw [Trace.Monitor.run_append]
                 have hq : ∀ i : Iface, i.recvs = r.iface.recvs →
                     (protocol.run (phaseOf r) _) = some (view i r.rx r.peers) := fun i hi => by
                   simp only [phaseOf, view, ctxOf, hi]
                   exact protocol_run_quiet ‹Trace.Always Quiet _›
                 rw [hq _ ‹_ = r.iface.recvs›]
                 exact ‹protocol.run _ _ = some _›
               · intro e he
                 rcases List.mem_append.mp he with he1 | he2
                 · exact tunEvent_of_noTunWrite (‹Trace.Always NoTunWrite _› e he1)
                 · have h_r : _ = r.iface.routes := ‹_ = r.iface.routes›
                   rw [← h_r]
                   exact ‹∀ e ∈ _, TunEvent _ e› e he2)))

-- Send the first initiation to every peer of the configuration with an endpoint.
set_option mp.autoProve false in
mp def initiateAll (iface : &Iface) (rx : &Rx) (peers : &mut Arr Peer 16)
    (peerKeys : &mut Arr PeerKeys 16) (bufs : &mut Bufs)
    requires AllInv peers
    ensures AllInv peers' ∧
      protocol.run (view iface rx peers) events = some (view iface rx peers') ∧
      (∀ e ∈ events, NoTunWrite e) : Unit := do
  for k in 0...<16 invariant _ _ => AllInv peers' ∧
      protocol.run (view iface rx peers) events = some (view iface rx peers') ∧
      (∀ e ∈ events, NoTunWrite e) do
    if k.toUInt64 < iface.peers then
      initiateFor (&iface) (&rx) (&mut peers) (&mut peerKeys) k (&mut bufs)

mp prove initiateAll by
  intro ctx meets world
  have h_if := fun iface rx peers peerKeys k bufs w =>
    Millipede.Effect.call_triple
      (meets "Millipede.Examples.Wg.initiateFor" initiateFor.coreSpec (by simp [initiateAll.specs]))
      (by intro _ _ h
          simp only [Prod.mk.injEq, List.cons.injEq, and_true, Millipede.Data.toVal_inj] at h
          simp [Prod.ext_iff, h])
      (iface, rx, peers, peerKeys, k, bufs) w
  dsimp only at h_if
  mp_vcgen [h_if]
  all_goals try clear h_if meets
  all_goals
    first
    | done
    | exact True.intro
    | omega
    | ((try have := Range.bounds_of_split ‹_ = _ ++ _ :: _›)
       (try mp_split_hyps)
       (try simp only [initiateAll.Pre, initiateAll.Post, initiateFor.Pre, initiateFor.Post,
         Scalar.toNat_usize] at *)
       (try mp_split_hyps)
       first | done | exact True.intro | omega |
         (refine ⟨by assumption, [], (List.append_nil world).symm, Trace.Monitor.run_nil _ _, ?_⟩
          intro _ h; cases h) |
         (refine ⟨[], (List.append_nil world).symm, by assumption, Trace.Monitor.run_nil _ _, ?_⟩
          intro _ h; cases h) |
         (refine ⟨_, ‹_ = world ++ _›, ?_, ?_, ‹∀ e ∈ _, NoTunWrite e›⟩
          · assumption
          · rw [List.append_nil]
            exact ‹protocol.run _ _ = some _›) |
         (mp_admitted_args
          have := Millipede.Effect.pow_bits_ge ctx.width
          (try simp (disch := mp_admits_disch) only [↓ Millipede.Data.admits_of_fits,
            Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList,
            Millipede.Core.Ty.admitsPassed, Millipede.Core.Ty.admits, Millipede.Core.Scalar.size,
            Bool.and_eq_true, Millipede.Data.toVal_usize,
            initiateAll.sig, initiateFor.sig] at *)
          (try repeat' apply And.intro)
          all_goals
            first | done | exact True.intro | omega | assumption | rfl |
              (exact decide_eq_true (Nat.lt_of_lt_of_le
                (Nat.lt_trans ‹_ < 16› (by decide : 16 < 2 ^ 32)) ‹2 ^ 32 ≤ 2 ^ ctx.width.bits›)) |
              (exact ⟨by assumption, by omega⟩) |
              (exfalso; simp only [sizeMax_eq] at *; omega; done) |
              (change _ = _; grind) |
              (constructor
               refine ⟨?_, ?_⟩
               · first | exact (List.append_nil world).symm | assumption |
                   (apply eq_append_trans <;> assumption)
               · repeat' apply And.intro
                 all_goals
                   first
                   | assumption
                   | exact protocol_run_append ‹protocol.run _ _ = some _› ‹protocol.run _ _ = some _›
                   | (rw [List.append_nil]; exact ‹protocol.run _ _ = some _›)
                   | exact Trace.Monitor.run_nil _ _
                   | (intro _ h; cases h)
                   | (intro e he; rcases List.mem_append.mp he with he1 | he2
                      · exact ‹∀ e ∈ _, NoTunWrite e› e he1
                      · exact ‹∀ e ∈ _, NoTunWrite e› e he2)
                   | (change _ = _; grind [Wg.Iface]))))

-- Set the interface and the peers up, with nothing received, and send the first initiation to
-- each peer with an endpoint. Each peer is set up here, not by a function given the table, for the
-- reason `takeDatagram` gives.
set_option mp.autoProve false in
mp def start (iface : &mut Iface) (rx : &mut Rx) (peers : &mut Arr Peer 16)
    (peerKeys : &mut Arr PeerKeys 16) (bufs : &mut Bufs)
    (input : &mut Input)
    ensures AllInv peers' ∧
      protocol.run protocol.start events = some (view iface' rx' peers') ∧
      (∀ e ∈ events, NoTunWrite e) : Unit := do
  let ok := setup (&mut iface) (&mut input)
  for k in 0...<16 invariant pref _ =>
      ∀ j (h : j < 16), j < pref.length → peers'[j].Inv ∧ peers'[j].mon.phase = .idle do
    let mut p := peers[k]
    let mut pk := peerKeys[k]
    zeroizePeerKeys (&mut pk)
    pk.psk := input.conf.psks[k]
    p.conf := input.conf.peers[k]
    p.conf.statics.pub := iface.pub
    p.hs.active := false
    p.hs.retry := false
    p.cur.valid := false
    p.prev.valid := false
    p.next.valid := false
    p.timers := ⟨false, false, 0, 0, 0, 0⟩
    p.mon := ⟨false, 0, false, false, 0⟩
    p.marks.stamp := .replicate 12 0
    p.marks.cookieAt := 0
    peers[k] := p
    peerKeys[k] := pk
  iface.recvs := 0
  rx.datagram[0] := 0
  if !ok then
    return
  initiateAll (&iface) (&rx) (&mut peers) (&mut peerKeys) (&mut bufs)

mp prove start by
  intro ctx meets world
  have h_setup := fun iface input w =>
    Millipede.Effect.call_triple
      (meets "Millipede.Examples.Wg.setup" setup.coreSpec (by simp [start.specs]))
      (by intro _ _ h
          simp only [Prod.mk.injEq, List.cons.injEq, and_true, Millipede.Data.toVal_inj] at h
          simp [Prod.ext_iff, h])
      (iface, input) w
  have h_ia := fun iface rx peers peerKeys bufs w =>
    Millipede.Effect.call_triple
      (meets "_private.Millipede.Examples.Wg.Wg.0.Millipede.Examples.Wg.initiateAll"
        initiateAll.coreSpec (by simp [start.specs]))
      (by intro _ _ h
          simp only [Prod.mk.injEq, List.cons.injEq, and_true, Millipede.Data.toVal_inj] at h
          simp [Prod.ext_iff, h])
      (iface, rx, peers, peerKeys, bufs) w
  dsimp only at h_setup h_ia
  mp_vcgen [h_setup, h_ia]
  all_goals try clear h_setup h_ia meets
  all_goals
    first
    | done
    | exact True.intro
    | omega
    | ((try have := Range.bounds_of_split ‹_ = _ ++ _ :: _›)
       (try have := Range.split_usize ‹_ = _ ++ _ :: _›)
       (try mp_split_hyps)
       (try simp only [start.Pre, start.Post, setup.Pre, setup.Post, initiateAll.Pre,
         initiateAll.Post, Scalar.toNat_usize] at *)
       (try mp_split_hyps)
       first | done | exact True.intro | omega |
         (mp_admitted_args
          (try simp (disch := mp_admits_disch) only [↓ Millipede.Data.admits_of_fits,
            Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList,
            Millipede.Core.Ty.admitsPassed, Bool.and_eq_true, start.sig, setup.sig,
            initiateAll.sig] at *)
          (try simp only [and_true])
          first | done | exact True.intro | omega |
            (grind [AllInv, length_range_usize, List.length_nil, Peer.Inv,
              Session.Covers, Mon.phase, PeerPhase.idle, Vector.getElem_set]) |
            (intro j hj; grind [AllInv, length_range_usize, List.length_nil, Peer.Inv,
              Session.Covers, Mon.phase, PeerPhase.idle, Vector.getElem_set]) |
            (refine ⟨_, ‹_ = world ++ _›, ?_, ?_, ?_⟩
             · intro j hj
               grind [AllInv, length_range_usize]
             · grind [protocol_run_quiet, view_start, Peer.Inv, Session.Covers,
                 Mon.phase, PeerPhase.idle, Vector.getElem_set, length_range_usize, AllInv]
             · intro e he
               exact ‹Trace.Always NoTunWrite _› e he) |
            (constructor
             refine ⟨?_, ?_⟩
             · apply eq_append_trans <;> assumption
             · repeat' apply And.intro
               · assumption
               · have hq : ∀ i r ev, i.recvs = 0 → r.datagram[0] = 0 → Trace.Always Quiet ev →
                     protocol.run protocol.start ev = some (view i r peers') :=
                   fun i r ev hi hr hqev => by
                   rw [← view_start hi hr (fun j hj =>
                     (hinv j hj (by grind [length_range_usize])).2)]
                   exact protocol_run_quiet hqev
                 exact protocol_run_append
                   (hq _ _ _ rfl (Vector.getElem_set_self _) ‹Trace.Always Quiet _›)
                   ‹protocol.run _ _ = some _›
               · intro e he
                 rcases List.mem_append.mp he with he1 | he2
                 · exact ‹Trace.Always NoTunWrite _› e he1
                 · exact ‹∀ e ∈ _, NoTunWrite e› e he2)))

-- Zeroize all secret keys on the interface and in the peer key table on exit.
set_option mp.autoProve false in
public mp def wgZeroize (r : &mut WgRoot)
    ensures (∀ j (h : j < 32), r'.iface.priv[j] = 0 ∧ r'.iface.cookieSecret[j] = 0) : Unit := do
  zeroizeKey (&mut r.iface.priv)
  zeroizeKey (&mut r.iface.cookieSecret)
  for k in 0...<16 invariant _ _ =>
      ∀ j (h : j < 32), r'.iface.priv[j] = 0 ∧ r'.iface.cookieSecret[j] = 0 do
    let mut pk := r.peerKeys[k]
    zeroizePeerKeys (&mut pk)
    r.peerKeys[k] := pk

mp prove wgZeroize by
  mp_vcgen
  all_goals try have := Range.bounds_of_split ‹_ = _ ++ _ :: _›
  all_goals
    (try simp only [wgZeroize.Pre, wgZeroize.Post, zeroizeKey.Pre, zeroizeKey.Post,
      zeroizePeerKeys.Pre, Scalar.toNat_usize] at *)
    first | done | exact True.intro | omega | simp_all

-- Set the peers up and send the first initiations.
set_option mp.autoProve false in
public mp def wgInit (r : &mut WgRoot)
    ensures AllInv r'.peers ∧ protocol.run protocol.start events = some (phaseOf r') ∧
      (∀ e ∈ events, NoTunWrite e) :
    Unit := do
  start (&mut r.iface) (&mut r.rx) (&mut r.peers) (&mut r.peerKeys) (&mut r.bufs) (&mut r.input)

mp prove wgInit by
  intro ctx meets world
  have h_start := fun iface rx peers peerKeys bufs input w =>
    Millipede.Effect.call_triple
      (meets "_private.Millipede.Examples.Wg.Wg.0.Millipede.Examples.Wg.start" start.coreSpec
        (by simp [wgInit.specs]))
      (by intro _ _ h
          simp only [Prod.mk.injEq, List.cons.injEq, and_true, Millipede.Data.toVal_inj] at h
          simp [Prod.ext_iff, h])
      (iface, rx, peers, peerKeys, bufs, input) w
  dsimp only at h_start
  mp_vcgen [h_start]
  all_goals try clear h_start meets
  all_goals
    first
    | done
    | exact True.intro
    | omega
    | (mp_admitted_args
       (try simp (disch := mp_admits_disch) only [↓ Millipede.Data.admits_of_fits,
         Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList,
         Millipede.Core.Ty.admitsPassed, Bool.and_eq_true, wgInit.sig, start.sig] at *)
       (try simp only [wgInit.Pre, wgInit.Post, start.Pre, start.Post, phaseOf] at *)
       (try mp_split_hyps)
       first | done | exact True.intro | omega | grind)

mp program wg units [Millipede.Lib.Sys, Millipede.Lib.Io, Millipede.Lib.Args, Millipede.Lib.Bytes,
  Millipede.Lib.Writer, Millipede.Lib.Codec,
  Millipede.Lib.Crypto.CtA, Millipede.Lib.Crypto.Poly1305,
  Millipede.Lib.Crypto.Aead, Millipede.Lib.Crypto.Blake2s, Millipede.Lib.Crypto.Hkdf,
  Millipede.Lib.Crypto.Field25519, Millipede.Lib.Crypto.X25519, Millipede.Examples.Wg.WgNoise,
  Millipede.Examples.Wg.WgRoute, Millipede.Examples.Wg.WgText, Millipede.Examples.Wg.WgConfig,
  Millipede.Examples.Wg.WgCookie, Millipede.Examples.Wg.WgReplay, Millipede.Examples.Wg.WgHandshake,
  Millipede.Examples.Wg.WgResponder, Millipede.Examples.Wg.WgTransport, Millipede.Examples.Wg.WgIo,
  Millipede.Examples.Wg.WgSend, Millipede.Examples.Wg.WgRecv, Millipede.Examples.Wg.WgTimers,
  Millipede.Examples.Wg.WgTable, Millipede.Examples.Wg.WgSetup]
  (root : WgRoot) init wgInit step wgStep
  trace (fun r t => protocol.Conforms phaseOf r t ∧ AllInv r.peers ∧
    ∀ e ∈ t, TunEvent r.iface.routes e) invariant fun _ => True

/-- The program's trace invariant holds: `wgInit` moves the monitor from its start and leaves the
peer consistent with it, and each step moves it on and keeps the peer consistent. -/
public theorem wg_traceObligations : wg.TraceObligations where
  establishes _ _ r' events _ _ post :=
    ⟨Trace.Monitor.Conforms.init post.2.1, post.1,
      fun e he => tunEvent_of_noTunWrite (post.2.2 e he)⟩
  preserves _ r r' _ events inv _ _ post := by
    refine ⟨inv.1.step post.2.2.1, post.2.1, fun e he => ?_⟩
    rcases List.mem_append.mp he with he1 | he2
    · rw [post.1]
      exact inv.2.2 e he1
    · rw [post.1]
      exact post.2.2.2.1 e he2
  enables _ _ inv := inv.2.1

open Link Sim in
/-- Where the headline theorem holds of the program, its sources meet their obligations and the
contracts of its reactor are those of `wgInit` and `wgStep`, the monitor accepts every prefix of
the compiled program's trace, whatever the network sends: a session starts only after the
handshake message that it answers or that answers it, at most once for each handshake message
sent, and the counters of the transport messages of one session strictly increase from 0 and stay
below `rejectAfterMessages`, so no nonce repeats under a session's keys. -/
public theorem wg_conforms {toolchain : Toolchain} {meaning : Oracle → Core.Env}
    {specs : ProgramSpecs} {oracle : Oracle} {sourceStart : Reactor.State} {machine : Semantics}
    {start : machine.State} {stackPointer : machine.State → Nat} {stackTop : Nat}
    {stackBound stepBound : Option Nat}
    (holds : Headline.Holds (Reactor.semantics toolchain.exits (meaning oracle) wg)
      machine sourceStart start stackPointer stackTop stackBound stepBound)
    (obligations : SourceObligations toolchain meaning wg specs)
    (contracts : specs.contracts wg.init = wgInit.coreSpec.contract ∧
      specs.contracts wg.step = wgStep.coreSpec.contract)
    (meets : OracleMeets oracle wg.Assumed)
    (starts : Reactor.start toolchain.width wg = some sourceStart) :
    ∀ trace, machine.PrefixTraces start trace → protocol.Accepts trace :=
  holds.prefixTraces_of_invariant obligations
    (TraceObligations.ofReactor wg_traceObligations
      ⟨protocol.accepts_prefixClosed, ⟨protocol.start, rfl⟩, fun _ _ h => h.1.accepts⟩ contracts)
    meets starts

open Link Sim in
/-- Every type-4 `WgEvent.netSend` carrying a `transportData` header in any prefix trace of the
compiled `wg` machine has a counter strictly below `rejectAfterMessages`. -/
public theorem wg_conforms_send4_bound {toolchain : Toolchain} {meaning : Oracle → Core.Env}
    {specs : ProgramSpecs} {oracle : Oracle} {sourceStart : Reactor.State} {machine : Semantics}
    {start : machine.State} {stackPointer : machine.State → Nat} {stackTop : Nat}
    {stackBound stepBound : Option Nat}
    (holds : Headline.Holds (Reactor.semantics toolchain.exits (meaning oracle) wg)
      machine sourceStart start stackPointer stackTop stackBound stepBound)
    (obligations : SourceObligations toolchain meaning wg specs)
    (contracts : specs.contracts wg.init = wgInit.coreSpec.contract ∧
      specs.contracts wg.step = wgStep.coreSpec.contract)
    (meets : OracleMeets oracle wg.Assumed)
    (starts : Reactor.start toolchain.width wg = some sourceStart) :
    ∀ trace, machine.PrefixTraces start trace →
      ∀ slot receiver counter,
        WgEvent.netSend slot (.transportData receiver counter) ∈ trace.filterMap WgEvent.ofEvent →
          counter < rejectAfterMessages := by
  intro trace htrace slot receiver counter hev
  rw [List.mem_filterMap] at hev
  obtain ⟨e, he, hof⟩ := hev
  obtain ⟨hname, hkind, hcnt, _⟩ := WgEvent.ofEvent_netSend_transportData hof
  rw [← hcnt]
  exact protocol_accepts_send4_bound
    (wg_conforms holds obligations contracts meets starts trace htrace)
    e he hname hkind

open Link Sim in
/-- **C2 (`AllowedIPs` longest-prefix routing):** Every `WgEvent.tunWrite` in any prefix trace of
the compiled `wg` machine carries a source IP matching the longest-prefix `AllowedIPs` route in
the endpoint's routing table. -/
public theorem wg_routes_conforms {toolchain : Toolchain} {meaning : Oracle → Core.Env}
    {specs : ProgramSpecs} {oracle : Oracle} {sourceStart : Reactor.State} {machine : Semantics}
    {start : machine.State} {stackPointer : machine.State → Nat} {stackTop : Nat}
    {stackBound stepBound : Option Nat}
    (holds : Headline.Holds (Reactor.semantics toolchain.exits (meaning oracle) wg)
      machine sourceStart start stackPointer stackTop stackBound stepBound)
    (obligations : SourceObligations toolchain meaning wg specs)
    (contracts : specs.contracts wg.init = wgInit.coreSpec.contract ∧
      specs.contracts wg.step = wgStep.coreSpec.contract)
    (meets : OracleMeets oracle wg.Assumed)
    (starts : Reactor.start toolchain.width wg = some sourceStart) :
    ∀ trace, machine.PrefixTraces start trace →
      ∀ src dst payload,
        WgEvent.tunWrite src dst payload ∈ trace.filterMap WgEvent.ofEvent →
          ∃ routes : Routes, ∃ i : Fin routes.toList.length,
            Longest routes.toList src.toKey i ∧ (routes.toList.get i).peer < 16 :=
  holds.prefixTraces_of_invariant obligations
    (TraceObligations.ofReactor wg_traceObligations
      { closed := fun _ _ hpre h src dst payload hev =>
          h src dst payload (by
            rw [List.mem_filterMap] at hev ⊢
            obtain ⟨e, he, hof⟩ := hev
            exact ⟨e, List.IsPrefix.subset hpre he, hof⟩)
        empty := fun _ _ _ hev => by simp at hev
        implies := fun r _ h src dst payload hev => by
          rw [List.mem_filterMap] at hev
          obtain ⟨e, he, hof⟩ := hev
          obtain ⟨hname, hlt, haddr⟩ := WgEvent.ofEvent_tunWrite hof
          obtain ⟨k, i, hk, hlong, hpeer⟩ := h.2.2 e he ⟨hname, hlt⟩
          rw [haddr, Option.some.injEq] at hk
          exact ⟨r.model.routes, i, hk ▸ hlong, hpeer⟩ }
      contracts)
    meets starts

/-- **C2 (`AllowedIPs` outbound lookup):** A `lookup` on `routes` and destination key `k` that
selects a peer slot `slot.toNat ≠ noPeer` returns the peer of the unique longest-prefix
`AllowedIPs` route matching `k`. -/
public theorem wg_routes_outbound_longest {routes : Routes} {k : Key} {slot : UInt64}
    (hpost : lookup.Post routes k slot) (hne : slot.toNat ≠ noPeer) :
    ∃ i, ∃ hi : i < routes.toList.length,
      Longest routes.toList k i ∧ slot.toNat = routes.toList[i].peer := by
  rcases hpost with ⟨hno, _⟩ | hsome
  · exact absurd hno hne
  · exact hsome

/-- **C3 (TAI64N strict monotonicity):** Every `wgStep` transition preserves `AllStampMono`
(each peer's 12-byte big-endian TAI64N timestamp either stays equal or advances strictly in
`stampAfterSpec`), and `stampAfterSpec` is irreflexive and transitive, so accepted type-1
initiations for any peer have strictly increasing timestamps. -/
public theorem wg_stamp_monotonic {r r' : WgRoot} {world : World} {events : List Event}
    {width : Core.Width} (hpost : wgStep.Post r () r' world events width) :
    AllStampMono r.peers r'.peers ∧
      (∀ a, ¬stampAfterSpec a a) ∧
      (∀ a b c, stampAfterSpec c b → stampAfterSpec b a → stampAfterSpec c a) :=
  ⟨hpost.2.2.2.2, stampAfterSpec_irrefl, fun _ _ _ hcb hba => stampAfterSpec_trans hba hcb⟩

/-- **F1 (Invalid-datagram non-mutation):** Any invalid, forged, or bad-`mac1` UDP datagram
passed to `takeDatagram` (unknown message type `∉ {1,2,3,4}`, invalid length for type 1/2/3/4,
or failing `initMacOkSpec`) leaves every peer's `cur`/`prev`/`next`/`mon`/`marks.stamp` state
untouched (`AllPeerStateEq peers' peers`) and emits `[]` events. -/
public theorem wg_invalid_datagram_nonmutation {iface iface' : Iface} {rx : Rx}
    {peers peers' : Arr Peer 16} {peerKeys peerKeys' : Arr PeerKeys 16} {bufs bufs' : Bufs}
    {n : Nat} {world : World} {events : List Event} {width : Core.Width}
    (hpost : takeDatagram.Post iface rx peers peerKeys bufs n () iface' peers' peerKeys' bufs'
      world events width)
    (hbad : (rx.datagram[0] ≠ 1 ∧ rx.datagram[0] ≠ 2 ∧ rx.datagram[0] ≠ 3 ∧ rx.datagram[0] ≠ 4) ∨
      (rx.datagram[0] = 1 ∧ (n ≠ initiationLen ∨
        ¬initMacOkSpec iface.pub.toList rx.datagram.toList)) ∨
      (rx.datagram[0] = 2 ∧ n ≠ responseLen) ∨
      (rx.datagram[0] = 3 ∧ n ≠ cookieReplyLen) ∨
      (rx.datagram[0] = 4 ∧ n < 32)) :
    AllPeerStateEq peers' peers ∧ events = [] :=
  hpost.2.2.2.2.2.2.2 hbad

/-- **F1 (Table exhaustion fails closed):** Adding a route when `t.count.toNat ≥ 64` fails closed
(`result = false ∧ t' = t`). -/
public theorem wg_table_exhaustion_fails_closed {t t' : Routes} {v6 : Bool}
    {hi lo bits peer : UInt64} {res : Bool}
    (hadd : addRoute.Post t v6 hi lo bits peer res t') (hfull : 64 ≤ t.count.toNat) :
    res = false ∧ t' = t := by
  have hne : res ≠ true := fun ht => by
    have hlt := UInt64.lt_iff_toNat_lt.mp (hadd.1.mp ht).1
    have h64 : (64 : UInt64).toNat = 64 := rfl
    rw [h64] at hlt
    omega
  have hfalse : res = false := Bool.eq_false_iff.mpr hne
  exact ⟨hfalse, hadd.2.1 hfalse⟩

end Millipede.Examples.Wg

mp unit
