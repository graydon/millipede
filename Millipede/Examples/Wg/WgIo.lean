module

public import Millipede.Examples.Wg.WgConfig
public import Millipede.Examples.Wg.WgProto
public import Millipede.Examples.Wg.WgReplay
public import Millipede.Examples.Wg.WgResponder
public import Millipede.Lib.Args

/-!
# The root and the input of the WireGuard peer

The root of `wg` of `Examples/Wg/Wg.lean` and the functions that read its command line, its
configuration, its random bytes and the clock, and open its socket and its device. The root is an
interface record, `Iface`, a peer record, `Peer`, the datagram received, `Rx`, and the other
buffers. The peer record keeps what one peer needs: its configuration, the handshake in progress,
the current and previous sessions and the session that a response it was sent started, each with
its keys, its counters and its window of counters received, the timers, the latest timestamp of its
initiations, and `mon`, its state in the monitor `protocol` of `Examples/Wg/WgProto.lean` that the
trace so far has reached. The interface keeps the number of datagrams received, `recvs`, and the
datagram buffer keeps the first byte of the latest, which are the rest of the monitor's state.

The root keeps the keys as bytes. A variable has one label, so a root holding a secret key would
make the datagrams and counters secret too, and the step could not branch on them; the handshake's
functions take the keys as secret arguments instead.

Times are milliseconds of the monotonic clock, which `readClock` reads once in each step.
-/

set_option experimental.vcgen true
set_option mp.constantTime true

namespace Millipede.Examples.Wg

open Millipede Millipede.Lib Millipede.Lib.Sys Millipede.Lib.Args

/-- The age in milliseconds after which a session's keys are used no more, 180 seconds. -/
public abbrev rejectAfterTime : Nat :=
  180000

/-- The most packets read from each descriptor in one step. -/
public abbrev batch : Nat :=
  32

/-- The two keys of a session. This is data. -/
public structure KeyPair where
  /-- the key of the transport messages sent -/
  send : Arr (Secret UInt8) 32
  /-- the key of the transport messages received -/
  recv : Arr (Secret UInt8) 32
  deriving Data

/-- A session, the public metadata of one handshake's keys and their use. This is data. -/
public structure Session where
  /-- whether the session holds keys -/
  valid : Bool
  /-- this peer's index, which the transport messages it receives carry -/
  index : UInt64
  /-- the other peer's index, which the transport messages it sends carry -/
  remote : UInt64
  /-- the counter of the next transport message sent -/
  sendNext : UInt64
  /-- when the session started -/
  born : UInt64
  /-- the counters received -/
  window : Window
  deriving Data

/-- The handshake in progress. This is data. -/
public structure Handshake where
  /-- whether an initiation waits for its response -/
  active : Bool
  /-- whether the initiation is sent again when its response is late -/
  retry : Bool
  /-- the index of the initiation -/
  sender : UInt64
  /-- the transcript hash after the initiation -/
  h : Arr UInt8 32
  /-- when the initiation was sent -/
  sentAt : UInt64
  /-- when the first initiation of this attempt was sent -/
  startedAt : UInt64
  deriving Data

/-- The secret keys of one peer, kept separate from `Peer` so `Arr Peer 16` stays public. -/
public structure PeerKeys where
  /-- the pre-shared key, zero when none is given -/
  psk : Arr (Secret UInt8) 32
  /-- the ephemeral private key of the handshake in progress -/
  eph : Arr (Secret UInt8) 32
  /-- the chaining key after the initiation -/
  ck : Arr (Secret UInt8) 32
  /-- key of transport messages sent in the current session -/
  curSend : Arr (Secret UInt8) 32
  /-- key of transport messages received in the current session -/
  curRecv : Arr (Secret UInt8) 32
  /-- key of transport messages sent in the previous session -/
  prevSend : Arr (Secret UInt8) 32
  /-- key of transport messages received in the previous session -/
  prevRecv : Arr (Secret UInt8) 32
  /-- key of transport messages sent in the next session -/
  nextSend : Arr (Secret UInt8) 32
  /-- key of transport messages received in the next session -/
  nextRecv : Arr (Secret UInt8) 32
  deriving Data

/-- The timers of a peer and its count of sessions. This is data. -/
public structure Timers where
  /-- whether a handshake should start -/
  wantHandshake : Bool
  /-- whether an empty transport message is owed for one received -/
  keepaliveDue : Bool
  /-- when the empty transport message is owed -/
  keepaliveAt : UInt64
  /-- when a transport message was last sent -/
  lastSent : UInt64
  /-- the number of sessions started -/
  sessions : UInt64
  /-- the random delay in milliseconds added to the wait for a response -/
  jitter : UInt64
  deriving Data

/-- A peer's state in the monitor `protocol` that the trace so far has reached. This is data,
written only together with the events that move the monitor. -/
public structure Mon where
  /-- whether an initiation was sent from which no session has started -/
  pending : Bool
  /-- the number of datagrams received before the latest initiation was sent -/
  sentAt : UInt64
  /-- whether a response was sent from which no session has started -/
  responded : Bool
  /-- whether a session has started -/
  live : Bool
  /-- the least counter the next transport message may carry -/
  next : UInt64
  deriving Data

/-- What `wg` remembers of a peer's handshake messages: the latest initiation's timestamp as
responder, and as initiator the first MAC of its latest initiation and the latest cookie the peer
sent. This is data. -/
public structure Marks where
  /-- the TAI64N timestamp of the latest initiation taken, which a later one must exceed -/
  stamp : Arr UInt8 12
  /-- the first MAC of the latest initiation sent, which a cookie reply is sealed to -/
  mac1 : Arr UInt8 16
  /-- the latest cookie received -/
  cookie : Arr UInt8 16
  /-- when the cookie was received, or 0 when none was -/
  cookieAt : UInt64
  deriving Data

/-- A peer. This is data. -/
public structure Peer where
  /-- the configuration -/
  conf : PeerConf
  /-- the handshake in progress -/
  hs : Handshake
  /-- the session transport messages are sent in -/
  cur : Session
  /-- the session before it, still received in -/
  prev : Session
  /-- the session a response started, which becomes current when its first message arrives -/
  next : Session
  /-- the timers -/
  timers : Timers
  /-- the monitor's state -/
  mon : Mon
  /-- the latest initiation taken -/
  marks : Marks
  deriving Data

/-- The interface. This is data. -/
public structure Iface where
  /-- the UDP socket -/
  udp : UInt64
  /-- the device -/
  dev : UInt64
  /-- the descriptor of `/dev/urandom` -/
  rand : UInt64
  /-- the static private key -/
  priv : Arr (Secret UInt8) 32
  /-- the static public key -/
  pub : Arr UInt8 32
  /-- the rotating secret for responder cookie sealing -/
  cookieSecret : Arr (Secret UInt8) 32
  /-- when `cookieSecret` was last rotated (ms) -/
  cookieSecretAt : UInt64
  /-- start of the current 1-second initiation rate window (ms) -/
  loadWindowAt : UInt64
  /-- initiations received in the current 1-second window -/
  loadCount : UInt64
  /-- the number of peers of the configuration, the first slots of the table -/
  peers : UInt64
  /-- the limits of a session -/
  limits : Limits
  /-- the time, in milliseconds, read at the start of the step -/
  now : UInt64
  /-- the number of datagrams received -/
  recvs : UInt64
  /-- the networks of every peer -/
  routes : Routes
  deriving Data

/-- The datagram received. This is data. -/
public structure Rx where
  /-- the latest datagram received, whose first byte the monitor reads -/
  datagram : Arr UInt8 2048
  /-- the address of its sender -/
  src : Arr UInt8 16
  deriving Data

/-- The buffers. This is data. -/
public structure Bufs where
  /-- the transport message being sent -/
  out : Arr UInt8 2048
  /-- the packet read from or written to the device -/
  pkt : Arr UInt8 2048
  /-- the handshake message being sent -/
  hs : Arr UInt8 256
  /-- the records of `poll`, for the socket and the device -/
  fds : Arr UInt8 16
  /-- the keys a response derived -/
  keys : KeyPair
  /-- the random bytes of a handshake message -/
  rnd : Arr UInt8 64
  /-- the initiation being answered -/
  init : Init
  /-- the latest packet read from the device that no session could carry, kept to send once one
  can -/
  held : Arr UInt8 2048
  /-- the length of the packet in `held`, or 0 when none is kept -/
  heldLen : UInt64
  /-- the slot of the peer the packet in `held` is for -/
  heldFor : UInt64
  deriving Data

/-- What the program reads as it starts. This is data. -/
public structure Input where
  /-- the command line -/
  line : Arr UInt8 4096
  /-- the configuration's text -/
  text : Arr UInt8 textSize
  /-- the configuration -/
  conf : Conf
  deriving Data

/-- The root of `wg`. This is data. -/
public structure WgRoot where
  /-- the interface -/
  iface : Iface
  /-- the peers, by slot -/
  peers : Arr Peer 16
  /-- the secret keys of each peer, by slot -/
  peerKeys : Arr PeerKeys 16
  /-- the datagram received -/
  rx : Rx
  /-- the buffers -/
  bufs : Bufs
  /-- what the program reads as it starts -/
  input : Input
  deriving Data

/-- The peer's state in the monitor that `m` holds. -/
@[expose]
public def Mon.phase (m : Mon) : PeerPhase :=
  ⟨m.pending, m.sentAt.toNat, m.responded, m.live, m.next.toNat⟩

/-- What the monitor knows of the datagrams received, from the interface's count and the first
byte of the latest datagram. -/
@[expose]
public def ctxOf (iface : Iface) (rx : Rx) : Ctx :=
  ⟨iface.recvs.toNat, rx.datagram[0].toNat⟩

/-- The session `s` is used only after the monitor `m` has seen it start, with a counter the
monitor allows. -/
@[expose]
public def Session.Covers (s : Session) (m : Mon) : Prop :=
  s.valid = true → m.live = true ∧ m.next.toNat ≤ s.sendNext.toNat

/-- The peer's progress is consistent with the monitor: the current session is used only after
the monitor has seen it start, with a counter the monitor allows. -/
@[expose]
public def Peer.Inv (p : Peer) : Prop :=
  p.cur.Covers p.mon

/-- The interface's datagram count, routing table, and peer count are unchanged. -/
@[expose]
public def IfaceFrame (iface iface' : Iface) : Prop :=
  iface'.recvs = iface.recvs ∧ iface'.routes = iface.routes ∧ iface'.peers = iface.peers

/-- One-peer monitor step stating that `peer'` preserves `Peer.Inv`, the peer monitor `peerMon slot`
transitions from `peer.mon.phase` to `peer'.mon.phase` over `events`, and `marks.stamp` is
preserved. -/
@[expose]
public def PeerMonStep (iface : Iface) (rx : Rx) (slot : Nat) (peer peer' : Peer)
    (events : List Event) : Prop :=
  peer'.Inv ∧
    (peerMon slot (ctxOf iface rx)).run peer.mon.phase events = some peer'.mon.phase ∧
    peer'.marks.stamp = peer.marks.stamp

/-- One-peer monitor step independent of `rx`, preserving `Peer.Inv`, advancing `peerMon slot c`
for every context `c` with `c.recvs = iface.recvs`, emitting no TUN writes, and preserving
`marks.stamp`. This is proof-only evidence. -/
public structure PeerMonNoRxStep (iface : Iface) (slot : Nat) (peer peer' : Peer)
    (events : List Event) : Prop where
  /-- the updated peer satisfies `Peer.Inv` -/
  inv : peer'.Inv
  /-- `peerMon slot c` advances from `peer.mon.phase` to `peer'.mon.phase` for any matching `c` -/
  run :
    ∀ c,
      c.recvs = iface.recvs.toNat →
        (peerMon slot c).run peer.mon.phase events = some peer'.mon.phase
  /-- no event in `events` writes to the TUN device -/
  noTun : ∀ e ∈ events, NoTunWrite e
  /-- the peer's latest handshake timestamp is unchanged -/
  stampEq : peer'.marks.stamp = peer.marks.stamp

/-- An empty event list with an unchanged peer satisfies `PeerMonNoRxStep` whenever `peer.Inv`
holds. Proved by unfolding `Trace.Monitor.run_nil`. -/
public theorem PeerMonNoRxStep.nil {iface : Iface} {slot : Nat} {peer : Peer} (hinv : peer.Inv) :
    PeerMonNoRxStep iface slot peer peer [] :=
  ⟨hinv, fun _ _ => rfl, fun _ h => absurd h (List.not_mem_nil), rfl⟩

/-- `Exact` for a `Unit` return type with no mutable outputs. Proved by `Subsingleton.elim`. -/
public theorem exact_unit {f : Unit → Core.Val × List Core.Val} : Effect.Exact f := fun a b _ =>
  Subsingleton.elim a b

/-- `Exact` for a single `Data`-encoded return value with no mutable outputs. Proved by
injectivity of `Data.toVal`. -/
public theorem exact_nil {α : Type} [Data α] [Data.Inj α] :
    Effect.Exact (fun b : α => (Data.toVal b, ([] : List Core.Val))) := by
  intro a b h
  simp only [Prod.mk.injEq, and_true, Data.toVal_inj] at h
  exact h

/-- `Exact` for one return value and one mutable output. Proved by `Prod.ext` and injectivity of
`Data.toVal`. -/
public theorem exact_1 {α β : Type} [Data α] [Data.Inj α] [Data β] [Data.Inj β] :
    Effect.Exact (fun b : α × β => (Data.toVal b.1, [Data.toVal b.2])) := by
  intro a b h
  simp only [Prod.mk.injEq, List.cons.injEq, and_true, Data.toVal_inj] at h
  exact Prod.ext h.1 h.2

/-- Prepending one `Data`-encoded mutable output preserves `Exact`. Proved by applying `hf` to the
tail and `Data.toVal_inj` to the head. -/
public theorem exact_pair {α β γ : Type} [Data β] [Data.Inj β]
    {f : α × γ → Core.Val × List Core.Val} (hf : Effect.Exact f) :
    Effect.Exact
      (fun b : α × β × γ => ((f (b.1, b.2.2)).1, Data.toVal b.2.1 :: (f (b.1, b.2.2)).2)) := by
  intro a b h
  simp only [Prod.mk.injEq, List.cons.injEq, Data.toVal_inj] at h
  have hfg : (a.1, a.2.2) = (b.1, b.2.2) := hf (a.1, a.2.2) (b.1, b.2.2) (Prod.ext h.1 h.2.2)
  exact Prod.ext (Prod.mk.inj hfg).1 (Prod.ext h.2.1 (Prod.mk.inj hfg).2)

/-- A peer's current, previous, and next session slots and monitor state are unchanged. -/
@[expose]
public def PeerSessionsUnchanged (peer' peer : Peer) : Prop :=
  peer'.cur = peer.cur ∧ peer'.prev = peer.prev ∧ peer'.next = peer.next ∧ peer'.mon = peer.mon

/-- A session's validity, send counter, and creation time are preserved. -/
@[expose]
public def SessionFrame (s s' : Session) : Prop :=
  s'.valid = s.valid ∧ s'.sendNext = s.sendNext ∧ s'.born = s.born

/-- All nine secret key arrays in `pkeys` are zeroed. -/
@[expose]
public def PeerKeysZeroed (pkeys : PeerKeys) : Prop :=
  ∀ j (h : j < 32),
    pkeys.psk[j] = 0 ∧
      pkeys.eph[j] = 0 ∧
      pkeys.ck[j] = 0 ∧
      pkeys.curSend[j] = 0 ∧
      pkeys.curRecv[j] = 0 ∧
      pkeys.prevSend[j] = 0 ∧ pkeys.prevRecv[j] = 0 ∧ pkeys.nextSend[j] = 0 ∧ pkeys.nextRecv[j] = 0

/-! ## Reading bytes -/

-- The little-endian number of the four bytes at `pos` of `d`.
set_option mp.autoProve false in
public mp def le32At (d : &Arr UInt8 2048) (pos : usize) requires pos + 4 ≤ 2048 : UInt64 :=
  d[pos].toUInt64 ||| (d[pos + 1].toUInt64 <<< 8) ||| (d[pos + 2].toUInt64 <<< 16) |||
    (d[pos + 3].toUInt64 <<< 24)

mp prove le32At by
  mp_vcgen
  all_goals
    try
      simp only [le32At.Pre, le32At.Post, UInt64.reduceToNat, Scalar.toNat_u64, Scalar.toNat_usize,
        Scalar.bound_usize, sizeMax] at *
  all_goals try exact True.intro
  all_goals omega

-- The little-endian number of the eight bytes at `pos` of `d`.
set_option mp.autoProve false in
public mp def le64At (d : &Arr UInt8 2048) (pos : usize) requires pos + 8 ≤ 2048 : UInt64 :=
  le32At (&d) pos ||| (le32At (&d) (pos + 4) <<< 32)

mp prove le64At by
  mp_vcgen
  all_goals
    try
      simp only [le64At.Pre, le64At.Post, le32At.Pre, UInt64.reduceToNat, Scalar.toNat_u64,
        Scalar.toNat_usize, Scalar.bound_usize, sizeMax] at *
  all_goals try exact True.intro
  all_goals omega

-- The little-endian number of the eight bytes at `pos` of `d`.
set_option mp.autoProve false in
mp def le64At16 (d : &Arr UInt8 16) (pos : usize) requires pos + 8 ≤ 16 : UInt64 :=
  d[pos].toUInt64 ||| (d[pos + 1].toUInt64 <<< 8) ||| (d[pos + 2].toUInt64 <<< 16) |||
    (d[pos + 3].toUInt64 <<< 24) |||
    (d[pos + 4].toUInt64 <<< 32) |||
    (d[pos + 5].toUInt64 <<< 40) |||
    (d[pos + 6].toUInt64 <<< 48) |||
    (d[pos + 7].toUInt64 <<< 56)

mp prove le64At16 by
  mp_vcgen
  all_goals
    try
      simp only [le64At16.Pre, le64At16.Post, UInt64.reduceToNat, Scalar.toNat_u64,
        Scalar.toNat_usize, Scalar.bound_usize, sizeMax] at *
  all_goals try exact True.intro
  all_goals omega

-- The TAI64N timestamp of the `timespec` `tsp`, its seconds and nanoseconds as little-endian
-- words: the seconds plus `2^62 + 10` in eight big-endian bytes, then the nanoseconds in four.
set_option mp.autoProve false in
public mp def tai64n (tsp : &Arr UInt8 16) (ts : &mut Arr UInt8 12) : Unit := do
  let secs := le64At16 (&tsp) 0
  let nsec := le64At16 (&tsp) 8
  let t := secs +% 0x400000000000000a
  ts :=
    #v[lowByte (t >>> 56), lowByte (t >>> 48), lowByte (t >>> 40), lowByte (t >>> 32),
      lowByte (t >>> 24), lowByte (t >>> 16), lowByte (t >>> 8), lowByte t, lowByte (nsec >>> 24),
      lowByte (nsec >>> 16), lowByte (nsec >>> 8), lowByte nsec]

mp prove tai64n by
  mp_vcgen
  all_goals
    try
      simp only [tai64n.Pre, tai64n.Post, le64At16.Pre, lowByte.Pre, UInt64.reduceToNat,
        Scalar.toNat_u64] at *
  all_goals try exact True.intro
  all_goals omega

/-! ## The clock and randomness -/

/-- Reading a clock or a file, polling, or opening and setting up a descriptor neither sends nor
receives a datagram nor starts a session. -/
theorem quiet_cfn {e : Event} {name : String} (h : e.call.name = .cfn name)
    (other : name ≠ "mp_recvfrom") (other' : name ≠ "mp_send") : Quiet e :=
  quiet_of_name (by simp [h, other']) (by simp [h, other]) (by simp [h])

-- Read the clock `clock` into the `timespec` `tsp`: false when it cannot be read.
attribute [local grind =] Quiet Trace.always_append Trace.always_cons in
attribute [local grind .] Trace.always_nil in
attribute [local grind =] NoTunWrite Trace.always_append Trace.always_cons in
attribute [local grind .] Trace.always_nil in
public mp def readTimespec (clock : UInt64) (tsp : &mut Arr UInt8 16) ensures
  Trace.Always Quiet events ∧ Trace.Always NoTunWrite events : Bool := do
  tsp := .replicate 16 0
  return clockGet clock (&mut tsp[0...<16]) == 0

-- The time of the monotonic clock in milliseconds: false, with the time as it was, when it cannot
-- be read.
public mp def readClock (now : &mut UInt64) ensures
  Trace.Always Quiet events ∧ Trace.Always NoTunWrite events : Bool := do
  let mut tsp : Arr UInt8 16 := .replicate _ 0
  if !readTimespec 1 (&mut tsp) then
    return false
  now := le64At16 (&tsp) 0 *% 1000 +% le64At16 (&tsp) 8 / 1000000
  return true

-- Read `len` random bytes, at most 64, into the front of `out`: false when they cannot be read.
attribute [local grind =] Quiet NoTunWrite Trace.always_append Trace.always_cons in
attribute [local grind .] Trace.always_nil in
public mp def readRandom (rand : UInt64) (out : &mut Arr UInt8 64) (len : usize) requires
  len ≤ 64 ensures Trace.Always Quiet events ∧ Trace.Always NoTunWrite events : Bool := do
  return fdRead rand (&mut out[0...<len]) == len.toInt64

/-! ## Messages -/

-- The decimal digits of `v` at the end of `out`: the position of the first.
set_option mp.autoProve false in
public mp def decimal (v : UInt64) (out : &mut Arr UInt8 20) ensures result < 20 : usize := do
  let mut rest := v
  let mut first : usize := 19
  for k in 0...<20
      invariant _ _ => first' < 20 do
    out[19 - k] := lowByte (48 +% rest % 10)
    if rest != 0 || k == 0 then
      first := 19 - k
    rest := rest / 10
  return first

mp prove decimal by
  mp_vcgen
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals
    try
      simp only [decimal.Pre, decimal.Post, lowByte.Pre, UInt64.reduceToNat, Scalar.toNat_u64,
        Scalar.toNat_usize, Nat.not_le] at *
  all_goals try exact True.intro
  all_goals omega

-- Write `lead`, the number `v` and a newline to the descriptor `fd`.
set_option mp.autoProve false in
public mp def report (fd : UInt64) (lead : &[UInt8]) (v : UInt64) requires lead.len ≤ 40 : Unit :=
  do
  let mut buf : Arr UInt8 64 := .replicate _ 0
  for i in 0...<min lead.len 40 do
    buf[i] := lead[i]
  let mut digits : Arr UInt8 20 := .replicate _ 0
  let first := decimal v (&mut digits)
  let mut pos := lead.len
  for k in 0...<20
      invariant pref _ => pos' ≤ lead.len + pref.length do
    if first ≤ k then
      buf[pos] := digits[k]
      pos := pos + 1
  buf[pos] := '\n'
  let _ := fdWrite fd (&buf[0...<pos + 1])

mp prove report by
  intro ctx meets world
  have h_fdWrite := fdWrite.triple ctx
  mp_vcgen [h_fdWrite]
  all_goals try clear h_fdWrite meets
  all_goals try exact fun _ _ _ => True
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals
    mp_split_hyps
    try
      simp only [report.Pre, report.Post, decimal.Post, Slice.len, length_range_usize,
        Scalar.toNat_usize, Scalar.bound_usize, sizeMax, List.length_append, List.length_cons,
        List.length_nil] at *
  all_goals try exact True.intro
  all_goals try omega
  all_goals grind

-- Print `wg: ` followed by `what` on standard error and exit with `status`.
set_option mp.autoProve false in
public mp def fail (what : &[UInt8]) (status : UInt64) requires what.len ≤ 59 ensures
  Trace.Always Quiet events ∧ Trace.Always NoTunWrite events : Unit := do
  let mut buf : Arr UInt8 64 := "wg: " ++ .replicate _ 0
  for i in 0...<min what.len 59 do
    buf[4 + i] := what[i]
  buf[4 + what.len] := '\n'
  -- the first byte, `w`, stated again for the monitor
  buf[0] := 'w'
  let _ := fdWrite 2 (&buf[0...<5 + what.len])
  let _ := sysExit status

mp prove fail by
  intro ctx meets world
  have h_fdWrite := fdWrite.triple ctx
  have h_sysExit := sysExit.triple ctx
  mp_vcgen [h_fdWrite, h_sysExit]
  all_goals try clear h_fdWrite h_sysExit meets
  all_goals try exact fun _ _ _ => True
  all_goals
    mp_split_hyps
    try simp only [fail.Pre, fail.Post, Slice.len, Scalar.toNat_usize] at *
  all_goals try exact True.intro
  all_goals try omega
  all_goals
    grind [Quiet, NoTunWrite, startsSession, Trace.always_append, Trace.always_cons,
      Trace.always_nil]

/-! ## Zeroization -/

-- Zeroize a session key pair.
set_option mp.autoProve false in
public mp def zeroizeKeyPair (kp : &mut KeyPair) ensures
  ∀ j (h : j < 32), kp'.send[j] = 0 ∧ kp'.recv[j] = 0 : Unit := do
  zeroizeKey (&mut kp.send)
  zeroizeKey (&mut kp.recv)

mp prove zeroizeKeyPair by
  mp_vcgen
  all_goals try exact True.intro
  all_goals
    simp only [zeroizeKeyPair.Post, zeroizeKey.Post] at *
    simp_all

-- Zeroize a session and mark it invalid.
set_option mp.autoProve false in
public mp def zeroizeSession (s : &mut Session) (kp : &mut KeyPair) ensures
  s'.valid = false ∧ ∀ j (h : j < 32), kp'.send[j] = 0 ∧ kp'.recv[j] = 0 : Unit := do
  s.valid := false
  zeroizeKeyPair (&mut kp)

mp prove zeroizeSession by
  mp_vcgen
  all_goals try exact True.intro
  all_goals
    simp only [zeroizeSession.Post, zeroizeKeyPair.Post] at *
    simp_all

-- Zeroize a handshake in progress and mark it inactive.
set_option mp.autoProve false in
public mp def zeroizeHandshake (hs : &mut Handshake) (eph ck : &mut Arr (Secret UInt8) 32) ensures
  hs'.active = false ∧ ∀ j (h : j < 32), eph'[j] = 0 ∧ ck'[j] = 0 : Unit := do
  hs.active := false
  hs.retry := false
  zeroizeKey (&mut eph)
  zeroizeKey (&mut ck)

mp prove zeroizeHandshake by
  mp_vcgen
  all_goals try exact True.intro
  all_goals
    simp only [zeroizeHandshake.Post, zeroizeKey.Post] at *
    simp_all

-- Zeroize all secret keys of one peer.
set_option mp.autoProve false in
public mp def zeroizePeerKeys (pkeys : &mut (Secret PeerKeys)) ensures PeerKeysZeroed pkeys' :
  Unit := do
  zeroizeKey (&mut pkeys.psk)
  zeroizeKey (&mut pkeys.eph)
  zeroizeKey (&mut pkeys.ck)
  zeroizeKey (&mut pkeys.curSend)
  zeroizeKey (&mut pkeys.curRecv)
  zeroizeKey (&mut pkeys.prevSend)
  zeroizeKey (&mut pkeys.prevRecv)
  zeroizeKey (&mut pkeys.nextSend)
  zeroizeKey (&mut pkeys.nextRecv)

mp prove zeroizePeerKeys by
  mp_vcgen
  all_goals try exact True.intro
  all_goals
    simp only [zeroizePeerKeys.Post, PeerKeysZeroed, zeroizeKey.Post] at *
    simp_all

end Millipede.Examples.Wg

mp unit
