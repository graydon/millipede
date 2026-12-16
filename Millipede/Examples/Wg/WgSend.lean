module

public import Millipede.Examples.Wg.WgTransport
public import Millipede.Examples.Wg.WgCookie
public import Millipede.Examples.Wg.WgIo

/-!
# What the WireGuard peer sends

The functions of this module send the messages of one peer: a transport message in its current
session, an initiation, and the line `session PP R N` that starts a session. A datagram goes out
through `mp_send`, a C function of `scripts/examples/sys.c` that calls `sendto` with the first 16
bytes of its last slice as the address and leaves the slice's 17th byte, the peer's slot, for the
monitor, which reads it as the peer the datagram goes to.

Each function states in its contract the run of the peer's monitor `peerMon` of
`Examples/Wg/WgProto.lean` over its events, from the state `mon` holds before it to the state it holds
after it, and that the peer stays consistent with the monitor, `Peer.Inv`. A transport message
counts its counter in the session and in `mon` together, so the counters of one session strictly
increase, and an initiation notes in `mon` the number of datagrams received before it.
-/

set_option experimental.vcgen true
set_option mp.constantTime true

namespace Millipede.Examples.Wg

open Millipede Millipede.Lib Millipede.Lib.Sys Millipede.Lib.Args Millipede.Examples.X25519

/- `sendto(fd, msg, msg.len, 0, dest, 16)`: the number of bytes sent. `dest` is a `sockaddr_in`
followed by one byte, the slot of the peer the datagram goes to, which only the monitor reads. -/
mp extern c "mp_send" sendTo (fd : UInt64) (msg : &[UInt8]) (dest : &[UInt8])
  stack 16 cost 64 : usize

/-- The last of the bytes of a message followed by those of a buffer of 17 is the buffer's last. -/
theorem getLastD_append_17 (l : List UInt8) (v : Vector UInt8 17) :
    (l ++ v.toList).getLastD 0 = v[16] := by
  rcases v with ⟨⟨m⟩, h⟩
  have hm : m ≠ [] := by rintro rfl; simp at h
  simp only [Vector.toList_mk, List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]
  simp at h
  simp [h]

/-- A byte whose number is `x` modulo 256, for `x` below 256, is `x`. -/
theorem toNat_of_mod {r : UInt8} {x : Nat} (h : r.toNat = x % 256) (lt : x < 256) :
    r.toNat = x := by
  omega

-- The 16 bytes of `addr` followed by the slot `slot`.
set_option mp.autoProve false in
mp def destOf (addr : &Arr UInt8 16) (slot : UInt64) (dest : &mut Arr UInt8 17)
    ensures dest'[16] = UInt8.ofNat slot : Unit := do
  for i in 0...<16 do
    dest[i] := addr[i]
  dest[16] := lowByte slot

mp prove destOf by
  mp_vcgen
  all_goals try exact fun _ _ _ => True
  all_goals try have := Range.bounds_of_split ‹_ = _ ++ _ :: _›
  all_goals
    (try simp only [destOf.Pre, destOf.Post, lowByte.Pre, lowByte.Post, Scalar.toNat_usize] at *)
    first | done | exact True.intro | omega | grind

-- Send the first `len` bytes of `out` on `fd` to `addr`, for the peer in slot `slot`, in one event
-- whose first 16 bytes are those of `out`.
set_option mp.autoProve false in
mp def sendOut (fd : UInt64) (out : &Arr UInt8 2048) (len : usize) (addr : &Arr UInt8 16)
    (slot : UInt64) requires 16 ≤ len ∧ len ≤ 2048
    ensures ∃ e, events = [e] ∧ e.call.name = sendName ∧
      e.call.bytesIn.take 16 = out.toList.take 16 ∧ tagOf e = slot % 256 : usize := do
  let mut dest : Arr UInt8 17 := .replicate _ 0
  destOf (&addr) slot (&mut dest)
  return sendTo fd (&out[0...<len]) (&dest[0...<17])

mp prove sendOut by
  intro ctx meets world
  have h_sendTo := sendTo.triple ctx
  mp_vcgen [h_sendTo]
  all_goals try clear h_sendTo meets
  all_goals
    mp_split_hyps
    (try simp only [sendOut.Pre, sendOut.Post, destOf.Pre, destOf.Post, sizeMax] at *)
    first | done | exact True.intro | omega |
      grind [take_take_append, getLastD_append_17, tagOf]

-- Send the handshake message in the first `len` bytes of `msg` on `fd` to `addr`, for the peer in
-- slot `slot`, in one event whose first 16 bytes are those of `msg`.
set_option mp.autoProve false in
mp def sendHs (fd : UInt64) (msg : &Arr UInt8 256) (len : usize) (addr : &Arr UInt8 16)
    (slot : UInt64) requires 16 ≤ len ∧ len ≤ 256
    ensures ∃ e, events = [e] ∧ e.call.name = sendName ∧
      e.call.bytesIn.take 16 = msg.toList.take 16 ∧ tagOf e = slot % 256 : usize := do
  let mut dest : Arr UInt8 17 := .replicate _ 0
  destOf (&addr) slot (&mut dest)
  return sendTo fd (&msg[0...<len]) (&dest[0...<17])

mp prove sendHs by
  intro ctx meets world
  have h_sendTo := sendTo.triple ctx
  mp_vcgen [h_sendTo]
  all_goals try clear h_sendTo meets
  all_goals
    mp_split_hyps
    (try simp only [sendHs.Pre, sendHs.Post, destOf.Pre, destOf.Post, sizeMax] at *)
    first | done | exact True.intro | omega |
      grind [take_take_append, getLastD_append_17, tagOf]

/-- The bytes at 8 and 9 and 11 of a line of at least 12 bytes. -/
theorem getD_take_lt {l : List UInt8} {n k : Nat} (h : k < n) :
    (l.take n).getD k 0 = l.getD k 0 := by
  simp [List.getD_eq_getElem?_getD, h]

-- Write `session PP R N` to standard output, where `PP` is the slot `slot` in two digits, `R` the
-- role `role` and `N` the count `count`: the event at which the monitor starts a session.
set_option mp.autoProve false in
public mp def logSession (slot : UInt64) (role : UInt8) (count : UInt64) requires slot < 100
    ensures ∃ e, events = [e] ∧ e.call.name = .syscall 1 ∧ startsSession e = true ∧
      peerOfLine e = slot ∧ roleOf e = role : Unit := do
  let mut buf : Arr UInt8 40 := #b"session \x00\x00 \x00 " ++ .replicate _ 0
  let mut digits : Arr UInt8 20 := .replicate _ 0
  let first := decimal count (&mut digits)
  let mut pos : usize := 13
  for k in 0...<20 invariant pref _ => 13 ≤ pos' ∧ pos' ≤ 13 + pref.length do
    if first ≤ k then
      buf[pos] := digits[k]
      pos := pos + 1
  buf[pos] := '\n'
  -- the bytes the monitor reads, stated again just before the write
  buf[0] := 's'
  buf[8] := lowByte (48 + slot / 10)
  buf[9] := lowByte (48 + slot % 10)
  buf[11] := role
  let _ := fdWrite 1 (&buf[0...<pos + 1])

mp prove logSession by
  intro ctx meets world
  have h_fdWrite := fdWrite.triple ctx
  mp_vcgen [h_fdWrite]
  all_goals try clear h_fdWrite meets
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals
    mp_split_hyps
    (try simp only [logSession.Pre, logSession.Post, decimal.Pre, decimal.Post, lowByte.Pre,
      lowByte.Post, length_range_usize, UInt64.reduceToNat, Scalar.toNat_u64, Scalar.toNat_usize,
      Scalar.bound_u64, Scalar.bound_usize, sizeMax, List.length_append, List.length_cons,
      List.length_nil, List.drop_zero, Nat.sub_zero] at *)
    first | done | exact True.intro | omega |
      grind (gen := 24) [startsSession, peerOfLine, roleOf, byteAt, getD_take_lt]

/-! ## Transport messages -/

-- Zero the bytes of `pkt` after its first `len` up to the next multiple of 16: that multiple.
set_option mp.autoProve false in
mp def pad (pkt : &mut Arr UInt8 2048) (len : usize) requires len ≤ 2000
    ensures len ≤ result ∧ result ≤ 2000 : usize := do
  let padded := (len + 15) / 16 * 16
  for k in 0...<16 do
    if len + k < padded then
      pkt[len + k] := 0
  return padded

mp prove pad by
  mp_vcgen
  all_goals try exact fun _ _ _ => True
  all_goals try have := Range.bounds_of_split ‹_ = _ ++ _ :: _›
  all_goals
    (try simp only [pad.Pre, pad.Post, Scalar.toNat_usize, Scalar.bound_usize, sizeMax] at *)
    first | done | exact True.intro | omega

-- Seal the first `len` bytes of `pkt` as the next transport message of the session `s` into
-- `out`: its length, or 0 when it does not fit.
set_option mp.autoProve false in
mp def sealPacket (s : &Session) (pkt : &Arr UInt8 2048) (len : usize) (out : &mut Arr UInt8 2048)
    requires len ≤ 2016
    ensures result = 0 ∨ (32 ≤ result ∧ result ≤ 2048 ∧
      out'.toList.take 16 = header s.remote.toNat s.sendNext.toNat) : usize := do
  return sealData (&s.keys.send) s.remote s.sendNext (&pkt[0...<len]) (&mut out)

mp prove sealPacket by
  mp_vcgen
  all_goals
    mp_split_hyps
    (try simp only [sealPacket.Pre, sealPacket.Post, sealData.Pre, sealData.Post, sizeMax] at *)
    first | done | exact True.intro | omega | grind

-- Send the transport message of `n` bytes in `out`, sealed in the session `s` with its next
-- counter, on `fd` to `addr` for the peer in slot `slot`, and count it in `s` and in the monitor's
-- state `mon`.
set_option mp.autoProve false in
mp def sendCounted (fd : UInt64) (out : &Arr UInt8 2048) (n : usize) (addr : &Arr UInt8 16)
    (slot : UInt64) (s : &mut Session) (mon : &mut Mon)
    requires 16 ≤ n ∧ n ≤ 2048 ∧ slot < 16 ∧
      out.toList.take 16 = header s.remote.toNat s.sendNext.toNat ∧
      s.valid = true ∧ s.Covers mon ∧ s.sendNext.toNat < rejectAfterMessages
    ensures s'.Covers mon' ∧ s'.valid = s.valid ∧ mon'.pending = mon.pending ∧
      mon'.sentAt = mon.sentAt ∧ mon'.responded = mon.responded ∧
      ∀ c, (peerMon slot c).run mon.phase events = some mon'.phase : Unit := do
  let c := s.sendNext
  let _ := sendOut fd (&out) n (&addr) slot
  mon.next := c + 1
  s.sendNext := c + 1

mp prove sendCounted by
  intro ctx meets world
  have h_sendOut := fun fd out len addr slot w =>
    Millipede.Effect.call_triple
      (meets "_private.Millipede.Examples.Wg.WgSend.0.Millipede.Examples.Wg.sendOut" sendOut.coreSpec
        (by simp [sendCounted.specs]))
      (by intro _ _ h; simp only [Prod.mk.injEq, and_true, Millipede.Data.toVal_inj] at h; exact h)
      (fd, out, len, addr, slot) w
  dsimp only at h_sendOut
  mp_vcgen [h_sendOut]
  all_goals try clear h_sendOut meets
  all_goals
    mp_admitted_args
    mp_split_hyps
    (try simp (disch := mp_admits_disch) only [↓ Millipede.Data.admits_of_fits,
      Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList, Millipede.Core.Ty.admitsPassed,
      Millipede.Data.toVal_usize, sendCounted.sig, sendOut.sig] at *)
    (try simp only [sendCounted.Pre, sendCounted.Post, sendOut.Pre, sendOut.Post,
      UInt64.reduceToNat, Scalar.toNat_u64] at *)
    first | done | exact True.intro | omega |
      grind [Mon.phase, Session.Covers, kindOf, counterOf, decodeLE_header_u64, sendStep]

-- Whether the session `s` may still send: it holds keys that have sent fewer than
-- `rejectAfterMessages` messages and are younger than 180 seconds.
set_option mp.autoProve false in
public mp def canSend (iface : &Iface) (s : &Session)
    ensures result = true → s.valid = true ∧ s.sendNext.toNat < rejectAfterMessages : Bool := do
  return s.valid && s.sendNext < 0xFFFFFFFFFFFFDFFF && iface.now -% s.born < 180000

mp prove canSend by
  mp_vcgen
  all_goals
    (try simp only [canSend.Pre, canSend.Post] at *)
    first | done | exact True.intro | omega | grind

-- Note in `timers` a message sent in the session `s`, and ask for a new handshake when the session
-- has sent `rekeyAfterMessages` messages or is `rekeyAfterTime` old.
set_option mp.autoProve false in
mp def noteSent (iface : &Iface) (s : &Session) (timers : &mut Timers) : Unit := do
  timers.lastSent := iface.now
  timers.keepaliveDue := false
  if s.sendNext ≥ iface.limits.rekeyAfterMessages ||
      iface.now -% s.born ≥ iface.limits.rekeyAfterTime then
    timers.wantHandshake := true

mp prove noteSent by
  mp_vcgen
  all_goals
    (try simp only [noteSent.Pre, noteSent.Post] at *)
    first | done | exact True.intro | omega

-- Send the first `len` bytes of `bufs.pkt` as the next transport message of the current session of
-- the peer in slot `slot`: false, after asking for a new handshake, when there is no session, or
-- its keys are too old or have sent too many messages.
set_option mp.autoProve false in
public mp def sendData (iface : &Iface) (slot : UInt64) (peer : &mut Peer) (bufs : &mut Bufs) (len : usize)
    requires len ≤ 2000 ∧ slot < 16 ∧ peer.Inv
    ensures peer'.Inv ∧ ∀ c, (peerMon slot c).run peer.mon.phase events =
      some peer'.mon.phase : Bool := do
  if !canSend (&iface) (&peer.cur) then
    peer.timers.wantHandshake := true
    return false
  let padded := pad (&mut bufs.pkt) len
  let n := sealPacket (&peer.cur) (&bufs.pkt) padded (&mut bufs.out)
  if n == 0 then
    return false
  sendCounted iface.udp (&bufs.out) n (&peer.conf.endpoint) slot (&mut peer.cur) (&mut peer.mon)
  noteSent (&iface) (&peer.cur) (&mut peer.timers)
  return true

mp prove sendData by
  intro ctx meets world
  have h_sendCounted := fun fd out n addr slot s mon w =>
    Millipede.Effect.call_triple
      (meets "_private.Millipede.Examples.Wg.WgSend.0.Millipede.Examples.Wg.sendCounted"
        sendCounted.coreSpec (by simp [sendData.specs]))
      (by intro _ _ h
          simp only [Prod.mk.injEq, List.cons.injEq, and_true, true_and,
            Millipede.Data.toVal_inj] at h
          simp [Prod.ext_iff, h])
      (fd, out, n, addr, slot, s, mon) w
  dsimp only at h_sendCounted
  mp_vcgen [h_sendCounted]
  all_goals try clear h_sendCounted meets
  all_goals
    mp_admitted_args
    mp_split_hyps
    have := Millipede.Effect.pow_bits_ge ctx.width
    (try simp (disch := mp_admits_disch) only [↓ Millipede.Data.admits_of_fits,
      Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList, Millipede.Core.Ty.admitsPassed,
      Millipede.Core.Ty.admits, Millipede.Core.Scalar.size, Bool.and_eq_true,
      Millipede.Data.toVal_usize, sendData.sig, sendCounted.sig] at *)
    (try simp only [sendData.Pre, sendData.Post, canSend.Pre, canSend.Post, pad.Pre, pad.Post,
      sealPacket.Pre, sealPacket.Post, sendCounted.Pre, sendCounted.Post, noteSent.Pre,
      noteSent.Post, Peer.Inv] at *)
    (try mp_split_hyps)
    first | done | exact True.intro | omega |
      (refine ⟨[], (List.append_nil world).symm, ?_⟩; simp_all) |
      grind [Peer.Inv]

/-! ## Initiations -/

-- Take the first 32 bytes of `rnd` as the ephemeral key `eph`.
set_option mp.autoProve false in
public mp def takeEph (eph : &mut Arr UInt8 32) (rnd : &Arr UInt8 64) : Unit := do
  for i in 0...<32 do
    eph[i] := rnd[i]

mp prove takeEph by
  mp_vcgen
  all_goals try exact fun _ _ _ => True
  all_goals try have := Range.bounds_of_split ‹_ = _ ++ _ :: _›
  all_goals
    (try simp only [takeEph.Pre, takeEph.Post, Scalar.toNat_usize] at *)
    first | done | exact True.intro | omega

-- Make a new initiation to the peer of `pc` in `msg`, with a new ephemeral key and index in `hs`
-- from the random bytes read into `rnd`: false, after the exit, when the random bytes or the clock
-- cannot be read or the peer's key is bad.
set_option mp.autoProve false in
mp def prepare (iface : &Iface) (pc : &PeerConf) (hs : &mut Handshake) (rnd : &mut Arr UInt8 64)
    (msg : &mut Arr UInt8 256) ensures hs'.active = hs.active ∧ Trace.Always Quiet events :
    Bool := do
  let gotRandom := readRandom iface.rand (&mut rnd) 37
  let mut tsp : Arr UInt8 16 := .replicate _ 0
  let gotTime := readTimespec 0 (&mut tsp)
  if !gotRandom || !gotTime then
    let what : Arr UInt8 27 := "cannot read random or clock"
    fail (&what[0...<27]) 1
    return false
  let mut ts : Arr UInt8 12 := .replicate _ 0
  tai64n (&tsp) (&mut ts)
  takeEph (&mut hs.eph) (&rnd)
  let sender := rnd[32].toUInt64 ||| (rnd[33].toUInt64 <<< 8) ||| (rnd[34].toUInt64 <<< 16) |||
    (rnd[35].toUInt64 <<< 24)
  if !initiation (&pc.statics) (&iface.priv) (&hs.eph) sender (&ts) (&mut hs.ck) (&mut hs.h)
      (&mut msg) then
    let what : Arr UInt8 12 := "bad peer key"
    fail (&what[0...<12]) 1
    return false
  hs.sender := sender
  return true

mp prove prepare by
  intro ctx meets world
  have h_rand := fun rand out len w =>
    Millipede.Effect.call_triple
      (meets "Millipede.Examples.Wg.readRandom" readRandom.coreSpec (by simp [prepare.specs]))
      (by intro _ _ h
          simp only [Prod.mk.injEq, List.cons.injEq, and_true, Millipede.Data.toVal_inj] at h
          simp [Prod.ext_iff, h])
      (rand, out, len) w
  have h_time := fun clock tsp w =>
    Millipede.Effect.call_triple
      (meets "Millipede.Examples.Wg.readTimespec" readTimespec.coreSpec (by simp [prepare.specs]))
      (by intro _ _ h
          simp only [Prod.mk.injEq, List.cons.injEq, and_true, Millipede.Data.toVal_inj] at h
          simp [Prod.ext_iff, h])
      (clock, tsp) w
  have h_fail := fun what status w =>
    Millipede.Effect.call_triple
      (meets "Millipede.Examples.Wg.fail" fail.coreSpec (by simp [prepare.specs]))
      (by intro a b _; exact Subsingleton.elim a b)
      (what, status) w
  dsimp only at h_rand h_time h_fail
  mp_vcgen [h_rand, h_time, h_fail]
  all_goals try clear h_rand h_time h_fail meets
  all_goals
    mp_admitted_args
    mp_split_hyps
    (try simp (disch := mp_admits_disch) only [↓ Millipede.Data.admits_of_fits,
      ↓ Millipede.Effect.admitsPassed_slice, Millipede.Core.Sig.admitsArgs,
      Millipede.Core.admitsArgList, Millipede.Core.Ty.admitsPassed,
      Millipede.Core.Ty.admits, Millipede.Core.Scalar.size, Bool.and_eq_true,
      Millipede.Data.toVal_usize, Millipede.Effect.lt_pow_bits,
      prepare.sig, readRandom.sig, readTimespec.sig, fail.sig] at *)
    (try simp only [prepare.Pre, prepare.Post, readRandom.Pre, readRandom.Post,
      readTimespec.Pre, readTimespec.Post, fail.Pre, fail.Post, tai64n.Pre, takeEph.Pre,
      initiation.Pre, Slice.len, sizeMax] at *)
    first | done | exact True.intro | omega |
      grind [Quiet, Trace.always_append, Trace.always_cons, Trace.always_nil,
        List.append_nil, List.append_assoc]

-- Send the handshake message of type `kind` in the first `len` bytes of `msg` on `fd` to `addr`,
-- for the peer in slot `slot`, its type, which the message's maker wrote first, stated again for
-- the monitor.
set_option mp.autoProve false in
public mp def sendKind (fd : UInt64) (msg : &mut Arr UInt8 256) (len : usize) (addr : &Arr UInt8 16)
    (slot : UInt64) (kind : UInt8) requires 16 ≤ len ∧ len ≤ 256 ∧ slot < 16
    ensures ∃ e, events = [e] ∧ e.call.name = sendName ∧ kindOf e = kind ∧ tagOf e = slot :
    Unit := do
  msg[0] := kind
  let _ := sendHs fd (&msg) len (&addr) slot

mp prove sendKind by
  intro ctx meets world
  have h_sendHs := fun fd msg len addr slot w =>
    Millipede.Effect.call_triple
      (meets "_private.Millipede.Examples.Wg.WgSend.0.Millipede.Examples.Wg.sendHs" sendHs.coreSpec
        (by simp [sendKind.specs]))
      (by intro _ _ h; simp only [Prod.mk.injEq, and_true, Millipede.Data.toVal_inj] at h; exact h)
      (fd, msg, len, addr, slot) w
  dsimp only at h_sendHs
  mp_vcgen [h_sendHs]
  all_goals try clear h_sendHs meets
  all_goals
    mp_admitted_args
    mp_split_hyps
    (try simp (disch := mp_admits_disch) only [↓ Millipede.Data.admits_of_fits,
      Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList, Millipede.Core.Ty.admitsPassed,
      Millipede.Core.Ty.admits, Millipede.Data.toVal_u8, Millipede.Data.toVal_usize,
      sendKind.sig, sendHs.sig] at *)
    (try simp only [sendKind.Pre, sendKind.Post, sendHs.Pre, sendHs.Post] at *)
    first | done | exact True.intro | omega | grind [kindOf]

/-- The monitor of a peer takes an initiation sent to it by noting the datagrams received. -/
theorem run_init {i : Nat} {c : Ctx} {p : PeerPhase} {e : Event} (name : e.call.name = sendName)
    (kind : kindOf e = 1) (tag : tagOf e = i) :
    (peerMon i c).run p [e] = some { p with pending := true, sentAt := c.recvs } := by
  simp [peerMon, name, kind, tag, sendStep]

-- Keep the first MAC of the initiation in `msg` in `marks`, and give it the second MAC under the
-- cookie in `marks` when one arrived less than 120 seconds before `now`.
set_option mp.autoProve false in
mp def stampMacs (now : UInt64) (marks : &mut Marks) (msg : &mut Arr UInt8 256) : Unit := do
  for i in 0...<16 do
    marks.mac1[i] := msg[116 + i]
  if marks.cookieAt == 0 || now -% marks.cookieAt ≥ 120000 then
    return
  let mut mac2 : Arr UInt8 16 := .replicate _ 0
  mac2Of (&marks.cookie) (&msg[0...<132]) (&mut mac2)
  for i in 0...<16 do
    msg[132 + i] := mac2[i]

mp prove stampMacs by
  mp_vcgen
  all_goals try exact fun _ _ _ => True
  all_goals try have := Range.bounds_of_split ‹_ = _ ++ _ :: _›
  all_goals
    (try simp only [stampMacs.Pre, stampMacs.Post, mac2Of.Pre,
      Scalar.toNat_usize, Scalar.bound_usize, sizeMax] at *)
    first | done | exact True.intro | omega

-- Send a new initiation to the peer of `pc` in slot `slot`, made in `bufs.hs` with the MACs of
-- `marks`, and note it in `hs` and in the monitor's state `mon`, with the number of datagrams
-- received so far.
set_option mp.autoProve false in
mp def sendInitiation (iface : &Iface) (slot : UInt64) (pc : &PeerConf) (hs : &mut Handshake)
    (mon : &mut Mon) (marks : &mut Marks) (bufs : &mut Bufs) requires slot < 16
    ensures mon'.live = mon.live ∧ mon'.next = mon.next ∧ mon'.responded = mon.responded ∧
      ∀ c, c.recvs = iface.recvs.toNat →
        (peerMon slot c).run mon.phase events = some mon'.phase : Unit := do
  if !prepare (&iface) (&pc) (&mut hs) (&mut bufs.rnd) (&mut bufs.hs) then
    return
  stampMacs iface.now (&mut marks) (&mut bufs.hs)
  sendKind iface.udp (&mut bufs.hs) initiationLen (&pc.endpoint) slot 1
  mon.pending := true
  mon.sentAt := iface.recvs
  hs.active := true
  hs.retry := true
  hs.sentAt := iface.now

mp prove sendInitiation by
  intro ctx meets world
  have h_prepare := fun iface pc hs rnd msg w =>
    Millipede.Effect.call_triple
      (meets "_private.Millipede.Examples.Wg.WgSend.0.Millipede.Examples.Wg.prepare" prepare.coreSpec
        (by simp [sendInitiation.specs]))
      (by intro _ _ h
          simp only [Prod.mk.injEq, List.cons.injEq, and_true, Millipede.Data.toVal_inj] at h
          simp [Prod.ext_iff, h])
      (iface, pc, hs, rnd, msg) w
  have h_sendKind := fun fd msg len addr slot kind w =>
    Millipede.Effect.call_triple
      (meets "Millipede.Examples.Wg.sendKind" sendKind.coreSpec (by simp [sendInitiation.specs]))
      (by intro _ _ h
          simp only [Prod.mk.injEq, List.cons.injEq, and_true, Millipede.Data.toVal_inj] at h
          simp [Prod.ext_iff, h])
      (fd, msg, len, addr, slot, kind) w
  dsimp only at h_prepare h_sendKind
  mp_vcgen [h_prepare, h_sendKind]
  all_goals try clear h_prepare h_sendKind meets
  all_goals
    mp_admitted_args
    mp_split_hyps
    (try simp (disch := mp_admits_disch) only [↓ Millipede.Data.admits_of_fits,
      Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList, Millipede.Core.Ty.admitsPassed,
      Millipede.Core.Ty.admits, Millipede.Core.Scalar.size, Bool.and_eq_true,
      Millipede.Data.toVal_usize, Millipede.Effect.lt_pow_bits,
      sendInitiation.sig, prepare.sig, sendKind.sig] at *)
    (try simp only [sendInitiation.Pre, sendInitiation.Post, prepare.Pre, prepare.Post,
      stampMacs.Pre, sendKind.Pre, sendKind.Post] at *)
    first | done | exact True.intro | omega |
      grind [Mon.phase, run_init, List.append_nil, List.append_assoc]

-- Send a new initiation to the peer in slot `slot`, when it has an endpoint to send it to.
set_option mp.autoProve false in
public mp def initiate (iface : &Iface) (slot : UInt64) (peer : &mut Peer) (bufs : &mut Bufs)
    requires slot < 16 ∧ peer.Inv
    ensures peer'.Inv ∧ ∀ c, c.recvs = iface.recvs.toNat →
      (peerMon slot c).run peer.mon.phase events = some peer'.mon.phase : Unit := do
  if peer.conf.endpoint[0] != 2 then
    return
  sendInitiation (&iface) slot (&peer.conf) (&mut peer.hs) (&mut peer.mon) (&mut peer.marks)
    (&mut bufs)
  peer.timers.jitter := bufs.rnd[36].toUInt64

mp prove initiate by
  intro ctx meets world
  have h_sendInitiation := fun iface slot pc hs mon marks bufs w =>
    Millipede.Effect.call_triple
      (meets "_private.Millipede.Examples.Wg.WgSend.0.Millipede.Examples.Wg.sendInitiation"
        sendInitiation.coreSpec (by simp [initiate.specs]))
      (by intro _ _ h
          simp only [Prod.mk.injEq, List.cons.injEq, and_true, true_and,
            Millipede.Data.toVal_inj] at h
          simp [Prod.ext_iff, h])
      (iface, slot, pc, hs, mon, marks, bufs) w
  dsimp only at h_sendInitiation
  mp_vcgen [h_sendInitiation]
  all_goals try clear h_sendInitiation meets
  all_goals
    mp_admitted_args
    mp_split_hyps
    (try simp (disch := mp_admits_disch) only [↓ Millipede.Data.admits_of_fits,
      Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList, Millipede.Core.Ty.admitsPassed,
      Bool.and_eq_true, initiate.sig, sendInitiation.sig] at *)
    (try simp only [initiate.Pre, initiate.Post, sendInitiation.Pre, sendInitiation.Post,
      Peer.Inv, Session.Covers] at *)
    (try mp_split_hyps)
    first | done | exact True.intro | omega |
      (refine ⟨[], (List.append_nil world).symm, ?_⟩; simp_all) |
      grind [Peer.Inv, Session.Covers]

end Millipede.Examples.Wg

mp unit
