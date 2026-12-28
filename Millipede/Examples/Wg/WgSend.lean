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
`Examples/Wg/WgProto.lean` over its events, from the state `mon` holds before it to the state it
holds
after it, and that the peer stays consistent with the monitor, `Peer.Inv`. A transport message
counts its counter in the session and in `mon` together, so the counters of one session strictly
increase, and an initiation notes in `mon` the number of datagrams received before it.
-/

set_option experimental.vcgen true
set_option mp.constantTime true
set_option mp.autoProve false

namespace Millipede.Examples.Wg

open Millipede Millipede.Lib Millipede.Lib.Sys Millipede.Lib.Args Millipede.Lib.Crypto.X25519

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

/-- The bytes at 8 and 9 and 11 of a line of at least 12 bytes. -/
theorem getD_take_lt {l : List UInt8} {n k : Nat} (h : k < n) :
    (l.take n).getD k 0 = l.getD k 0 := by
  simp [List.getD_eq_getElem?_getD, h]

private theorem len_if {n m : Nat} {x l : List UInt8}
    (h : if n = m then x = l else x = List.take n l)
    (hm : l.length = m) (hle : n ≤ m) : x.length = n := by
  split at h <;> simp_all [Nat.min_eq_left hle]

private theorem len_slice_if {n m : Nat} {x l : List UInt8}
    (h : if True ∧ n - 0 = m then x = l else x = List.take (n - 0) (List.drop 0 l))
    (hm : l.length = m) (hle : n ≤ m) : x.length = n := by
  split at h <;> simp_all [Nat.min_eq_left hle]

private theorem take16_slice_if {n m : Nat} {x l : List UInt8}
    (h : if True ∧ n = m then x = l else x = List.take n (List.drop 0 l))
    (hle : 16 ≤ n) : List.take 16 x = List.take 16 l := by
  split at h <;> simp [h, List.take_take, Nat.min_eq_left hle]

private theorem logSession_bytes (xs : Vector UInt8 40) {pos n : Nat}
    (_hpos : 13 ≤ pos) (hlt : pos < 40) (hn : 12 ≤ n) (bpos b0 b8 b9 b11 : UInt8) :
    let v := ((((xs.set pos bpos hlt).set 0 b0 (by omega)).set 8 b8 (by omega)).set 9 b9
      (by omega)).set 11 b11 (by omega)
    let l := v.toList.take n
    l.headD 0 = b0 ∧ l.getD 8 0 = b8 ∧ l.getD 9 0 = b9 ∧ l.getD 11 0 = b11 := by
  have hhead : ∀ (ys : List UInt8), ys ≠ [] → ys.headD 0 = ys.getD 0 0 := by
    intro ys hys; rcases ys with _ | ⟨y, _⟩ <;> simp_all
  intro v l
  have hlne : l ≠ [] := by simp [l, v]; omega
  rw [hhead l hlne]
  simp only [l, getD_take_lt (by omega : 0 < n), getD_take_lt (by omega : 8 < n),
    getD_take_lt (by omega : 9 < n), getD_take_lt (by omega : 11 < n)]
  have hget : ∀ (k : Nat) (hk : k < 40), v.toList.getD k 0 = v[k] := by
    intro k hk
    have hvlen : v.toList.length = 40 := by simp
    simp [List.getD_eq_getElem?_getD, hvlen, hk]
  rw [hget 0 (by omega), hget 8 (by omega), hget 9 (by omega), hget 11 (by omega)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [v, Vector.getElem_set_ne, Vector.getElem_set_self]
  · simp [v, Vector.getElem_set_ne, Vector.getElem_set_self]
  · simp [v, Vector.getElem_set_ne, Vector.getElem_set_self]
  · simp [v, Vector.getElem_set_self]

section
open scoped Std.WP

/-- Contract triple for `readRandom`. -/
private theorem readRandom_triple {ctx : Core.Ctx}
    (holds : (readRandom.coreSpec).Holds ctx.width
      (ctx.env "Millipede.Examples.Wg.readRandom")) :
    ∀ (fd : UInt64) (out : Arr UInt8 64) (len : usize) (w : World),
      Std.WP.Triple
        (Millipede.Effect.call ctx (.fn "Millipede.Examples.Wg.readRandom") readRandom.sig
          [Millipede.Data.toVal fd, Millipede.Data.toVal out, Millipede.Data.toVal len]
          w fun b : Bool × Arr UInt8 64 =>
            (Millipede.Data.toVal b.1, [Millipede.Data.toVal b.2]))
        (readRandom.Pre fd out len)
        (fun v => ∃ e, v.2 = w ++ e ∧ readRandom.Post fd out len v.1.1 v.1.2 w e ctx.width)
        Lean.Order.bot := fun fd out len w =>
  Millipede.Effect.triple_weaken
    (Millipede.Effect.call_triple holds
      (by intro _ _ h
          simp only [Prod.mk.injEq, List.cons.injEq, and_true, Millipede.Data.toVal_inj] at h
          simp [Prod.ext_iff, h])
      (fd, out, len) w)
    (fun hpre => ⟨hpre, by
      simp only [readRandom.Pre] at hpre
      simp (disch := mp_admits_disch) only [↓ Millipede.Data.admits_of_fits,
        Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList,
        Millipede.Core.Ty.admitsPassed, Millipede.Core.Ty.admits, Millipede.Core.Scalar.size,
        Millipede.Data.toVal_usize, readRandom.sig, Bool.and_eq_true, true_and, and_true]
      exact ⟨rfl, decide_eq_true (Millipede.Effect.lt_pow_bits ctx.width (by omega))⟩⟩)
    (fun _ hp => hp)

/-- Contract triple for `readTimespec`. -/
private theorem readTimespec_triple {ctx : Core.Ctx}
    (holds : (readTimespec.coreSpec).Holds ctx.width
      (ctx.env "Millipede.Examples.Wg.readTimespec")) :
    ∀ (clock : UInt64) (tsp : Arr UInt8 16) (w : World),
      Std.WP.Triple
        (Millipede.Effect.call ctx (.fn "Millipede.Examples.Wg.readTimespec") readTimespec.sig
          [Millipede.Data.toVal clock, Millipede.Data.toVal tsp]
          w fun b : Bool × Arr UInt8 16 =>
            (Millipede.Data.toVal b.1, [Millipede.Data.toVal b.2]))
        (readTimespec.Pre clock tsp)
        (fun v => ∃ e,
          v.2 = w ++ e ∧ readTimespec.Post clock tsp v.1.1 v.1.2 w e ctx.width)
        Lean.Order.bot := fun clock tsp w =>
  Millipede.Effect.triple_weaken
    (Millipede.Effect.call_triple holds
      (by intro _ _ h
          simp only [Prod.mk.injEq, List.cons.injEq, and_true, Millipede.Data.toVal_inj] at h
          simp [Prod.ext_iff, h])
      (clock, tsp) w)
    (fun hpre => ⟨hpre, by
      simp (disch := mp_admits_disch) only [↓ Millipede.Data.admits_of_fits,
        Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList,
        Millipede.Core.Ty.admitsPassed, Bool.and_eq_true, and_true, readTimespec.sig]⟩)
    (fun _ hp => hp)

private theorem fail_triple {ctx : Core.Ctx}
    (holds : (fail.coreSpec).Holds ctx.width (ctx.env "Millipede.Examples.Wg.fail")) :
    ∀ (what : Slice UInt8) (status : UInt64) (w : World),
      Std.WP.Triple (Millipede.Effect.call ctx (.fn "Millipede.Examples.Wg.fail") fail.sig
        [Millipede.Data.toVal what, Millipede.Data.toVal status]
        w (fun b : Unit => (Millipede.Data.toVal b, [])))
        (fail.Pre what status)
        (fun v => ∃ e, v.2 = w ++ e ∧ fail.Post what status v.1 w e ctx.width)
        Lean.Order.bot := fun what status w =>
  Millipede.Effect.triple_weaken
    (Millipede.Effect.call_triple holds
      (by intro a b _; exact Subsingleton.elim a b)
      (what, status) w)
    (fun hpre => ⟨hpre, by
      simp (disch := mp_admits_disch) only [↓ Millipede.Data.admits_of_fits,
        ↓ Millipede.Effect.admitsPassed_slice, Millipede.Core.Sig.admitsArgs,
        Millipede.Core.admitsArgList, Millipede.Core.Ty.admitsPassed,
        Bool.and_eq_true, and_true, fail.sig]⟩)
    (fun _ hp => hp)

end

-- Send the slice `pkt` on `fd` to `addr`, for the peer in slot `slot`, in one event whose first
-- 16 bytes are those of `pkt`.
mp def sendSlot (fd : UInt64) (pkt : &[UInt8]) (addr : &Arr UInt8 16) (slot : UInt64)
    requires 16 ≤ pkt.len
    ensures ∃ e, events = [e] ∧ e.call.name = sendName ∧
      e.call.bytesIn.take 16 = pkt.toList.take 16 ∧ tagOf e = slot % 256 : usize := do
  let mut dest : Arr UInt8 17 := .replicate _ 0
  for i in 0...<16 do
    dest[i] := addr[i]
  dest[16] := lowByte slot
  return sendTo fd pkt (&dest[0...<17])

mp prove sendSlot by
  intro ctx meets world
  have h_sendTo := sendTo.triple ctx
  mp_vcgen [h_sendTo]
  all_goals try clear h_sendTo meets
  all_goals try exact fun _ _ _ => True
  all_goals try have := Range.bounds_of_split ‹_ = _ ++ _ :: _›
  all_goals try have := pkt.bounded
  all_goals first
    | done | exact True.intro | omega
    | (mp_split_hyps
       (try simp only [sendSlot.Pre, sendSlot.Post, lowByte.Post,
         Slice.len, Scalar.toNat_usize, sizeMax] at *)
       first | done | exact True.intro | omega |
         (simp_all only [ite_true, and_self, Slice.toList_toVector,
            List.drop_zero, Nat.sub_zero]
          refine ⟨[_], rfl, _, rfl, by simp_all [sendName],
            by simp_all [List.take_append_of_le_length],
            by grind only [tagOf, getLastD_append_17, Vector.getElem_set_self]⟩))

section
open scoped Std.WP

private theorem sendSlot_triple {ctx : Core.Ctx}
    (holds : (sendSlot.coreSpec).Holds ctx.width
      (ctx.env "_private.Millipede.Examples.Wg.WgSend.0.Millipede.Examples.Wg.sendSlot")) :
    ∀ (fd : UInt64) (pkt : Slice UInt8) (addr : Arr UInt8 16) (slot : UInt64) (w : World),
      Std.WP.Triple
        (Millipede.Effect.call ctx
          (.fn "_private.Millipede.Examples.Wg.WgSend.0.Millipede.Examples.Wg.sendSlot")
          sendSlot.sig
          [Millipede.Data.toVal fd, Millipede.Data.toVal pkt,
            Millipede.Data.toVal addr, Millipede.Data.toVal slot]
        w (fun b : usize => (Millipede.Data.toVal b, [])))
        (sendSlot.Pre fd pkt addr slot)
        (fun v => ∃ e, v.2 = w ++ e ∧ sendSlot.Post fd pkt addr slot v.1 w e ctx.width)
        Lean.Order.bot := fun fd pkt addr slot w =>
  Millipede.Effect.triple_weaken
    (Millipede.Effect.call_triple holds
      (by
        intro _ _ h
        simp only [Prod.mk.injEq, and_true, Millipede.Data.toVal_inj] at h
        exact h)
      (fd, pkt, addr, slot) w)
    (fun hpre => ⟨hpre, by
      simp (disch := mp_admits_disch) only [↓ Millipede.Data.admits_of_fits,
        ↓ Millipede.Effect.admitsPassed_slice, Millipede.Core.Sig.admitsArgs,
        Millipede.Core.admitsArgList, Millipede.Core.Ty.admitsPassed,
        Bool.and_eq_true, and_true, sendSlot.sig]⟩)
    (fun _ hp => hp)

end

-- Write `session PP R N` to standard output, where `PP` is the slot `slot` in two digits, `R` the
-- role `role` and `N` the count `count`: the event at which the monitor starts a session.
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
  all_goals first
    | done | exact True.intro | omega
    | (try have := Range.split_usize ‹_ = _ ++ _ :: _›
       mp_split_hyps
       (try simp only [logSession.Pre, logSession.Post,
         lowByte.Post, length_range_usize, UInt64.reduceToNat, Scalar.toNat_u64, Scalar.toNat_usize,
         Scalar.bound_usize, sizeMax, List.length_append, List.length_cons,
         List.length_nil, List.drop_zero, Nat.sub_zero] at *)
       first | done | exact True.intro | omega |
         grind [logSession_bytes, startsSession, peerOfLine, roleOf, byteAt])

/-! ## Transport messages -/

-- Zero the bytes of `pkt` after its first `len` up to the next multiple of 16: that multiple.
mp def pad (pkt : &mut Arr UInt8 2048) (len : usize) requires len ≤ 2000
    ensures len ≤ result ∧ result ≤ 2000 : usize := do
  let padded := (len + 15) / 16 * 16
  for k in 0...<16 do
    if len + k < padded then
      pkt[len + k] := 0
  return padded

mp prove pad by
  mp_vcgen
  all_goals first
    | done | exact True.intro | exact fun _ _ _ => True | omega
    | (try have := Range.bounds_of_split ‹_ = _ ++ _ :: _›
       (try simp only [pad.Pre, pad.Post, Scalar.toNat_usize, Scalar.bound_usize, sizeMax] at *)
       first | done | exact True.intro | omega | simp_all)

-- Whether the session `s` may still send: it holds keys that have sent fewer than
-- `rejectAfterMessages` messages and are younger than 180 seconds.
public mp def canSend (iface : &Iface) (s : &Session)
    ensures result = true → s.valid = true ∧ s.sendNext.toNat < rejectAfterMessages : Bool := do
  return s.valid && s.sendNext < 0xFFFFFFFFFFFFDFFF && iface.now -% s.born < 180000

mp prove canSend by
  mp_vcgen
  all_goals try exact True.intro
  all_goals
    (try simp only [canSend.Pre, canSend.Post, UInt64.lt_iff_toNat_lt, UInt64.reduceToNat] at *)
    first | exact True.intro | (intro h; simp_all)

-- Send the first `len` bytes of `bufs.pkt` as the next transport message of the current session of
-- the peer in slot `slot`: false, after asking for a new handshake, when there is no session, or
-- its keys are too old or have sent too many messages.
public mp def sendData (iface : &Iface) (slot : UInt64) (peer : &mut Peer) (pkeys : &(Secret PeerKeys))
    (bufs : &mut Bufs) (len : usize)
    requires len ≤ 2000 ∧ slot < 16 ∧ peer.Inv
    ensures peer'.Inv ∧ (∀ c, (peerMon slot c).run peer.mon.phase events =
      some peer'.mon.phase) ∧ (∀ e ∈ events, NoTunWrite e) ∧
      peer'.marks.stamp = peer.marks.stamp : Bool := do
  if !canSend (&iface) (&peer.cur) then
    peer.timers.wantHandshake := true
    return false
  let padded := pad (&mut bufs.pkt) len
  let n := sealData (&pkeys.curSend) peer.cur.remote peer.cur.sendNext
    (&bufs.pkt[0...<padded])
    (&mut bufs.out)
  if n == 0 then
    return false
  let c := peer.cur.sendNext
  let _ := sendSlot iface.udp (&bufs.out[0...<n]) (&peer.conf.endpoint) slot
  peer.mon.next := c + 1
  peer.cur.sendNext := c + 1
  peer.timers.lastSent := iface.now
  peer.timers.keepaliveDue := false
  peer.timers.wantHandshake := peer.timers.wantHandshake ||
    (peer.cur.sendNext ≥ iface.limits.rekeyAfterMessages ||
     iface.now -% peer.cur.born ≥ iface.limits.rekeyAfterTime)
  return true

mp prove sendData by
  intro ctx meets world
  have h_sendSlot := sendSlot_triple
    (meets "_private.Millipede.Examples.Wg.WgSend.0.Millipede.Examples.Wg.sendSlot"
      sendSlot.coreSpec (by simp [sendData.specs]))
  mp_vcgen [h_sendSlot]
  all_goals try clear h_sendSlot meets
  all_goals first
    | done | exact True.intro | omega
    | (mp_split_hyps
       (try simp only [sendData.Pre, sendData.Post, canSend.Post, pad.Pre, pad.Post,
         sealData.Post, sendSlot.Pre, sendSlot.Post,
         UInt64.reduceToNat, Scalar.toNat_u64, sizeMax, Peer.Inv] at *)
       (try mp_split_hyps)
       first | done | exact True.intro | omega |
         (refine ⟨[], (List.append_nil world).symm, ?_⟩; simp_all) |
         grind [Peer.Inv, Mon.phase, Session.Covers, kindOf, counterOf,
           decodeLE_header_u64, sendStep, NoTunWrite])

/-! ## Initiations -/

-- Take the first 32 bytes of `rnd` as the ephemeral key `eph`.
public mp def takeEph (eph : &mut Arr (Secret UInt8) 32) (rnd : &Arr UInt8 64) : Unit := do
  for i in 0...<32 do
    eph[i] := rnd[i]

mp prove takeEph by
  mp_vcgen
  all_goals first
    | done | exact True.intro | exact fun _ _ _ => True | omega
    | (try have := Range.bounds_of_split ‹_ = _ ++ _ :: _›
       (try simp only [takeEph.Pre, Scalar.toNat_usize] at *)
       first | done | exact True.intro | omega | simp_all)

-- Make a new initiation to the peer of `pc` in `msg`, with a new ephemeral key and index in `hs`
-- from the random bytes read into `rnd`: false, after the exit, when the random bytes or the clock
-- cannot be read or the peer's key is bad.
mp def prepare (rand : UInt64) (priv : &Arr (Secret UInt8) 32) (statics : &Statics)
    (hs : &mut Handshake) (eph ck : &mut Arr (Secret UInt8) 32) (rnd : &mut Arr UInt8 64)
    (msg : &mut Arr UInt8 256)
    ensures hs'.active = hs.active ∧ Trace.Always Quiet events ∧
      Trace.Always NoTunWrite events : Bool := do
  let gotRandom := readRandom rand (&mut rnd) 37
  let mut tsp : Arr UInt8 16 := .replicate _ 0
  let gotTime := readTimespec 0 (&mut tsp)
  if !gotRandom || !gotTime then
    let what : Arr UInt8 27 := "cannot read random or clock"
    fail (&what[0...<27]) 1
    return false
  let mut ts : Arr UInt8 12 := .replicate _ 0
  tai64n (&tsp) (&mut ts)
  takeEph (&mut eph) (&rnd)
  let sender := rnd[32].toUInt64 ||| (rnd[33].toUInt64 <<< 8) |||
    (rnd[34].toUInt64 <<< 16) |||
    (rnd[35].toUInt64 <<< 24)
  if !initiation (&statics) (&priv) (&eph) sender (&ts) (&mut ck) (&mut hs.h) (&mut msg) then
    let what : Arr UInt8 12 := "bad peer key"
    fail (&what[0...<12]) 1
    return false
  hs.sender := sender
  return true

mp prove prepare by
  intro ctx meets world
  have h_rand := readRandom_triple
    (meets "Millipede.Examples.Wg.readRandom" readRandom.coreSpec (by simp [prepare.specs]))
  have h_time := readTimespec_triple
    (meets "Millipede.Examples.Wg.readTimespec" readTimespec.coreSpec (by simp [prepare.specs]))
  have h_fail := fail_triple
    (meets "Millipede.Examples.Wg.fail" fail.coreSpec (by simp [prepare.specs]))
  mp_vcgen [h_rand, h_time, h_fail]
  all_goals try clear h_rand h_time h_fail meets
  all_goals try (first | done | exact True.intro | omega)
  all_goals (
    (try mp_split_hyps)
    (try simp only [prepare.Pre, prepare.Post, readRandom.Pre, readRandom.Post,
      readTimespec.Post, fail.Pre, fail.Post, Slice.len, Scalar.toNat_u64,
      UInt64.reduceToNat, sizeMax] at *))
  all_goals try (first | done | exact True.intro | omega)
  all_goals try (
    (try refine ⟨rfl, ?_⟩)
    refine ⟨_, by (simp_all only [List.append_assoc]; rfl), ?_⟩
    try simp only [Trace.always_append]
    repeat' first | assumption | apply And.intro)
  all_goals try (
    (try simp_all only [Vector.toList_mk, List.length_cons,
      List.length_nil, List.drop_zero, Nat.sub_zero,
      ite_true, true_and]);
    first | done | omega)

section
open scoped Std.WP

private theorem prepare_triple {ctx : Core.Ctx}
    (holds : (prepare.coreSpec).Holds ctx.width
      (ctx.env "_private.Millipede.Examples.Wg.WgSend.0.Millipede.Examples.Wg.prepare")) :
    ∀ (rand : UInt64) (priv : Arr (Secret UInt8) 32) (statics : Statics)
      (hs : Handshake) (eph ck : Arr (Secret UInt8) 32) (rnd : Arr UInt8 64)
      (msg : Arr UInt8 256) (w : World),
      Std.WP.Triple
        (Millipede.Effect.call ctx
          (.fn "_private.Millipede.Examples.Wg.WgSend.0.Millipede.Examples.Wg.prepare")
          prepare.sig
        [Millipede.Data.toVal rand, Millipede.Data.toVal priv, Millipede.Data.toVal statics,
          Millipede.Data.toVal hs, Millipede.Data.toVal eph, Millipede.Data.toVal ck,
          Millipede.Data.toVal rnd, Millipede.Data.toVal msg]
          w fun b : Bool × Handshake × Arr (Secret UInt8) 32 × Arr (Secret UInt8) 32 ×
              Arr UInt8 64 × Arr UInt8 256 =>
            (Millipede.Data.toVal b.1,
              [Millipede.Data.toVal b.2.1, Millipede.Data.toVal b.2.2.1,
                Millipede.Data.toVal b.2.2.2.1, Millipede.Data.toVal b.2.2.2.2.1,
                Millipede.Data.toVal b.2.2.2.2.2]))
        (prepare.Pre rand priv statics hs eph ck rnd msg)
        (fun v => ∃ e, v.2 = w ++ e ∧
          prepare.Post rand priv statics hs eph ck rnd msg v.1.1 v.1.2.1 v.1.2.2.1 v.1.2.2.2.1
            v.1.2.2.2.2.1 v.1.2.2.2.2.2 w e ctx.width)
        Lean.Order.bot := fun rand priv statics hs eph ck rnd msg w =>
  Millipede.Effect.triple_weaken
    (Millipede.Effect.call_triple holds
      (by intro _ _ h
          simp only [Prod.mk.injEq, List.cons.injEq, and_true, Millipede.Data.toVal_inj] at h
          simp [Prod.ext_iff, h])
      (rand, priv, statics, hs, eph, ck, rnd, msg) w)
    (fun hpre => ⟨hpre, by
      simp (disch := mp_admits_disch) only [↓ Millipede.Data.admits_of_fits,
        Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList,
        Millipede.Core.Ty.admitsPassed, Bool.and_eq_true, and_true, prepare.sig]⟩)
    (fun _ hp => hp)

end

public mp def sendKind (fd : UInt64) (msg : &mut Arr UInt8 256) (len : usize)
    (addr : &Arr UInt8 16)
    (slot : UInt64) (kind : UInt8) requires 16 ≤ len ∧ len ≤ 256 ∧ slot < 16
    ensures ∃ e, events = [e] ∧ e.call.name = sendName ∧ kindOf e = kind ∧ tagOf e = slot :
    Unit := do
  msg[0] := kind
  let _ := sendSlot fd (&msg[0...<len]) (&addr) slot

mp prove sendKind by
  intro ctx meets world
  have h_sendSlot := sendSlot_triple
    (meets "_private.Millipede.Examples.Wg.WgSend.0.Millipede.Examples.Wg.sendSlot"
      sendSlot.coreSpec (by simp [sendKind.specs]))
  mp_vcgen [h_sendSlot]
  all_goals try clear h_sendSlot meets
  all_goals first
    | done | exact True.intro | omega
    | (mp_split_hyps
       (try simp only [sendKind.Pre, sendKind.Post, sendSlot.Pre, sendSlot.Post, sizeMax] at *)
       first | done | exact True.intro | omega |
         (try simp only [Slice.len] at *
          first
            | (rw [len_slice_if ‹if True ∧ _ - 0 = 256 then _ else _›
                  Vector.length_toList (by omega)]
               omega)
            | {
                obtain ⟨e, he, hn, htake, htag⟩ := ‹∃ e, _ = [_] ∧ _›
                have hx16 := take16_slice_if ‹if True ∧ _ - 0 = 256 then _ else _› (by omega)
                refine ⟨_, ‹_ = world ++ _›, e, he, hn, ?_, by omega⟩
                rw [kindOf, htake, hx16, headD_take _ (by omega) (by omega),
                  Vector.getElem_set_self]
              }))

section
open scoped Std.WP

private theorem sendKind_triple {ctx : Core.Ctx}
    (holds : (sendKind.coreSpec).Holds ctx.width (ctx.env "Millipede.Examples.Wg.sendKind")) :
    ∀ (fd : UInt64) (msg : Arr UInt8 256) (len : usize) (addr : Arr UInt8 16)
      (slot : UInt64) (kind : UInt8) (w : World),
      Std.WP.Triple
        (Millipede.Effect.call ctx (.fn "Millipede.Examples.Wg.sendKind") sendKind.sig
          [Millipede.Data.toVal fd, Millipede.Data.toVal msg, Millipede.Data.toVal len,
            Millipede.Data.toVal addr, Millipede.Data.toVal slot, Millipede.Data.toVal kind]
        w (fun b : Unit × Arr UInt8 256 => (Millipede.Data.toVal b.1, [Millipede.Data.toVal b.2])))
        (sendKind.Pre fd msg len addr slot kind)
        (fun v => ∃ e,
          v.2 = w ++ e ∧ sendKind.Post fd msg len addr slot kind v.1.1 v.1.2 w e ctx.width)
        Lean.Order.bot := fun fd msg len addr slot kind w =>
  Millipede.Effect.triple_weaken
    (Millipede.Effect.call_triple holds
      (by intro _ _ h
          simp only [Prod.mk.injEq, List.cons.injEq, and_true, Millipede.Data.toVal_inj] at h
          simp [Prod.ext_iff, h])
      (fd, msg, len, addr, slot, kind) w)
    (fun hpre => ⟨hpre, by
      simp only [sendKind.Pre] at hpre
      simp (disch := mp_admits_disch) only [↓ Millipede.Data.admits_of_fits,
        Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList,
        Millipede.Core.Ty.admitsPassed, Millipede.Core.Ty.admits, Millipede.Core.Scalar.size,
        Millipede.Data.toVal_usize, sendKind.sig, Bool.and_eq_true, true_and, and_true]
      exact ⟨rfl, decide_eq_true (Millipede.Effect.lt_pow_bits ctx.width (by omega))⟩⟩)
    (fun _ hp => hp)

end

/-- The monitor of a peer takes an initiation sent to it by noting the datagrams received. -/
theorem run_init {i : Nat} {c : Ctx} {p : PeerPhase} {e : Event} (name : e.call.name = sendName)
    (kind : kindOf e = 1) (tag : tagOf e = i) :
    (peerMon i c).run p [e] = some { p with pending := true, sentAt := c.recvs } := by
  simp [peerMon, name, kind, tag, sendStep]

-- Keep the first MAC of the initiation in `msg` in `marks`, and give it the second MAC under the
-- cookie in `marks` when one arrived less than 120 seconds before `now`.
mp def stampMacs (now : UInt64) (marks : &mut Marks) (msg : &mut Arr UInt8 256)
    ensures marks'.stamp = marks.stamp : Unit := do
  for i in 0...<16 invariant _ _ => marks'.stamp = marks.stamp do
    marks.mac1[i] := msg[116 + i]
  if marks.cookieAt == 0 || now -% marks.cookieAt ≥ 120000 then
    return
  let mut mac2 : Arr UInt8 16 := .replicate _ 0
  mac2Of (&marks.cookie) (&msg[0...<132]) (&mut mac2)
  for i in 0...<16 do
    msg[132 + i] := mac2[i]

mp prove stampMacs by
  mp_vcgen
  all_goals first
    | done | exact True.intro | exact fun _ _ _ => True | omega
    | (try have := Range.bounds_of_split ‹_ = _ ++ _ :: _›
       (try simp only [stampMacs.Pre, stampMacs.Post,
         Scalar.toNat_usize, Scalar.bound_usize, sizeMax] at *)
       first | done | exact True.intro | omega | simp_all)

-- Send a new initiation to the peer in slot `slot`, when it has an endpoint to send it to.
public mp def initiate (iface : &Iface) (slot : UInt64) (peer : &mut Peer)
    (pkeys : &mut (Secret PeerKeys)) (bufs : &mut Bufs)
    requires slot < 16 ∧ peer.Inv
    ensures peer'.Inv ∧ (∀ c, c.recvs = iface.recvs.toNat →
      (peerMon slot c).run peer.mon.phase events = some peer'.mon.phase) ∧
      (∀ e ∈ events, NoTunWrite e) ∧ peer'.marks.stamp = peer.marks.stamp : Unit := do
  if peer.conf.endpoint[0] != 2 then
    return
  if !prepare iface.rand (&iface.priv) (&peer.conf.statics)
      (&mut peer.hs) (&mut pkeys.eph) (&mut pkeys.ck) (&mut bufs.rnd) (&mut bufs.hs) then
    return
  stampMacs iface.now (&mut peer.marks) (&mut bufs.hs)
  sendKind iface.udp (&mut bufs.hs) initiationLen (&peer.conf.endpoint) slot 1
  peer.mon.pending := true
  peer.mon.sentAt := iface.recvs
  peer.hs.active := true
  peer.hs.retry := true
  peer.hs.sentAt := iface.now
  peer.timers.jitter := bufs.rnd[36].toUInt64

mp prove initiate by
  intro ctx meets world
  have h_prepare := prepare_triple
    (meets "_private.Millipede.Examples.Wg.WgSend.0.Millipede.Examples.Wg.prepare"
      prepare.coreSpec (by simp [initiate.specs]))
  have h_sendKind := sendKind_triple
    (meets "Millipede.Examples.Wg.sendKind" sendKind.coreSpec (by simp [initiate.specs]))
  mp_vcgen [h_prepare, h_sendKind]
  all_goals try clear h_prepare h_sendKind meets
  all_goals first
    | done | exact True.intro | omega
    | (mp_split_hyps
       (try simp only [initiate.Pre, initiate.Post, prepare.Post, stampMacs.Post,
         sendKind.Pre, sendKind.Post, Peer.Inv, Session.Covers] at *)
       (try mp_split_hyps)
       first | done | exact True.intro | omega |
         (refine ⟨[], (List.append_nil world).symm, ?_⟩; simp_all) |
         grind [Peer.Inv, Session.Covers, Mon.phase, run_init, noTunWrite_of_ne, Trace.Always,
           List.append_nil, List.append_assoc])

end Millipede.Examples.Wg

mp unit
