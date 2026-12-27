module

public import Millipede.Examples.Wg.WgSend

/-!
# The WireGuard peer's timers

The functions of this module run the timers of one peer: the initiation sent again when its
response is late, the handshake asked for when a session ages or a packet finds none, and the
keepalives. Each states in its contract the run of the peer's monitor `peerMon` of
`Examples/Wg/WgProto.lean` over its events, for any datagrams received whose count is the interface's,
and that the peer stays consistent with the monitor, `Peer.Inv`.
-/

set_option experimental.vcgen true
set_option mp.constantTime true

namespace Millipede.Examples.Wg

open Millipede Millipede.Lib Millipede.Lib.Sys

section
open scoped Std.WP

private theorem initiate_triple {ctx : Core.Ctx}
    (holds : (initiate.coreSpec).Holds ctx.width (ctx.env "Millipede.Examples.Wg.initiate")) :
    ∀ (iface : Iface) (slot : UInt64) (peer : Peer) (pkeys : PeerKeys) (bufs : Bufs) (w : World),
      Std.WP.Triple (Millipede.Effect.call ctx (.fn "Millipede.Examples.Wg.initiate") initiate.sig
        [Millipede.Data.toVal iface, Millipede.Data.toVal slot, Millipede.Data.toVal peer,
          Millipede.Data.toVal pkeys, Millipede.Data.toVal bufs]
        w (fun b : Unit × Peer × PeerKeys × Bufs =>
          (Millipede.Data.toVal b.1, [Millipede.Data.toVal b.2.1, Millipede.Data.toVal b.2.2.1,
            Millipede.Data.toVal b.2.2.2])))
        (initiate.Pre iface slot peer pkeys bufs ∧ initiate.sig.admitsArgs ctx.width
          [Millipede.Data.toVal iface, Millipede.Data.toVal slot, Millipede.Data.toVal peer,
            Millipede.Data.toVal pkeys, Millipede.Data.toVal bufs] = true)
        (fun v => ∃ e, v.2 = w ++ e ∧
          initiate.Post iface slot peer pkeys bufs v.1.1 v.1.2.1 v.1.2.2.1 v.1.2.2.2 w e ctx.width)
        Lean.Order.bot := fun iface slot peer pkeys bufs w =>
  Millipede.Effect.call_triple holds
    (by intro _ _ h
        simp only [Prod.mk.injEq, List.cons.injEq, and_true, Millipede.Data.toVal_inj] at h
        simp [Prod.ext_iff, h])
    (iface, slot, peer, pkeys, bufs) w

private theorem sendData_triple {ctx : Core.Ctx}
    (holds : (sendData.coreSpec).Holds ctx.width (ctx.env "Millipede.Examples.Wg.sendData")) :
    ∀ (iface : Iface) (slot : UInt64) (peer : Peer) (pkeys : PeerKeys) (bufs : Bufs) (len : usize)
      (w : World),
      Std.WP.Triple (Millipede.Effect.call ctx (.fn "Millipede.Examples.Wg.sendData") sendData.sig
        [Millipede.Data.toVal iface, Millipede.Data.toVal slot, Millipede.Data.toVal peer,
          Millipede.Data.toVal pkeys, Millipede.Data.toVal bufs, Millipede.Data.toVal len]
        w (fun b : Bool × Peer × Bufs =>
          (Millipede.Data.toVal b.1, [Millipede.Data.toVal b.2.1, Millipede.Data.toVal b.2.2])))
        (sendData.Pre iface slot peer pkeys bufs len ∧ sendData.sig.admitsArgs ctx.width
          [Millipede.Data.toVal iface, Millipede.Data.toVal slot, Millipede.Data.toVal peer,
            Millipede.Data.toVal pkeys, Millipede.Data.toVal bufs, Millipede.Data.toVal len] = true)
        (fun v => ∃ e, v.2 = w ++ e ∧
          sendData.Post iface slot peer pkeys bufs len v.1.1 v.1.2.1 v.1.2.2 w e ctx.width)
        Lean.Order.bot := fun iface slot peer pkeys bufs len w =>
  Millipede.Effect.call_triple holds
    (by intro _ _ h
        simp only [Prod.mk.injEq, List.cons.injEq, and_true, Millipede.Data.toVal_inj] at h
        simp [Prod.ext_iff, h])
    (iface, slot, peer, pkeys, bufs, len) w

end

-- Zeroize any session of `peer` that has reached `180000` ms (`rejectAfterTime`).
set_option mp.autoProve false in
public mp def expireSessions (now : UInt64) (cur prev next : &mut Session)
    (pkeys : &mut (Secret PeerKeys))
    ensures cur'.valid = true → cur.valid = true ∧ cur'.sendNext = cur.sendNext : Unit := do
  if cur.valid && now -% cur.born ≥ 180000 then
    cur.valid := false
    zeroizeKey (&mut pkeys.curSend)
    zeroizeKey (&mut pkeys.curRecv)
  if prev.valid && now -% prev.born ≥ 180000 then
    prev.valid := false
    zeroizeKey (&mut pkeys.prevSend)
    zeroizeKey (&mut pkeys.prevRecv)
  if next.valid && now -% next.born ≥ 180000 then
    next.valid := false
    zeroizeKey (&mut pkeys.nextSend)
    zeroizeKey (&mut pkeys.nextRecv)

mp prove expireSessions by
  mp_vcgen
  all_goals
    (try simp only [expireSessions.Pre, expireSessions.Post, zeroizeKey.Pre] at *)
    first | done | exact True.intro | (intro h; simp_all)

-- Resend the initiation when its response is late, or give the handshake up when it has been
-- tried for `rekeyAttemptTime` or crossed one of the peer's.
set_option mp.autoProve false in
public mp def resend (iface : &Iface) (slot : UInt64) (peer : &mut Peer)
    (pkeys : &mut (Secret PeerKeys)) (bufs : &mut Bufs)
    requires slot < 16 ∧ peer.Inv
    ensures peer'.Inv ∧ (∀ c, c.recvs = iface.recvs.toNat →
      (peerMon slot c).run peer.mon.phase events = some peer'.mon.phase) ∧
      (∀ e ∈ events, NoTunWrite e) ∧ peer'.marks.stamp = peer.marks.stamp : Unit := do
  if !peer.hs.active ||
      iface.now -% peer.hs.sentAt < iface.limits.rekeyTimeout +% peer.timers.jitter then
    return
  if !peer.hs.retry || iface.now -% peer.hs.startedAt ≥ iface.limits.rekeyAttemptTime then
    zeroizeHandshake (&mut peer.hs) (&mut pkeys.eph) (&mut pkeys.ck)
    peer.timers.wantHandshake := false
    return
  initiate (&iface) slot (&mut peer) (&mut pkeys) (&mut bufs)

mp prove resend by
  intro ctx meets world
  have h_init := initiate_triple
    (meets "Millipede.Examples.Wg.initiate" initiate.coreSpec (by simp [resend.specs]))
  mp_vcgen [h_init]
  all_goals try clear h_init meets
  all_goals
    mp_admitted_args
    mp_split_hyps
    (try simp (disch := mp_admits_disch) only [↓ Millipede.Data.admits_of_fits,
      Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList, Millipede.Core.Ty.admitsPassed,
      Bool.and_eq_true, resend.sig, initiate.sig] at *)
    (try simp only [resend.Pre, resend.Post, initiate.Pre, initiate.Post,
      zeroizeHandshake.Pre, zeroizeHandshake.Post, Peer.Inv] at *)
    (try mp_split_hyps)
    first | done | exact True.intro | omega |
      (refine ⟨[], (List.append_nil world).symm, ?_⟩; simp_all) |
      grind [Peer.Inv]

-- Start a handshake that is asked for, when none is in progress.
set_option mp.autoProve false in
public mp def startWanted (iface : &Iface) (slot : UInt64) (peer : &mut Peer)
    (pkeys : &mut (Secret PeerKeys)) (bufs : &mut Bufs)
    requires slot < 16 ∧ peer.Inv
    ensures peer'.Inv ∧ (∀ c, c.recvs = iface.recvs.toNat →
      (peerMon slot c).run peer.mon.phase events = some peer'.mon.phase) ∧
      (∀ e ∈ events, NoTunWrite e) ∧ peer'.marks.stamp = peer.marks.stamp : Unit := do
  if peer.hs.active || !peer.timers.wantHandshake then
    return
  peer.timers.wantHandshake := false
  peer.hs.startedAt := iface.now
  initiate (&iface) slot (&mut peer) (&mut pkeys) (&mut bufs)

mp prove startWanted by
  intro ctx meets world
  have h_init := initiate_triple
    (meets "Millipede.Examples.Wg.initiate" initiate.coreSpec (by simp [startWanted.specs]))
  mp_vcgen [h_init]
  all_goals try clear h_init meets
  all_goals
    mp_admitted_args
    mp_split_hyps
    (try simp (disch := mp_admits_disch) only [↓ Millipede.Data.admits_of_fits,
      Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList, Millipede.Core.Ty.admitsPassed,
      Bool.and_eq_true, startWanted.sig, initiate.sig] at *)
    (try simp only [startWanted.Pre, startWanted.Post, initiate.Pre, initiate.Post, Peer.Inv] at *)
    (try mp_split_hyps)
    first | done | exact True.intro | omega |
      (refine ⟨[], (List.append_nil world).symm, ?_⟩; simp_all) |
      grind [Peer.Inv]

-- Keep the packet of `len` bytes in `bufs.pkt` for the peer in slot `slot`, which no session of
-- the peer can carry, in `bufs.held` in place of any kept before, to send once a session can, as
-- the kernel's WireGuard keeps its staged packets.
set_option mp.autoProve false in
public mp def holdPacket (bufs : &mut Bufs) (slot : UInt64) (len : usize) : Unit := do
  bufs.held := bufs.pkt
  bufs.heldLen := len.toUInt64
  bufs.heldFor := slot

mp prove holdPacket by
  mp_vcgen
  all_goals
    (try simp only [holdPacket.Pre, holdPacket.Post, sizeMax] at *)
    first | done | exact True.intro | omega

-- Send the packet kept in `bufs.held` for the peer in slot `slot` once its current session can
-- carry it.
set_option mp.autoProve false in
public mp def sendHeld (iface : &Iface) (slot : UInt64) (peer : &mut Peer)
    (pkeys : &(Secret PeerKeys)) (bufs : &mut Bufs)
    requires slot < 16 ∧ peer.Inv
    ensures peer'.Inv ∧ (∀ c, (peerMon slot c).run peer.mon.phase events = some peer'.mon.phase) ∧
      (∀ e ∈ events, NoTunWrite e) ∧ peer'.marks.stamp = peer.marks.stamp : Unit := do
  let len := bufs.heldLen
  if len == 0 || len > 2000 || bufs.heldFor != slot || !canSend (&iface) (&peer.cur) then
    return
  bufs.heldLen := 0
  bufs.pkt := bufs.held
  let _ := sendData (&iface) slot (&mut peer) (&pkeys) (&mut bufs) len.toUsize

mp prove sendHeld by
  intro ctx meets world
  have h_send := sendData_triple
    (meets "Millipede.Examples.Wg.sendData" sendData.coreSpec (by simp [sendHeld.specs]))
  mp_vcgen [h_send]
  all_goals try clear h_send meets
  all_goals
    mp_admitted_args
    mp_split_hyps
    have := Millipede.Effect.pow_bits_ge ctx.width
    (try simp (disch := mp_admits_disch) only [↓ Millipede.Data.admits_of_fits,
      Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList, Millipede.Core.Ty.admitsPassed,
      Millipede.Core.Ty.admits, Millipede.Core.Scalar.size, Bool.and_eq_true,
      Millipede.Data.toVal_usize, sendHeld.sig, sendData.sig] at *)
    (try simp only [sendHeld.Pre, sendHeld.Post, sendData.Pre, sendData.Post, canSend.Pre,
      Peer.Inv] at *)
    (try mp_split_hyps)
    first | done | exact True.intro | omega |
      (refine ⟨[], (List.append_nil world).symm, ?_⟩; simp_all) |
      grind [Peer.Inv]

-- Send the keepalive owed for a packet received.
set_option mp.autoProve false in
public mp def passiveKeepalive (iface : &Iface) (slot : UInt64) (peer : &mut Peer)
    (pkeys : &(Secret PeerKeys)) (bufs : &mut Bufs)
    requires slot < 16 ∧ peer.Inv
    ensures peer'.Inv ∧ (∀ c, (peerMon slot c).run peer.mon.phase events = some peer'.mon.phase) ∧
      (∀ e ∈ events, NoTunWrite e) ∧ peer'.marks.stamp = peer.marks.stamp : Unit := do
  if !peer.timers.keepaliveDue || peer.timers.keepaliveAt > iface.now then
    return
  peer.timers.keepaliveDue := false
  let _ := sendData (&iface) slot (&mut peer) (&pkeys) (&mut bufs) 0

mp prove passiveKeepalive by
  intro ctx meets world
  have h_send := sendData_triple
    (meets "Millipede.Examples.Wg.sendData" sendData.coreSpec (by simp [passiveKeepalive.specs]))
  mp_vcgen [h_send]
  all_goals try clear h_send meets
  all_goals
    mp_admitted_args
    mp_split_hyps
    have := Millipede.Effect.pow_bits_ge ctx.width
    (try simp (disch := mp_admits_disch) only [↓ Millipede.Data.admits_of_fits,
      Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList, Millipede.Core.Ty.admitsPassed,
      Millipede.Core.Ty.admits, Millipede.Core.Scalar.size, Bool.and_eq_true,
      Millipede.Data.toVal_usize, passiveKeepalive.sig, sendData.sig] at *)
    (try simp only [passiveKeepalive.Pre, passiveKeepalive.Post, sendData.Pre, sendData.Post,
      Peer.Inv] at *)
    (try mp_split_hyps)
    first | done | exact True.intro | omega |
      (refine ⟨[], (List.append_nil world).symm, ?_⟩; simp_all) |
      grind [Peer.Inv]

-- Send the persistent keepalive when nothing was sent for its interval.
set_option mp.autoProve false in
public mp def persistentKeepalive (iface : &Iface) (slot : UInt64) (peer : &mut Peer)
    (pkeys : &(Secret PeerKeys)) (bufs : &mut Bufs)
    requires slot < 16 ∧ peer.Inv
    ensures peer'.Inv ∧ (∀ c, (peerMon slot c).run peer.mon.phase events = some peer'.mon.phase) ∧
      (∀ e ∈ events, NoTunWrite e) ∧ peer'.marks.stamp = peer.marks.stamp : Unit := do
  if peer.conf.keepalive == 0 || !peer.cur.valid ||
      iface.now -% peer.timers.lastSent < peer.conf.keepalive then
    return
  let _ := sendData (&iface) slot (&mut peer) (&pkeys) (&mut bufs) 0

mp prove persistentKeepalive by
  intro ctx meets world
  have h_send := sendData_triple
    (meets "Millipede.Examples.Wg.sendData" sendData.coreSpec (by simp [persistentKeepalive.specs]))
  mp_vcgen [h_send]
  all_goals try clear h_send meets
  all_goals
    mp_admitted_args
    mp_split_hyps
    have := Millipede.Effect.pow_bits_ge ctx.width
    (try simp (disch := mp_admits_disch) only [↓ Millipede.Data.admits_of_fits,
      Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList, Millipede.Core.Ty.admitsPassed,
      Millipede.Core.Ty.admits, Millipede.Core.Scalar.size, Bool.and_eq_true,
      Millipede.Data.toVal_usize, persistentKeepalive.sig, sendData.sig] at *)
    (try simp only [persistentKeepalive.Pre, persistentKeepalive.Post, sendData.Pre, sendData.Post,
      Peer.Inv] at *)
    (try mp_split_hyps)
    first | done | exact True.intro | omega |
      (refine ⟨[], (List.append_nil world).symm, ?_⟩; simp_all) |
      grind [Peer.Inv]

-- The milliseconds from `now` until `due`, or 0 when it has passed.
set_option mp.autoProve false in
mp def waitFor (now : UInt64) (due : UInt64) : UInt64 := if due ≤ now then 0 else due - now

mp prove waitFor by
  mp_vcgen
  all_goals
    (try simp only [waitFor.Pre, waitFor.Post, UInt64.le_iff_toNat_le, Scalar.toNat_u64] at *)
    first | done | exact True.intro | omega | grind

-- The milliseconds from `now` until the next timer of the handshake `hs` or of `timers` is due, at
-- most `wait`, where `rekeyTimeout` is the wait for a response, `keepalive` the persistent
-- keepalive's interval and `current` whether a session is current. It takes neither the interface
-- nor the peer, whose many `Bool` fields the check of its callers' safety would split on.
set_option mp.autoProve false in
public mp def wakeIn (now : UInt64) (rekeyTimeout : UInt64) (hs : &Handshake) (timers : &Timers)
    (keepalive : UInt64) (current : Bool) (wait : UInt64) : UInt64 := do
  let mut w := wait
  if hs.active then
    let t := waitFor now (hs.sentAt +% rekeyTimeout +% timers.jitter)
    if t < w then
      w := t
  if timers.keepaliveDue then
    let t := waitFor now timers.keepaliveAt
    if t < w then
      w := t
  if keepalive != 0 && current then
    let t := waitFor now (timers.lastSent +% keepalive)
    if t < w then
      w := t
  if timers.wantHandshake then
    w := 0
  return w

mp prove wakeIn by
  mp_vcgen
  all_goals
    (try simp only [wakeIn.Pre, wakeIn.Post, waitFor.Pre] at *)
    first | done | exact True.intro | omega

end Millipede.Examples.Wg

mp unit
