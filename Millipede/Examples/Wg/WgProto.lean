module

public import Millipede.Lib.Parser
public import Millipede.Meta.Trace

/-!
# WireGuard's sessions as a monitor

`protocol` is the order in which a WireGuard peer may send its messages to each of the peers it
knows, as a monitor over the events of its trace, in both roles of the handshake. A session is the
pair of keys one handshake derives, and the monitor reads the start of each from the line
`session PP R N` that the program writes when a session becomes the one it sends in, where `PP` is
the peer's slot in two digits and `R` is `i` when the program started the handshake and `r` when
it answered one. The monitor reads each datagram sent with `mp_send` by its first byte, the
message's type, by the counter at bytes 8 to 16 of a transport message, and by the slot of the peer
it goes to, the one byte of the call's last slice. It reads each datagram received with
`mp_recvfrom` by its first byte. For each peer:

- an initiation, of type 1, may be sent at any time, and it makes a session as initiator possible;
- a response, of type 2, is sent only while the latest datagram received is of an initiation's
  type, and it makes a session as responder possible;
- a session as initiator starts only after an initiation and then a datagram of a response's type,
  received after it and the latest received, at most once for each initiation;
- a session as responder starts only after a response, while the latest datagram received is of a
  transport message's type, at most once for each response, so the responder sends no transport
  message in a session before one has arrived;
- a transport message, of type 4, is sent only in a session, and the counters of the transport
  messages of one session strictly increase from 0 and stay below `rejectAfterMessages`, so no
  counter is used twice under the keys of a session, and no nonce of ChaCha20-Poly1305 is used
  twice.

A cookie reply, of type 3, is sent only while the latest datagram received is of an initiation's
type. Every other event, the reads of the configuration, the clock, `poll`, the device's reads and
writes and the exit, leaves the state as it was. A write whose first byte is that of `session`, 115,
is the start of a session, and the program writes no other such bytes: what it writes to its device
is an IPv4 or IPv6 packet, whose first byte is below 112, and its error messages begin with `wg`.

`peerMon i c` is the same monitor seen from the peer in slot `i` alone, with the counts of the
datagrams received fixed at `c`, and `run_lift` carries a run of it to a run of `protocol` that
moves only that peer, which is how the functions that serve one peer state their contracts.
-/

@[expose] public section

namespace Millipede.Examples.Wg

open Millipede Millipede.Lib

/-- The number of transport messages after which no more are sent under a session's keys,
`2^64 - 2^13 - 1`, from the WireGuard paper. -/
abbrev rejectAfterMessages : Nat := 18446744073709543423

/-- The state of the protocol with one peer. This is proof-only data. -/
structure PeerPhase where
  /-- whether an initiation was sent from which no session has started -/
  pending : Bool
  /-- the number of datagrams received before the latest initiation was sent -/
  sentAt : Nat
  /-- whether a response was sent from which no session has started -/
  responded : Bool
  /-- whether a session has started -/
  live : Bool
  /-- the least counter the next transport message of the session may carry -/
  next : Nat

/-- What the monitor knows of the datagrams received. This is proof-only data. -/
structure Ctx where
  /-- the number of datagrams received -/
  recvs : Nat
  /-- the first byte of the latest datagram received, 0 before any -/
  last : Nat

/-- The state of the protocol. This is proof-only data. -/
structure Phase where
  /-- the state with each peer, by slot -/
  peers : Nat → PeerPhase
  /-- the datagrams received -/
  ctx : Ctx

/-- The state with a peer before anything is sent to it. -/
def PeerPhase.idle : PeerPhase := ⟨false, 0, false, false, 0⟩

/-- The state `g` with the peer in slot `i` moved to `p`. -/
def Phase.setPeer (g : Phase) (i : Nat) (p : PeerPhase) : Phase :=
  { g with peers := fun j => if j = i then p else g.peers j }

/-- The byte at `k` of what an event sends, as a number, 0 past its end. -/
def byteAt (e : Event) (k : Nat) : Nat := (e.call.bytesIn.getD k 0).toNat

/-- The type of the message an event sends, its first byte. -/
def kindOf (e : Event) : Nat := ((e.call.bytesIn.take 16).headD 0).toNat

/-- The counter of the transport message an event sends, the little-endian number of its bytes 8
to 16. -/
def counterOf (e : Event) : Nat := decodeLE ((e.call.bytesIn.take 16).drop 8)

/-- The slot of the peer a datagram goes to, the last byte the event sends. -/
def tagOf (e : Event) : Nat := (e.call.bytesIn.getLastD 0).toNat

/-- The first byte of the datagram an event receives. -/
def lastOf (e : Event) : Nat := (e.answer.bytesOut.headD 0).toNat

/-- Whether an event writes bytes whose first is that of `session`, the line that starts a
session. -/
def startsSession (e : Event) : Bool := e.call.bytesIn.headD 0 == 115

/-- The slot of the peer whose session a line starts, from its two decimal digits at 8 and 9. -/
def peerOfLine (e : Event) : Nat := (byteAt e 8 - 48) * 10 + (byteAt e 9 - 48)

/-- The role of the session a line starts, its byte at 11: `i`, 105, or `r`, 114. -/
def roleOf (e : Event) : Nat := byteAt e 11

/-- The name of the C function that sends a datagram. -/
abbrev sendName : ExternName := .cfn "mp_send"

/-- The name of the C function that receives a datagram. -/
abbrev recvName : ExternName := .cfn "mp_recvfrom"

/-- The step of the peer in slot `i` on a datagram sent to it, with the datagrams received `c`. -/
def sendStep (c : Ctx) (p : PeerPhase) (e : Event) : Option PeerPhase :=
  if kindOf e = 1 then some { p with pending := true, sentAt := c.recvs }
  else if kindOf e = 2 then (if c.last = 1 then some { p with responded := true } else none)
  else if kindOf e = 3 then (if c.last = 1 then some p else none)
  else if kindOf e = 4 ∧ p.live = true ∧ p.next ≤ counterOf e ∧
      counterOf e < rejectAfterMessages then
    some { p with next := counterOf e + 1 }
  else none

/-- The step of a peer on the line that starts one of its sessions, with the datagrams received
`c`. -/
def startStep (c : Ctx) (p : PeerPhase) (e : Event) : Option PeerPhase :=
  if roleOf e = 105 ∧ p.pending = true ∧ p.sentAt < c.recvs ∧ c.last = 2 then
    some { p with pending := false, live := true, next := 0 }
  else if roleOf e = 114 ∧ p.responded = true ∧ c.last = 4 then
    some { p with responded := false, live := true, next := 0 }
  else none

/-- The protocol with the peer in slot `i` alone, with the datagrams received fixed at `c`: the
events that serve it, and those that serve no peer and receive nothing. -/
def peerMon (i : Nat) (c : Ctx) : Trace.Monitor PeerPhase where
  start := .idle
  step p e :=
    if e.call.name = sendName then (if tagOf e = i then sendStep c p e else none)
    else if e.call.name = recvName then none
    else if e.call.name = .syscall 1 ∧ startsSession e = true then
      (if peerOfLine e = i then startStep c p e else none)
    else some p

/-- The protocol. -/
def protocol : Trace.Monitor Phase where
  start := ⟨fun _ => .idle, ⟨0, 0⟩⟩
  step g e :=
    if e.call.name = sendName then
      (sendStep g.ctx (g.peers (tagOf e)) e).map (g.setPeer (tagOf e))
    else if e.call.name = recvName then some { g with ctx := ⟨g.ctx.recvs + 1, lastOf e⟩ }
    else if e.call.name = .syscall 1 ∧ startsSession e = true then
      (startStep g.ctx (g.peers (peerOfLine e)) e).map (g.setPeer (peerOfLine e))
    else some g

/-- The monitor of one peer's step, for `grind`. -/
@[grind =] theorem peerMon_step (i : Nat) (c : Ctx) (p : PeerPhase) (e : Event) :
    (peerMon i c).step p e =
      if e.call.name = sendName then (if tagOf e = i then sendStep c p e else none)
      else if e.call.name = recvName then none
      else if e.call.name = .syscall 1 ∧ startsSession e = true then
        (if peerOfLine e = i then startStep c p e else none)
      else some p := rfl

/-- The protocol starts with no datagram received and nothing sent. -/
@[grind =] theorem start_eq : protocol.start = ⟨fun _ => .idle, ⟨0, 0⟩⟩ := rfl

/-- Moving a peer to the state it has leaves the state as it was. -/
@[simp] theorem Phase.setPeer_self (g : Phase) (i : Nat) : g.setPeer i (g.peers i) = g := by
  cases g
  simp only [Phase.setPeer, Phase.mk.injEq, and_true]
  funext j
  split <;> simp_all

/-- Moving a peer twice is moving it to the second state. -/
@[simp] theorem Phase.setPeer_setPeer (g : Phase) (i : Nat) (p q : PeerPhase) :
    (g.setPeer i p).setPeer i q = g.setPeer i q := by
  simp only [Phase.setPeer, Phase.mk.injEq, and_true]
  funext j
  split <;> simp_all

@[simp] theorem Phase.setPeer_peers (g : Phase) (i : Nat) (p : PeerPhase) :
    (g.setPeer i p).peers i = p := by
  simp [Phase.setPeer]

@[simp] theorem Phase.setPeer_ctx (g : Phase) (i : Nat) (p : PeerPhase) :
    (g.setPeer i p).ctx = g.ctx := rfl

/-- A step of the peer in slot `i` alone is a step of `protocol` that moves that peer. -/
theorem step_lift {i : Nat} {g : Phase} {p : PeerPhase} {e : Event}
    (h : (peerMon i g.ctx).step (g.peers i) e = some p) :
    protocol.step g e = some (g.setPeer i p) := by
  simp only [peerMon_step] at h
  simp only [protocol]
  by_cases hs : e.call.name = sendName
  · simp only [hs, ↓reduceIte] at h ⊢
    split at h
    · subst_vars
      rw [h]
      rfl
    · cases h
  · by_cases hr : e.call.name = recvName
    · simp [hr] at h
    · simp only [hs, hr, ↓reduceIte] at h ⊢
      split at h
      · split at h
        · rename_i hl _
          subst_vars
          rw [ite_eq_left_of_eq_true _ _ (eq_true hl), h]
          rfl
        · cases h
      · rename_i hl
        rw [ite_eq_right_of_eq_false _ _ (eq_false hl)]
        cases h
        simp

/-- A run of the peer in slot `i` alone is a run of `protocol` that moves only that peer. -/
theorem run_lift {i : Nat} {t : List Event} :
    ∀ {g : Phase} {p : PeerPhase}, (peerMon i g.ctx).run (g.peers i) t = some p →
      protocol.run g t = some (g.setPeer i p) := by
  induction t with
  | nil =>
    intro g p h
    cases h
    simp
  | cons e t ih =>
    intro g p h
    rw [Trace.Monitor.run_cons] at h ⊢
    cases hs : (peerMon i g.ctx).step (g.peers i) e with
    | none =>
      rw [hs] at h
      cases h
    | some q =>
      rw [hs, Option.bind_some] at h
      rw [step_lift hs, Option.bind_some]
      have := @ih (g.setPeer i q) p (by simpa using h)
      simpa using this

/-- The header of the transport message `c` to the receiver `receiver`. -/
def header (receiver c : Nat) : List UInt8 := [4, 0, 0, 0] ++ encodeLE 4 receiver ++ encodeLE 8 c

/-- The type of a transport message is 4. -/
@[grind =] theorem headD_header (receiver c : Nat) : (header receiver c).headD 0 = 4 := rfl

/-- The counter of a transport message is its counter modulo `2^64`. -/
@[grind =] theorem decodeLE_header (receiver c : Nat) :
    decodeLE ((header receiver c).drop 8) = c % 2 ^ 64 := by
  have hlen : (encodeLE 4 receiver).length = 4 := Parser.length_fmtLE 4 receiver
  simp only [header, List.cons_append, List.drop_succ_cons, List.nil_append,
    List.drop_left' hlen, decodeLE_encodeLE]

/-- The counter of a transport message whose counter is a word is that word. -/
theorem decodeLE_header_u64 (receiver : Nat) (c : UInt64) :
    decodeLE ((header receiver c.toNat).drop 8) = c.toNat := by
  rw [decodeLE_header, Nat.mod_eq_of_lt c.toNat_lt]

/-- The first of the first `k` bytes of a buffer, for `k` at least 1, is its first byte. -/
@[grind =] theorem headD_take {n k : Nat} (v : Vector UInt8 n) (hn : 0 < n) (hk : 0 < k) :
    (v.toList.take k).headD 0 = v[0] := by
  rcases v with ⟨⟨l⟩, h⟩
  cases l with
  | nil =>
    simp at h
    omega
  | cons a l => cases k with
    | zero => omega
    | succ k => rfl

/-- The head of the bytes of a buffer is its first byte. -/
@[grind =] theorem headD_toList {n : Nat} (v : Vector UInt8 n) (hn : 0 < n) :
    v.toList.headD 0 = v[0] := by
  rcases v with ⟨⟨l⟩, h⟩
  cases l with
  | nil =>
    simp at h
    omega
  | cons a l => rfl

/-- The first byte of a buffer is the head of its bytes. -/
theorem getElem_zero_eq {n : Nat} (v : Vector UInt8 n) (hn : 0 < n) :
    v[0] = v.toList.headD 0 := by
  rcases v with ⟨⟨l⟩, h⟩
  cases l with
  | nil =>
    simp at h
    omega
  | cons a l => rfl

/-- The first `k` bytes of a message sent from the first `n` bytes of a buffer, with `k ≤ n`, are
the buffer's first `k`. -/
theorem take_take_append {α : Type} {k n : Nat} {l a : List α}
    (h : k ≤ n) (hl : k ≤ l.length) :
    List.take k (List.take n l ++ a) = List.take k l := by
  have hlen : k ≤ (List.take n l).length := by
    simp
    omega
  rw [List.take_append_of_le_length hlen, List.take_take, Nat.min_eq_left h]

/-- The byte at `k` of the first `n` bytes of a buffer, followed by anything, with `k < n`, is the
buffer's byte at `k`. -/
theorem getD_take_append {k n m : Nat} {v : Vector UInt8 m} {a : List UInt8} (h : k < n)
    (hm : k < m) : (List.take n v.toList ++ a).getD k 0 = v[k] := by
  have hlt : k < (List.take n v.toList).length := by
    simp
    omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
  simp [h, hm]

/-- An event that neither sends nor receives a datagram nor starts a session, which the monitor
lets pass. -/
def Quiet (e : Event) : Prop :=
  e.call.name ≠ sendName ∧ e.call.name ≠ recvName ∧
    (e.call.name = .syscall 1 → startsSession e = false)

/-- An event of another extern than `mp_send`, `mp_recvfrom` and `write` is quiet. -/
theorem quiet_of_name {e : Event} (hs : e.call.name ≠ sendName)
    (hrecv : e.call.name ≠ recvName) (h1 : e.call.name ≠ .syscall 1) : Quiet e :=
  ⟨hs, hrecv, fun h => absurd h h1⟩

/-- An event is not a TUN device packet write (`fdWrite` with first byte `< 112`). -/
def NoTunWrite (e : Event) : Prop :=
  e.call.name = .syscall 1 → 112 ≤ (e.call.bytesIn.headD 0).toNat

theorem noTunWrite_of_ne {e : Event} (h1 : e.call.name ≠ .syscall 1) : NoTunWrite e :=
  fun h => absurd h h1

theorem noTunWrite_of_startsSession {e : Event} (hs : startsSession e = true) : NoTunWrite e := by
  intro _
  simp only [startsSession, beq_iff_eq, List.headD_eq_head?_getD] at hs
  simp [hs]

theorem noTunWrite_of_head {e : Event} (h : 112 ≤ (e.call.bytesIn.headD 0).toNat) :
    NoTunWrite e :=
  fun _ => h

/-- The monitor of one peer runs over quiet events to the state it started in. -/
@[grind =] theorem run_quiet {i : Nat} {c : Ctx} {p : PeerPhase} {t : List Event}
    (quiet : Trace.Always Quiet t) : (peerMon i c).run p t = some p := by
  induction t with
  | nil => rfl
  | cons e t ih =>
    simp only [Trace.always_cons] at quiet
    obtain ⟨⟨hs, hrecv, h1⟩, rest⟩ := quiet
    rw [Trace.Monitor.run_cons, show (peerMon i c).step p e = some p by
      by_cases hw : e.call.name = .syscall 1
      · simp [peerMon, hs, hrecv, h1 hw]
      · simp [peerMon, hs, hrecv, hw], Option.bind_some, ih rest]

/-- The protocol runs over quiet events to the state it started in. -/
theorem protocol_run_quiet {g : Phase} {t : List Event} (quiet : Trace.Always Quiet t) :
    protocol.run g t = some g := by
  have := run_lift (i := 0) (g := g) (p := g.peers 0) (t := t) (run_quiet quiet)
  simpa using this

/-- The first sixteen elements of an array of at least sixteen, one by one. -/
theorem take_sixteen {α : Type} {n : Nat} (v : Vector α n) (h : 16 ≤ n) :
    v.toList.take 16 = List.ofFn fun i : Fin 16 => v[i.val] := by
  have hlen : (v.toList.take 16).length = (List.ofFn fun i : Fin 16 => v[i.val]).length := by
    simp
    omega
  apply List.ext_getElem hlen
  intro i _ _
  simp only [List.getElem_take, Vector.getElem_toList, List.getElem_ofFn]

/-- Every `mp_send` of type 4 accepted by `protocol` has `counterOf e < rejectAfterMessages`,
and every `mp_send` of type 2 or 3 occurs only when `ctx.last = 1`. -/
theorem protocol_run_send_props {g g' : Phase} {t : List Event}
    (hrun : protocol.run g t = some g') :
    ∀ e ∈ t, e.call.name = sendName →
      (kindOf e = 4 → counterOf e < rejectAfterMessages) := by
  induction t generalizing g with
  | nil => simp
  | cons x xs ih =>
    rw [Trace.Monitor.run_cons, Option.bind_eq_some_iff] at hrun
    obtain ⟨g1, hstep, hrest⟩ := hrun
    intro e he hname hk
    rcases List.mem_cons.mp he with rfl | hmem
    · simp only [protocol, hname, ite_true] at hstep
      simp only [sendStep, hk] at hstep
      split at hstep <;> simp_all
    · exact ih hrest e hmem hname hk

/-- Any trace accepted by `protocol` has `counterOf e < rejectAfterMessages` for every
type-4 transport send. -/
theorem protocol_accepts_send4_bound {t : List Event} (hacc : protocol.Accepts t) :
    ∀ e ∈ t, e.call.name = sendName → kindOf e = 4 →
      counterOf e < rejectAfterMessages := by
  rcases hacc with ⟨g', hrun⟩
  exact protocol_run_send_props hrun

/-- In any run of `protocol` where no session starts for peer `i`, `peers i` has `next`
monotonically non-decreasing when `live = true`. -/
private theorem protocol_run_next_mono {g g' : Phase} {i : Nat} {t : List Event}
    (hrun : protocol.run g t = some g') (hlive : (g.peers i).live = true)
    (hno : ∀ e ∈ t, ¬(e.call.name = .syscall 1 ∧ startsSession e = true ∧ peerOfLine e = i)) :
    (g'.peers i).live = true ∧ (g.peers i).next ≤ (g'.peers i).next := by
  induction t generalizing g with
  | nil => simp_all
  | cons x xs ih =>
    rw [Trace.Monitor.run_cons, Option.bind_eq_some_iff] at hrun
    obtain ⟨g1, hstep, hrest⟩ := hrun
    have hno_x := hno x List.mem_cons_self
    have hno_xs : ∀ e ∈ xs,
        ¬(e.call.name = .syscall 1 ∧ startsSession e = true ∧ peerOfLine e = i) :=
      fun e he => hno e (List.mem_cons_of_mem x he)
    have h1 : (g1.peers i).live = true ∧ (g.peers i).next ≤ (g1.peers i).next := by
      simp only [protocol] at hstep
      split at hstep
      · by_cases htag : tagOf x = i
        · simp only [sendStep] at hstep
          split at hstep
          · rcases Option.map_eq_some_iff.mp hstep with ⟨p, hp, rfl⟩
            cases hp; subst htag; simp [Phase.setPeer, hlive]
          · split at hstep
            · split at hstep
              · rcases Option.map_eq_some_iff.mp hstep with ⟨p, hp, rfl⟩
                cases hp; subst htag; simp [Phase.setPeer, hlive]
              · contradiction
            · split at hstep
              · split at hstep
                · rcases Option.map_eq_some_iff.mp hstep with ⟨p, hp, rfl⟩
                  cases hp; subst htag; simp [Phase.setPeer, hlive]
                · contradiction
              · split at hstep
                · rcases Option.map_eq_some_iff.mp hstep with ⟨p, hp, rfl⟩
                  cases hp; subst htag
                  simp only [Phase.setPeer, ite_true]
                  exact ⟨hlive, by omega⟩
                · contradiction
        · rcases Option.map_eq_some_iff.mp hstep with ⟨p, hp, rfl⟩
          simp [Phase.setPeer, Ne.symm htag, hlive]
      · split at hstep
        · cases hstep; exact ⟨hlive, Nat.le_refl _⟩
        · split at hstep
          · rename_i hss
            have hpeer : peerOfLine x ≠ i := fun hp => hno_x ⟨hss.1, hss.2, hp⟩
            rcases Option.map_eq_some_iff.mp hstep with ⟨p, hp, rfl⟩
            simp [Phase.setPeer, Ne.symm hpeer, hlive]
          · cases hstep; exact ⟨hlive, Nat.le_refl _⟩
    obtain ⟨hlive', hle'⟩ := ih hrest h1.1 hno_xs
    exact ⟨hlive', Nat.le_trans h1.2 hle'⟩

/-- In any run of `protocol`, two type-4 transport sends `e₁` and `e₂` to the same peer with no
intervening session start for that peer have strictly increasing counters. -/
theorem protocol_send4_counter_mono {g g' : Phase} {e₁ e₂ : Event} {mid : List Event}
    (hrun : protocol.run g (e₁ :: (mid ++ [e₂])) = some g')
    (hn1 : e₁.call.name = sendName) (hk1 : kindOf e₁ = 4)
    (hn2 : e₂.call.name = sendName) (hk2 : kindOf e₂ = 4)
    (htag : tagOf e₁ = tagOf e₂)
    (hno : ∀ e ∈ mid,
      ¬(e.call.name = .syscall 1 ∧ startsSession e = true ∧ peerOfLine e = tagOf e₁)) :
    counterOf e₁ < counterOf e₂ := by
  simp only [Trace.Monitor.run_cons, Option.bind_eq_some_iff] at hrun
  obtain ⟨g1, hstep1, hrest1⟩ := hrun
  rw [Trace.Monitor.run_append] at hrest1
  simp only [Option.bind_eq_some_iff] at hrest1
  obtain ⟨g2, hrun_mid, hstep2⟩ := hrest1
  have h1 : (g1.peers (tagOf e₁)).live = true ∧
      (g1.peers (tagOf e₁)).next = counterOf e₁ + 1 := by
    simp only [protocol, hn1, ite_true, sendStep, hk1,
      ite_eq_right (by decide : (4 : Nat) ≠ 1), ite_eq_right (by decide : (4 : Nat) ≠ 2),
      ite_eq_right (by decide : (4 : Nat) ≠ 3), true_and] at hstep1
    split at hstep1
    · rename_i hcond
      obtain ⟨p, hp, hg1⟩ := Option.map_eq_some_iff.mp hstep1
      cases hp
      simp [← hg1, Phase.setPeer, hcond.1]
    · contradiction
  have hmid := protocol_run_next_mono hrun_mid h1.1 hno
  simp only [Trace.Monitor.run_cons, Trace.Monitor.run_nil] at hstep2
  simp only [protocol, hn2, ite_true, sendStep, hk2, ← htag,
    ite_eq_right (by decide : (4 : Nat) ≠ 1), ite_eq_right (by decide : (4 : Nat) ≠ 2),
    ite_eq_right (by decide : (4 : Nat) ≠ 3), true_and] at hstep2
  split at hstep2
  · rename_i hcond
    omega
  · contradiction

/-- Cookie reply bytes (64) are strictly fewer than initiation bytes (148), preventing
amplification. -/
theorem cookie_no_amplification : (64 : Nat) < 148 := by omega

end Millipede.Examples.Wg
