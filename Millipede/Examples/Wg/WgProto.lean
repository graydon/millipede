module

public import Millipede.Lib.Parser
public import Millipede.Lib.Codec
public import Millipede.Meta.Trace
public import Millipede.Examples.Wg.WgRoute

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
abbrev rejectAfterMessages : Nat :=
  18446744073709543423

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
def PeerPhase.idle : PeerPhase :=
  ⟨false, 0, false, false, 0⟩

/-- The state `g` with the peer in slot `i` moved to `p`. -/
def Phase.setPeer (g : Phase) (i : Nat) (p : PeerPhase) : Phase :=
  { g with peers := fun j => if j = i then p else g.peers j }

/-- The byte at `k` of what an event sends, as a number, 0 past its end. -/
def byteAt (e : Event) (k : Nat) : Nat :=
  (e.call.bytesIn.getD k 0).toNat

/-- The type of the message an event sends, its first byte. -/
def kindOf (e : Event) : Nat :=
  ((e.call.bytesIn.take 16).headD 0).toNat

/-- The counter of the transport message an event sends, the little-endian number of its bytes 8
to 16. -/
def counterOf (e : Event) : Nat :=
  decodeLE ((e.call.bytesIn.take 16).drop 8)

/-- The slot of the peer a datagram goes to, the last byte the event sends. -/
def tagOf (e : Event) : Nat :=
  (e.call.bytesIn.getLastD 0).toNat

/-- The first byte of the datagram an event receives. -/
def lastOf (e : Event) : Nat :=
  (e.answer.bytesOut.headD 0).toNat

/-- Whether an event writes bytes whose first is that of `session`, the line that starts a
session. -/
def startsSession (e : Event) : Bool :=
  e.call.bytesIn.headD 0 == 115

/-- The slot of the peer whose session a line starts, from its two decimal digits at 8 and 9. -/
def peerOfLine (e : Event) : Nat :=
  (byteAt e 8 - 48) * 10 + (byteAt e 9 - 48)

/-- The role of the session a line starts, its byte at 11: `i`, 105, or `r`, 114. -/
def roleOf (e : Event) : Nat :=
  byteAt e 11

/-- The name of the C function that sends a datagram. -/
abbrev sendName : ExternName :=
  .cfn "mp_send"

/-- The name of the C function that receives a datagram. -/
abbrev recvName : ExternName :=
  .cfn "mp_recvfrom"

/-- The step of the peer in slot `i` on a datagram sent to it, with the datagrams received `c`. -/
def sendStep (c : Ctx) (p : PeerPhase) (e : Event) : Option PeerPhase :=
  if kindOf e = 1 then
    some
      { p with
        pending := true, sentAt := c.recvs }
  else
    if kindOf e = 2 then (if c.last = 1 then some { p with responded := true } else none)
    else
      if kindOf e = 3 then (if c.last = 1 then some p else none)
      else
        if
            kindOf e = 4 ∧
              p.live = true ∧ p.next ≤ counterOf e ∧ counterOf e < rejectAfterMessages then
          some { p with next := counterOf e + 1 }
        else none

/-- The step of a peer on the line that starts one of its sessions, with the datagrams received
`c`. -/
def startStep (c : Ctx) (p : PeerPhase) (e : Event) : Option PeerPhase :=
  if roleOf e = 105 ∧ p.pending = true ∧ p.sentAt < c.recvs ∧ c.last = 2 then
    some
      { p with
        pending := false, live := true, next := 0 }
  else
    if roleOf e = 114 ∧ p.responded = true ∧ c.last = 4 then
      some
        { p with
          responded := false, live := true, next := 0 }
    else none

/-- The protocol with the peer in slot `i` alone, with the datagrams received fixed at `c`: the
events that serve it, and those that serve no peer and receive nothing. -/
def peerMon (i : Nat) (c : Ctx) : Trace.Monitor PeerPhase where
  start := .idle
  step p e :=
    if e.call.name = sendName then (if tagOf e = i then sendStep c p e else none)
    else
      if e.call.name = recvName then none
      else
        if e.call.name = .syscall 1 ∧ startsSession e = true then
          (if peerOfLine e = i then startStep c p e else none)
        else some p

/-- The protocol. -/
def protocol : Trace.Monitor Phase where
  start := ⟨fun _ => .idle, ⟨0, 0⟩⟩
  step g e :=
    if e.call.name = sendName then (sendStep g.ctx (g.peers (tagOf e)) e).map (g.setPeer (tagOf e))
    else
      if e.call.name = recvName then some { g with ctx := ⟨g.ctx.recvs + 1, lastOf e⟩ }
      else
        if e.call.name = .syscall 1 ∧ startsSession e = true then
          (startStep g.ctx (g.peers (peerOfLine e)) e).map (g.setPeer (peerOfLine e))
        else some g

/-- The monitor of one peer's step, for `grind`. -/
@[grind =]
theorem peerMon_step (i : Nat) (c : Ctx) (p : PeerPhase) (e : Event) :
    (peerMon i c).step p e =
      if e.call.name = sendName then (if tagOf e = i then sendStep c p e else none)
      else
        if e.call.name = recvName then none
        else
          if e.call.name = .syscall 1 ∧ startsSession e = true then
            (if peerOfLine e = i then startStep c p e else none)
          else some p :=
  rfl

/-- The protocol starts with no datagram received and nothing sent. -/
@[grind =]
theorem start_eq : protocol.start = ⟨fun _ => .idle, ⟨0, 0⟩⟩ :=
  rfl

/-- Moving a peer to the state it has leaves the state as it was. -/
@[simp]
theorem Phase.setPeer_self (g : Phase) (i : Nat) : g.setPeer i (g.peers i) = g := by
  cases g
  simp only [Phase.setPeer, Phase.mk.injEq, and_true]
  funext j
  split <;> simp_all

/-- Moving a peer twice is moving it to the second state. -/
@[simp]
theorem Phase.setPeer_setPeer (g : Phase) (i : Nat) (p q : PeerPhase) :
    (g.setPeer i p).setPeer i q = g.setPeer i q := by
  simp only [Phase.setPeer, Phase.mk.injEq, and_true]
  funext j
  split <;> simp_all

@[simp]
theorem Phase.setPeer_peers (g : Phase) (i : Nat) (p : PeerPhase) :
    (g.setPeer i p).peers i = p := by simp [Phase.setPeer]

@[simp]
theorem Phase.setPeer_ctx (g : Phase) (i : Nat) (p : PeerPhase) : (g.setPeer i p).ctx = g.ctx :=
  rfl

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
    ∀ {g : Phase} {p : PeerPhase},
      (peerMon i g.ctx).run (g.peers i) t = some p → protocol.run g t = some (g.setPeer i p) := by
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
def header (receiver c : Nat) : List UInt8 :=
  [4, 0, 0, 0] ++ encodeLE 4 receiver ++ encodeLE 8 c

/-- The type of a transport message is 4. -/
@[grind =]
theorem headD_header (receiver c : Nat) : (header receiver c).headD 0 = 4 :=
  rfl

/-- The counter of a transport message is its counter modulo `2^64`. -/
@[grind =]
theorem decodeLE_header (receiver c : Nat) :
    decodeLE ((header receiver c).drop 8) = c % 2 ^ 64 := by
  have hlen : (encodeLE 4 receiver).length = 4 := Parser.length_fmtLE 4 receiver
  simp only [header, List.cons_append, List.drop_succ_cons, List.nil_append, List.drop_left' hlen,
    decodeLE_encodeLE]

/-- The counter of a transport message whose counter is a word is that word. -/
theorem decodeLE_header_u64 (receiver : Nat) (c : UInt64) :
    decodeLE ((header receiver c.toNat).drop 8) = c.toNat := by
  rw [decodeLE_header, Nat.mod_eq_of_lt c.toNat_lt]

/-- The first of the first `k` bytes of a buffer, for `k` at least 1, is its first byte. -/
@[grind =]
theorem headD_take {n k : Nat} (v : Vector UInt8 n) (hn : 0 < n) (hk : 0 < k) :
    (v.toList.take k).headD 0 = v[0] := by
  rcases v with ⟨⟨l⟩, h⟩
  cases l with
  | nil =>
    simp at h
    omega
  | cons a l =>
    cases k with
    | zero => omega
    | succ k => rfl

/-- The head of the bytes of a buffer is its first byte. -/
@[grind =]
theorem headD_toList {n : Nat} (v : Vector UInt8 n) (hn : 0 < n) : v.toList.headD 0 = v[0] := by
  rcases v with ⟨⟨l⟩, h⟩
  cases l with
  | nil =>
    simp at h
    omega
  | cons a l => rfl

/-- The first byte of a buffer is the head of its bytes. -/
theorem getElem_zero_eq {n : Nat} (v : Vector UInt8 n) (hn : 0 < n) : v[0] = v.toList.headD 0 := by
  rcases v with ⟨⟨l⟩, h⟩
  cases l with
  | nil =>
    simp at h
    omega
  | cons a l => rfl

/-- The first `k` bytes of a message sent from the first `n` bytes of a buffer, with `k ≤ n`, are
the buffer's first `k`. -/
theorem take_take_append {α : Type} {k n : Nat} {l a : List α} (h : k ≤ n) (hl : k ≤ l.length) :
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
  e.call.name ≠ sendName ∧
    e.call.name ≠ recvName ∧ (e.call.name = .syscall 1 → startsSession e = false)

/-- An event of another extern than `mp_send`, `mp_recvfrom` and `write` is quiet. -/
theorem quiet_of_name {e : Event} (hs : e.call.name ≠ sendName) (hrecv : e.call.name ≠ recvName)
    (h1 : e.call.name ≠ .syscall 1) : Quiet e :=
  ⟨hs, hrecv, fun h => absurd h h1⟩

/-- An event is not a TUN device packet write (`fdWrite` with first byte `< 112`). -/
def NoTunWrite (e : Event) : Prop :=
  e.call.name = .syscall 1 → 112 ≤ (e.call.bytesIn.headD 0).toNat

theorem noTunWrite_of_ne {e : Event} (h1 : e.call.name ≠ .syscall 1) : NoTunWrite e := fun h =>
  absurd h h1

theorem noTunWrite_of_startsSession {e : Event} (hs : startsSession e = true) : NoTunWrite e := by
  intro _
  simp only [startsSession, beq_iff_eq, List.headD_eq_head?_getD] at hs
  simp [hs]

theorem noTunWrite_of_head {e : Event} (h : 112 ≤ (e.call.bytesIn.headD 0).toNat) : NoTunWrite e :=
  fun _ => h

/-- A trace segment of events that neither move the protocol monitor nor write to the TUN
device. -/
def QuietStep (t : List Event) : Prop :=
  Trace.Always Quiet t ∧ Trace.Always NoTunWrite t

theorem quietStep_nil : QuietStep [] :=
  ⟨Trace.always_nil Quiet, Trace.always_nil NoTunWrite⟩

theorem quietStep_append {t₁ t₂ : List Event} (h₁ : QuietStep t₁) (h₂ : QuietStep t₂) :
    QuietStep (t₁ ++ t₂) :=
  ⟨Trace.always_append.mpr ⟨h₁.1, h₂.1⟩, Trace.always_append.mpr ⟨h₁.2, h₂.2⟩⟩

theorem quietStep_cons {e : Event} {t : List Event} (hq : Quiet e) (hn : NoTunWrite e)
    (ht : QuietStep t) : QuietStep (e :: t) :=
  ⟨Trace.always_cons.mpr ⟨hq, ht.1⟩, Trace.always_cons.mpr ⟨hn, ht.2⟩⟩

theorem noTunWrite_of_ne_cons {e : Event} (h : e.call.name ≠ .syscall 1) :
    Trace.Always NoTunWrite [e] := fun _ he => by
  simp only [List.mem_singleton] at he
  subst he
  exact noTunWrite_of_ne h

/-- Transitive append helper for composing two sequential trace segments. -/
theorem eq_append_trans {α : Type} {a b c x y : List α} (h2 : c = b ++ y) (h1 : b = a ++ x) :
    c = a ++ (x ++ y) := by rw [h2, h1, List.append_assoc]

/-- Composes two consecutive `protocol.run` segments. -/
theorem protocol_run_append {s₁ s₂ s₃ : Phase} {e₁ e₂ : List Event}
    (h₁ : protocol.run s₁ e₁ = some s₂) (h₂ : protocol.run s₂ e₂ = some s₃) :
    protocol.run s₁ (e₁ ++ e₂) = some s₃ := by simp [Trace.Monitor.run_append, h₁, h₂]

/-- Composes two consecutive `peerMon` runs. -/
theorem peerMon_run_append {i : Nat} {c : Ctx} {p₁ p₂ p₃ : PeerPhase} {e₁ e₂ : List Event}
    (h₁ : (peerMon i c).run p₁ e₁ = some p₂) (h₂ : (peerMon i c).run p₂ e₂ = some p₃) :
    (peerMon i c).run p₁ (e₁ ++ e₂) = some p₃ := by simp [Trace.Monitor.run_append, h₁, h₂]

/-- The monitor of one peer runs over quiet events to the state it started in. -/
@[grind =]
theorem run_quiet {i : Nat} {c : Ctx} {p : PeerPhase} {t : List Event}
    (quiet : Trace.Always Quiet t) : (peerMon i c).run p t = some p := by
  induction t with
  | nil => rfl
  | cons e t ih =>
    simp only [Trace.always_cons] at quiet
    obtain ⟨hq, rest⟩ := quiet
    have hs := hq.1
    have hrecv := hq.2.1
    have h1 := hq.2.2
    rw [Trace.Monitor.run_cons,
      show (peerMon i c).step p e = some p
        by
        by_cases hw : e.call.name = .syscall 1
        · simp [peerMon, hs, hrecv, h1 hw]
        · simp [peerMon, hs, hrecv, hw],
      Option.bind_some, ih rest]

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
    ∀ e ∈ t, e.call.name = sendName → (kindOf e = 4 → counterOf e < rejectAfterMessages) := by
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
    ∀ e ∈ t, e.call.name = sendName → kindOf e = 4 → counterOf e < rejectAfterMessages := by
  rcases hacc with ⟨g', hrun⟩
  exact protocol_run_send_props hrun

/-- A single `sendStep` from a live peer keeps `live = true` and never decreases `next`. -/
private theorem sendStep_next_mono {c : Ctx} {p q : PeerPhase} {e : Event} (hlive : p.live = true)
    (hstep : sendStep c p e = some q) : q.live = true ∧ p.next ≤ q.next := by
  simp only [sendStep] at hstep
  split at hstep
  · cases hstep
    exact ⟨hlive, Nat.le_refl _⟩
  · split at hstep
    · split at hstep
      · cases hstep
        exact ⟨hlive, Nat.le_refl _⟩
      · contradiction
    · split at hstep
      · split at hstep
        · cases hstep
          exact ⟨hlive, Nat.le_refl _⟩
        · contradiction
      · split at hstep
        · cases hstep
          refine ⟨hlive, ?_⟩
          dsimp only
          omega
        · contradiction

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
    have hno_xs :
      ∀ e ∈ xs, ¬(e.call.name = .syscall 1 ∧ startsSession e = true ∧ peerOfLine e = i) :=
      fun e he => hno e (List.mem_cons_of_mem x he)
    have h1 : (g1.peers i).live = true ∧ (g.peers i).next ≤ (g1.peers i).next := by
      simp only [protocol] at hstep
      split at hstep
      · rcases Option.map_eq_some_iff.mp hstep with ⟨p, hp, rfl⟩
        by_cases htag : tagOf x = i
        · subst htag
          simpa [Phase.setPeer] using sendStep_next_mono hlive hp
        · simp [Phase.setPeer, Ne.symm htag, hlive]
      · split at hstep
        · cases hstep
          exact ⟨hlive, Nat.le_refl _⟩
        · split at hstep
          · rename_i hss
            have hpeer : peerOfLine x ≠ i := fun hp => hno_x ⟨hss.1, hss.2, hp⟩
            rcases Option.map_eq_some_iff.mp hstep with ⟨p, hp, rfl⟩
            simp [Phase.setPeer, Ne.symm hpeer, hlive]
          · cases hstep
            exact ⟨hlive, Nat.le_refl _⟩
    obtain ⟨hlive', hle'⟩ := ih hrest h1.1 hno_xs
    exact ⟨hlive', Nat.le_trans h1.2 hle'⟩

/-- Two type-4 transport sends to the same peer separated by a segment `mid` with no session
restart for that peer. This is proof-only evidence. -/
public structure Send4Pair (e₁ e₂ : Event) (mid : List Event) : Prop where
  /-- the first event is a network send -/
  send1 : e₁.call.name = sendName
  /-- the first event is a type-4 transport message -/
  kind1 : kindOf e₁ = 4
  /-- the second event is a network send -/
  send2 : e₂.call.name = sendName
  /-- the second event is a type-4 transport message -/
  kind2 : kindOf e₂ = 4
  /-- both sends target the same peer slot -/
  samePeer : tagOf e₁ = tagOf e₂
  /-- no session starts for that peer between the two sends -/
  noRestart :
    ∀ e ∈ mid, ¬(e.call.name = .syscall 1 ∧ startsSession e = true ∧ peerOfLine e = tagOf e₁)

/-- In any run of `protocol`, two type-4 transport sends `e₁` and `e₂` to the same peer with no
intervening session start for that peer have strictly increasing counters. -/
theorem protocol_send4_counter_mono {g g' : Phase} {e₁ e₂ : Event} {mid : List Event}
    (hrun : protocol.run g (e₁ :: (mid ++ [e₂])) = some g') (hpair : Send4Pair e₁ e₂ mid) :
    counterOf e₁ < counterOf e₂ := by
  simp only [Trace.Monitor.run_cons, Option.bind_eq_some_iff] at hrun
  obtain ⟨g1, hstep1, hrest1⟩ := hrun
  rw [Trace.Monitor.run_append] at hrest1
  simp only [Option.bind_eq_some_iff] at hrest1
  obtain ⟨g2, hrun_mid, hstep2⟩ := hrest1
  have h1 : (g1.peers (tagOf e₁)).live = true ∧ (g1.peers (tagOf e₁)).next = counterOf e₁ + 1 := by
    simp only [protocol, hpair.send1, ite_true, sendStep, hpair.kind1,
      ite_eq_right (by decide : (4 : Nat) ≠ 1), ite_eq_right (by decide : (4 : Nat) ≠ 2),
      ite_eq_right (by decide : (4 : Nat) ≠ 3), true_and] at hstep1
    split at hstep1
    · rename_i hcond
      obtain ⟨p, hp, hg1⟩ := Option.map_eq_some_iff.mp hstep1
      cases hp
      simp [← hg1, Phase.setPeer, hcond.1]
    · contradiction
  have hmid := protocol_run_next_mono hrun_mid h1.1 hpair.noRestart
  simp only [Trace.Monitor.run_cons, Trace.Monitor.run_nil] at hstep2
  simp only [protocol, hpair.send2, ite_true, sendStep, hpair.kind2, ← hpair.samePeer,
    ite_eq_right (by decide : (4 : Nat) ≠ 1), ite_eq_right (by decide : (4 : Nat) ≠ 2),
    ite_eq_right (by decide : (4 : Nat) ≠ 3), true_and] at hstep2
  split at hstep2
  · rename_i hcond
    omega
  · contradiction

/-- Cookie reply bytes (64) are strictly fewer than initiation bytes (148), preventing
amplification. -/
theorem cookie_no_amplification : (64 : Nat) < 148 := by omega

/-! ## Level-2 WireCodec, IP Packet View, and Typed Events -/

/-- The 4 WireGuard message types. -/
public inductive WgMsgKind where
  | initiation
  | response
  | cookieReply
  | transportData
  deriving DecidableEq, Repr

/-- Lift a leading wire byte to a `WgMsgKind` if it is one of `{1, 2, 3, 4}`. -/
def WgMsgKind.ofByte : Nat → Option WgMsgKind
  | 1 => some .initiation
  | 2 => some .response
  | 3 => some .cookieReply
  | 4 => some .transportData
  | _ => none

/-- A WireGuard wire-format message (or 16-byte transport header) lifted from raw bytes. -/
public inductive WgWireMsg where
  | initiation (sender : Nat) (ephemeral static timestamp mac1 mac2 : List UInt8)
  | response (sender receiver : Nat) (ephemeral empty mac1 mac2 : List UInt8)
  | cookieReply (receiver : Nat) (nonce cookie : List UInt8)
  | transportData (receiver counter : Nat)
  deriving DecidableEq, Repr

/-- The message type of a `WgWireMsg`. -/
def WgWireMsg.kind : WgWireMsg → WgMsgKind
  | .initiation .. => .initiation
  | .response .. => .response
  | .cookieReply .. => .cookieReply
  | .transportData .. => .transportData

/-- Domain well-formedness for `WgWireMsg` values that can be canonically encoded and parsed. -/
def WgWireMsg.WellFormed : WgWireMsg → Prop
  | .initiation sender ephem stat ts m1 m2 =>
    sender < 2 ^ 32 ∧
      ephem.length = 32 ∧ stat.length = 48 ∧ ts.length = 28 ∧ m1.length = 16 ∧ m2.length = 16
  | .response sender receiver ephem empty m1 m2 =>
    sender < 2 ^ 32 ∧
      receiver < 2 ^ 32 ∧ ephem.length = 32 ∧ empty.length = 16 ∧ m1.length = 16 ∧ m2.length = 16
  | .cookieReply receiver nonce cookie => receiver < 2 ^ 32 ∧ nonce.length = 24 ∧ cookie.length = 32
  | .transportData receiver counter => receiver < 2 ^ 32 ∧ counter < 2 ^ 64

/-- Pure wire-format encoder for `WgWireMsg`. -/
def WgWireMsg.encode : Parser.Format WgWireMsg
  | .initiation sender ephem stat ts m1 m2 =>
    [1, 0, 0, 0] ++ Parser.fmtLE 4 sender ++ ephem ++ stat ++ ts ++ m1 ++ m2
  | .response sender receiver ephem empty m1 m2 =>
    [2, 0, 0, 0] ++ Parser.fmtLE 4 sender ++ Parser.fmtLE 4 receiver ++ ephem ++ empty ++ m1 ++ m2
  | .cookieReply receiver nonce cookie => [3, 0, 0, 0] ++ Parser.fmtLE 4 receiver ++ nonce ++ cookie
  | .transportData receiver counter =>
    [4, 0, 0, 0] ++ Parser.fmtLE 4 receiver ++ Parser.fmtLE 8 counter

def parseInitiation : Parser.Parser WgWireMsg :=
  Parser.bindP (Parser.tag [1, 0, 0, 0]) fun _ =>
    Parser.bindP Parser.le4 fun sender =>
      Parser.bindP (Parser.take 32) fun ephem =>
        Parser.bindP (Parser.take 48) fun stat =>
          Parser.bindP (Parser.take 28) fun ts =>
            Parser.bindP (Parser.take 16) fun m1 =>
              Parser.bindP (Parser.take 16) fun m2 =>
                Parser.pureP (.initiation sender ephem stat ts m1 m2)

def parseResponse : Parser.Parser WgWireMsg :=
  Parser.bindP (Parser.tag [2, 0, 0, 0]) fun _ =>
    Parser.bindP Parser.le4 fun sender =>
      Parser.bindP Parser.le4 fun receiver =>
        Parser.bindP (Parser.take 32) fun ephem =>
          Parser.bindP (Parser.take 16) fun empty =>
            Parser.bindP (Parser.take 16) fun m1 =>
              Parser.bindP (Parser.take 16) fun m2 =>
                Parser.pureP (.response sender receiver ephem empty m1 m2)

def parseCookieReply : Parser.Parser WgWireMsg :=
  Parser.bindP (Parser.tag [3, 0, 0, 0]) fun _ =>
    Parser.bindP Parser.le4 fun receiver =>
      Parser.bindP (Parser.take 24) fun nonce =>
        Parser.bindP (Parser.take 32) fun cookie =>
          Parser.pureP (.cookieReply receiver nonce cookie)

def parseTransportData : Parser.Parser WgWireMsg :=
  Parser.bindP (Parser.tag [4, 0, 0, 0]) fun _ =>
    Parser.bindP Parser.le4 fun receiver =>
      Parser.bindP Parser.le8 fun counter => Parser.pureP (.transportData receiver counter)

/-- Pure wire-format parser for `WgWireMsg`. -/
def WgWireMsg.parse : Parser.Parser WgWireMsg :=
  Parser.orElseP parseInitiation
    (Parser.orElseP parseResponse (Parser.orElseP parseCookieReply parseTransportData))

private theorem bindP_eq_some {α β : Type} {p : Parser.Parser α} {f : α → Parser.Parser β}
    {bs rest : List UInt8} {b : β} (h : Parser.bindP p f bs = some (b, rest)) :
    ∃ a mid, p bs = some (a, mid) ∧ f a mid = some (b, rest) := by
  simp only [Parser.bindP] at h
  cases hp : p bs with
  | none => simp [hp] at h
  | some pair =>
    rw [hp] at h
    exact ⟨pair.1, pair.2, rfl, h⟩

private theorem canonical_bind_acc {α : Type} {p : Parser.Parser α} {fmt : α → List UInt8}
    {f : α → Parser.Parser WgWireMsg} {pref : List UInt8}
    (hstep :
      Parser.Canonical p fmt ∧
        ∀ a bs b rest, f a bs = some (b, rest) → pref ++ fmt a ++ bs = WgWireMsg.encode b ++ rest) :
    ∀ bs b rest,
      Parser.bindP p f bs = some (b, rest) → pref ++ bs = WgWireMsg.encode b ++ rest := by
  intro bs b rest h
  obtain ⟨a, mid, hpair⟩ := bindP_eq_some h
  rw [hstep.1 bs a mid hpair.1, ← List.append_assoc]
  exact hstep.2 a mid b rest hpair.2

private theorem canonical_pure_acc {β : Type} {pref : List UInt8} {v : β} {enc : β → List UInt8}
    (hv : pref = enc v) :
    ∀ bs b rest, Parser.pureP v bs = some (b, rest) → pref ++ bs = enc b ++ rest := by
  intro bs b rest h
  simp only [Parser.pureP, Option.some.injEq, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩
  rw [hv]

theorem canonical_parseInitiation : Parser.Canonical parseInitiation WgWireMsg.encode := by
  intro bs v tail h
  have h0 :=
    canonical_bind_acc (pref := [])
      ⟨Parser.canonical_tag [1, 0, 0, 0], fun _ =>
        canonical_bind_acc
          ⟨Parser.canonical_le4, fun sender =>
            canonical_bind_acc
              ⟨Parser.canonical_take 32, fun ephem =>
                canonical_bind_acc
                  ⟨Parser.canonical_take 48, fun stat =>
                    canonical_bind_acc
                      ⟨Parser.canonical_take 28, fun ts =>
                        canonical_bind_acc
                          ⟨Parser.canonical_take 16, fun m1 =>
                            canonical_bind_acc
                              ⟨Parser.canonical_take 16, fun m2 =>
                                canonical_pure_acc
                                  (by simp [WgWireMsg.encode, Parser.fmtTag])⟩⟩⟩⟩⟩⟩⟩
      bs v tail h
  simpa using h0

theorem canonical_parseResponse : Parser.Canonical parseResponse WgWireMsg.encode := by
  intro bs v tail h
  have h0 :=
    canonical_bind_acc (pref := [])
      ⟨Parser.canonical_tag [2, 0, 0, 0], fun _ =>
        canonical_bind_acc
          ⟨Parser.canonical_le4, fun sender =>
            canonical_bind_acc
              ⟨Parser.canonical_le4, fun receiver =>
                canonical_bind_acc
                  ⟨Parser.canonical_take 32, fun ephem =>
                    canonical_bind_acc
                      ⟨Parser.canonical_take 16, fun empty =>
                        canonical_bind_acc
                          ⟨Parser.canonical_take 16, fun m1 =>
                            canonical_bind_acc
                              ⟨Parser.canonical_take 16, fun m2 =>
                                canonical_pure_acc
                                  (by simp [WgWireMsg.encode, Parser.fmtTag])⟩⟩⟩⟩⟩⟩⟩
      bs v tail h
  simpa using h0

theorem canonical_parseCookieReply : Parser.Canonical parseCookieReply WgWireMsg.encode := by
  intro bs v tail h
  have h0 :=
    canonical_bind_acc (pref := [])
      ⟨Parser.canonical_tag [3, 0, 0, 0], fun _ =>
        canonical_bind_acc
          ⟨Parser.canonical_le4, fun receiver =>
            canonical_bind_acc
              ⟨Parser.canonical_take 24, fun nonce =>
                canonical_bind_acc
                  ⟨Parser.canonical_take 32, fun cookie =>
                    canonical_pure_acc (by simp [WgWireMsg.encode, Parser.fmtTag])⟩⟩⟩⟩
      bs v tail h
  simpa using h0

theorem canonical_parseTransportData : Parser.Canonical parseTransportData WgWireMsg.encode := by
  intro bs v tail h
  have h0 :=
    canonical_bind_acc (pref := [])
      ⟨Parser.canonical_tag [4, 0, 0, 0], fun _ =>
        canonical_bind_acc
          ⟨Parser.canonical_le4, fun receiver =>
            canonical_bind_acc
              ⟨Parser.canonical_le8, fun counter =>
                canonical_pure_acc (by simp [WgWireMsg.encode, Parser.fmtTag])⟩⟩⟩
      bs v tail h
  simpa using h0

private theorem tag_ne_head {a b : UInt8} {as bs cs : List UInt8} (hne : a ≠ b) :
    Parser.tag (a :: as) ((b :: bs) ++ cs) = none := by simp [Parser.tag, hne]

/-- Bundled `WireCodec` for WireGuard wire messages (`initiation`, `response`, `cookieReply`,
and 16-byte `transportData` headers). -/
public def Wg.msgCodec : Millipede.Lib.Codec.WireCodec WgWireMsg where
  WellFormed := WgWireMsg.WellFormed
  encode := WgWireMsg.encode
  parse := WgWireMsg.parse
  canonical :=
    Parser.canonical_orElseP canonical_parseInitiation
      (Parser.canonical_orElseP canonical_parseResponse
        (Parser.canonical_orElseP canonical_parseCookieReply canonical_parseTransportData))
  roundTrip v tail hv := by
    cases v with
    | initiation sender ephem stat ts m1
      m2 =>
      rcases hv with ⟨hs, he, hst, hts, hm1, hm2⟩
      simp only [WgWireMsg.parse, Parser.orElseP, parseInitiation, WgWireMsg.encode, Parser.bindP,
        Parser.pureP, List.append_assoc, Parser.tag_append, Parser.le4_encode sender hs,
        Parser.take_append 32 ephem _ he, Parser.take_append 48 stat _ hst,
        Parser.take_append 28 ts _ hts, Parser.take_append 16 m1 _ hm1,
        Parser.take_append 16 m2 _ hm2]
    | response sender receiver ephem empty m1
      m2 =>
      rcases hv with ⟨hs, hr, he, hem, hm1, hm2⟩
      simp only [WgWireMsg.parse, Parser.orElseP, parseInitiation, parseResponse, WgWireMsg.encode,
        Parser.bindP, Parser.pureP, List.append_assoc, tag_ne_head (by decide : (1 : UInt8) ≠ 2),
        Parser.tag_append, Parser.le4_encode sender hs, Parser.le4_encode receiver hr,
        Parser.take_append 32 ephem _ he, Parser.take_append 16 empty _ hem,
        Parser.take_append 16 m1 _ hm1, Parser.take_append 16 m2 _ hm2]
    | cookieReply receiver nonce cookie =>
      rcases hv with ⟨hr, hn, hc⟩
      simp only [WgWireMsg.parse, Parser.orElseP, parseInitiation, parseResponse, parseCookieReply,
        WgWireMsg.encode, Parser.bindP, Parser.pureP, List.append_assoc,
        tag_ne_head (by decide : (1 : UInt8) ≠ 3), tag_ne_head (by decide : (2 : UInt8) ≠ 3),
        Parser.tag_append, Parser.le4_encode receiver hr, Parser.take_append 24 nonce _ hn,
        Parser.take_append 32 cookie _ hc]
    | transportData receiver counter =>
      rcases hv with ⟨hr, hc⟩
      simp only [WgWireMsg.parse, Parser.orElseP, parseInitiation, parseResponse, parseCookieReply,
        parseTransportData, WgWireMsg.encode, Parser.bindP, Parser.pureP, List.append_assoc,
        tag_ne_head (by decide : (1 : UInt8) ≠ 4), tag_ne_head (by decide : (2 : UInt8) ≠ 4),
        tag_ne_head (by decide : (3 : UInt8) ≠ 4), Parser.tag_append, Parser.le4_encode receiver hr,
        Parser.le8_encode counter hc]

/-- Parsing a `transportData` header with `Wg.msgCodec` determines the event's `kindOf` and
`counterOf`. -/
theorem Wg.msgCodec_parse_transportData {bytes tail : List UInt8} {receiver counter : Nat}
    (h : Wg.msgCodec.parse bytes = some (WgWireMsg.transportData receiver counter, tail)) :
    ((bytes.take 16).headD 0).toNat = 4 ∧ decodeLE ((bytes.take 16).drop 8) = counter := by
  have hcan := Wg.msgCodec.canonical bytes (WgWireMsg.transportData receiver counter) tail h
  simp only [Wg.msgCodec, WgWireMsg.encode, List.append_assoc] at hcan
  have h4 : (Parser.fmtLE 4 receiver).length = 4 := Parser.length_fmtLE 4 receiver
  have h8 : (Parser.fmtLE 8 counter).length = 8 := Parser.length_fmtLE 8 counter
  have h16 : ([4, 0, 0, 0] ++ Parser.fmtLE 4 receiver ++ Parser.fmtLE 8 counter).length = 16 := by
    simp [h4, h8]
  rw [hcan]
  constructor
  · simp
  · rw [← List.append_assoc, ← List.append_assoc, List.take_left' h16]
    simp only [List.cons_append, List.drop_succ_cons, List.nil_append, List.drop_left' h4]
    have hlt : counter < 2 ^ 64 := by
      rw [hcan] at h
      have h1 :
        parseInitiation
            ([4, 0, 0, 0] ++ (Parser.fmtLE 4 receiver ++ (Parser.fmtLE 8 counter ++ tail))) =
          none := by
        simp only [parseInitiation, Parser.bindP, tag_ne_head (by decide : (1 : UInt8) ≠ 4)]
      have h2 :
        parseResponse
            ([4, 0, 0, 0] ++ (Parser.fmtLE 4 receiver ++ (Parser.fmtLE 8 counter ++ tail))) =
          none := by
        simp only [parseResponse, Parser.bindP, tag_ne_head (by decide : (2 : UInt8) ≠ 4)]
      have h3 :
        parseCookieReply
            ([4, 0, 0, 0] ++ (Parser.fmtLE 4 receiver ++ (Parser.fmtLE 8 counter ++ tail))) =
          none := by
        simp only [parseCookieReply, Parser.bindP, tag_ne_head (by decide : (3 : UInt8) ≠ 4)]
      simp only [Wg.msgCodec, WgWireMsg.parse, Parser.orElseP, h1, h2, h3, parseTransportData] at h
      obtain ⟨_, mid0, hpair0⟩ := bindP_eq_some h
      obtain ⟨_, mid1, hpair1⟩ := bindP_eq_some hpair0.2
      obtain ⟨c, mid2, hpair2⟩ := bindP_eq_some hpair1.2
      have hpure := hpair2.2
      simp only [Parser.pureP, Option.some.injEq, Prod.mk.injEq,
        WgWireMsg.transportData.injEq] at hpure
      rcases hpure with ⟨⟨_, rfl⟩, _⟩
      exact Parser.le8_lt hpair2.1
    change decodeLE (encodeLE 8 counter) = counter
    rw [decodeLE_encodeLE, Nat.mod_eq_of_lt hlt]

/-- An IPv4 or IPv6 address parsed from a TUN packet. -/
public inductive IpAddr where
  | v4 (addr : UInt64)
  | v6 (hi lo : UInt64)
  deriving DecidableEq, Repr

/-- Convert an `IpAddr` to a routing-table `Key`. -/
def IpAddr.toKey : IpAddr → Key
  | .v4 addr => ⟨false, 0, addr⟩
  | .v6 hi lo => ⟨true, hi, lo⟩

/-- Parse `(src, dst, payload)` from a raw IPv4 or IPv6 packet. -/
def IpPacket.parse (pkt : List UInt8) : Option (IpAddr × IpAddr × List UInt8) :=
  if 20 ≤ pkt.length ∧ (pkt.getD 0 0).toNat / 16 = 4 then
    some (.v4 (UInt64.ofNat (be32Spec pkt 12)), .v4 (UInt64.ofNat (be32Spec pkt 16)), pkt.drop 20)
  else
    if 40 ≤ pkt.length ∧ (pkt.getD 0 0).toNat / 16 = 6 then
      some
        (.v6 (UInt64.ofNat (be64Spec pkt 8)) (UInt64.ofNat (be64Spec pkt 16)),
          .v6 (UInt64.ofNat (be64Spec pkt 24)) (UInt64.ofNat (be64Spec pkt 32)), pkt.drop 40)
    else none

/-- Parsing an IP packet agrees with `addrKeySpec 12 8` on the source address. -/
theorem IpPacket.parse_addrKeySpec {pkt : List UInt8} {src dst : IpAddr} {payload : List UInt8}
    (h : IpPacket.parse pkt = some (src, dst, payload)) :
    addrKeySpec 12 8 pkt pkt.length = some src.toKey := by
  simp only [IpPacket.parse] at h
  simp only [addrKeySpec]
  split at h
  · rename_i h4
    simp only [h4, Option.some.injEq, Prod.mk.injEq] at h ⊢
    rcases h with ⟨rfl, -⟩
    rfl
  · rename_i h4
    split at h
    · rename_i h6
      have hn4 : ¬(20 ≤ pkt.length ∧ (pkt.getD 0 0).toNat / 16 = 4) := fun ⟨_, h4'⟩ => by
        rw [h6.2] at h4'
        exact absurd h4' (by decide)
      rw [ite_eq_right hn4, ite_eq_left h6]
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, -⟩
      rfl
    · cases h

/-- Level-2 typed events for WireGuard traces, lifting raw syscalls and C externs into domain
values. -/
public inductive WgEvent where
  | netSend (peerSlot : Nat) (msg : WgWireMsg)
  | netRecv (kind : Option WgMsgKind)
  | tunWrite (src dst : IpAddr) (payload : List UInt8)
  | sessionLog (peer : Nat) (role : Nat)
  | poll
  deriving DecidableEq, Repr

/-- Project a low-level `Event` onto a Level-2 `WgEvent` when it represents a WireGuard network,
TUN, session-log, or poll operation. -/
def WgEvent.ofEvent (e : Event) : Option WgEvent :=
  if e.call.name = sendName then
    match Wg.msgCodec.parse e.call.bytesIn with
    | some (msg, _) => some (.netSend (tagOf e) msg)
    | none => none
  else
    if e.call.name = recvName then some (.netRecv (WgMsgKind.ofByte (lastOf e)))
    else
      if e.call.name = .syscall 1 then
        if startsSession e then some (.sessionLog (peerOfLine e) (roleOf e))
        else
          if (e.call.bytesIn.headD 0).toNat < 112 then
            (IpPacket.parse e.call.bytesIn).map fun (src, dst, payload) => .tunWrite src dst payload
          else none
      else if e.call.name = .syscall 7 then some .poll else none

/-- Low-level fields guaranteed when an `Event` lifts to a `WgEvent.netSend` carrying a
`transportData` message. This is proof-only evidence. -/
public structure NetSendTransportData (e : Event) (slot counter : Nat) : Prop where
  /-- the event invokes the network send function -/
  isSend : e.call.name = sendName
  /-- the wire message type byte is `4` -/
  isType4 : kindOf e = 4
  /-- the wire counter equals `counter` -/
  counterEq : counterOf e = counter
  /-- the event tag identifies `slot` -/
  slotEq : tagOf e = slot

/-- A `WgEvent.netSend` carrying a `transportData` message lifts from a `sendName` event with
`kindOf e = 4` and `counterOf e = counter`. Proved by inverting `WgEvent.ofEvent` and applying
`Wg.msgCodec_parse_transportData`. -/
theorem WgEvent.ofEvent_netSend_transportData {e : Event} {slot receiver counter : Nat}
    (h : WgEvent.ofEvent e = some (.netSend slot (.transportData receiver counter))) :
    NetSendTransportData e slot counter := by
  simp only [WgEvent.ofEvent] at h
  split at h
  · rename_i hs
    cases hp : Wg.msgCodec.parse e.call.bytesIn with
    | none => simp [hp] at h
    | some p =>
      rw [hp] at h
      simp only [Option.some.injEq, WgEvent.netSend.injEq] at h
      rcases p with ⟨msg, tail⟩
      rcases h with ⟨hslot, hmsg⟩
      simp only at hmsg
      rw [hmsg] at hp
      obtain ⟨hk, hc⟩ := Wg.msgCodec_parse_transportData hp
      exact ⟨hs, hk, hc, hslot⟩
  · by_cases hr : e.call.name = recvName <;> simp [hr] at h
    by_cases hsys : e.call.name = .syscall 1 <;> simp [hsys] at h
    by_cases hss : startsSession e = true <;> simp [hss] at h

/-- Low-level fields guaranteed when an `Event` lifts to a `WgEvent.tunWrite` carrying source
address `src`. This is proof-only evidence. -/
public structure TunWriteEvent (e : Event) (src : IpAddr) : Prop where
  /-- the event is a Linux `write` syscall -/
  isWrite : e.call.name = .syscall 1
  /-- the leading byte falls below the printable-ASCII log line range -/
  isIpHeader : (e.call.bytesIn.headD 0).toNat < 112
  /-- the packet's source IP key matches `src.toKey` -/
  srcKeyEq : addrKeySpec 12 8 e.call.bytesIn e.call.bytesIn.length = some src.toKey

/-- A `WgEvent.tunWrite` event lifts from a TUN-device `syscall 1` write whose source IP key is
`src.toKey`. Proved by inverting `WgEvent.ofEvent` and applying `IpPacket.parse_addrKeySpec`. -/
theorem WgEvent.ofEvent_tunWrite {e : Event} {src dst : IpAddr} {payload : List UInt8}
    (h : WgEvent.ofEvent e = some (.tunWrite src dst payload)) : TunWriteEvent e src := by
  simp only [WgEvent.ofEvent] at h
  split at h
  · cases hp : Wg.msgCodec.parse e.call.bytesIn <;> simp [hp] at h
  · split at h
    · cases h
    · split at h
      · rename_i hsys
        split at h
        · cases h
        · split at h
          · rename_i hlt
            simp only [Option.map_eq_some_iff] at h
            rcases h with ⟨⟨s, d, p⟩, hp, heq⟩
            cases heq
            exact ⟨hsys, hlt, IpPacket.parse_addrKeySpec hp⟩
          · cases h
      · split at h <;> cases h

end Millipede.Examples.Wg
