module

public import Millipede.Lib.Bytes
public import Millipede.Meta.Trace

/-!
# The initiator's side of WireGuard as a monitor

`protocol` is the order in which the initiator of WireGuard sessions with one peer may send its
messages, as a monitor over the events of its trace. A session is the pair of keys one handshake
derives, and the monitor reads the start of each from the line `session N` that the initiator
writes when it takes the keys into use. The monitor reads the datagrams sent with `sendto` by their
first byte, the message's type, and by the counter at bytes 8 to 16 of a transport message:

- an initiation, of type 1, may be sent at any time, and it makes a new session possible;
- a session starts only after an initiation and a datagram whose first byte is a response's type 2
  received with `recvfrom` after it, and at most once for each initiation;
- a transport message, of type 4, is sent only in a session, and the counters of the transport
  messages of one session strictly increase from 0 and stay below `rejectAfterMessages`, so no
  counter is used twice under the keys of a session, and no nonce of ChaCha20-Poly1305 is used
  twice.

Every other event, the reads of the configuration, the clock, `poll`, the device's reads and writes
and the exit, leaves the state as it was. A write whose first byte is that of `session`, 115, is
the start of a session, and the initiator writes no other such bytes: what it writes to its device
is an IPv4 packet, whose first byte is below 80, and its error messages begin with `wg`. The
contracts of the reactor's functions say that each moves the monitor from the root's state before
it to the root's state after it, whatever the network sends.

The lemmas tagged for `grind` read the type and the counter of a message from the first 16 bytes
of the array it is sent from, and `run_quiet` lets the other events pass.
-/

@[expose] public section

namespace Millipede.Examples.Wg

open Millipede Millipede.Lib

/-- The number of transport messages after which no more are sent under a session's keys,
`2^64 - 2^13 - 1`, from the WireGuard paper. -/
abbrev rejectAfterMessages : Nat := 18446744073709543423

/-- The state of the protocol. This is proof-only data. -/
structure Phase where
  /-- whether an initiation was sent from which no session has started -/
  pending : Bool
  /-- whether a datagram of a response's type arrived after the latest initiation -/
  answered : Bool
  /-- whether a session has started -/
  live : Bool
  /-- the least counter the next transport message of the session may carry -/
  next : Nat
  deriving DecidableEq

/-- The type of the message an event sends, its first byte. -/
def kindOf (e : Event) : Nat := ((e.call.bytesIn.take 16).headD 0).toNat

/-- The counter of the transport message an event sends, the little-endian number of its bytes 8
to 16. -/
def counterOf (e : Event) : Nat := decodeLE ((e.call.bytesIn.take 16).drop 8)

/-- Whether an event receives a datagram whose first byte is a response's type 2. -/
def receivesResponse (e : Event) : Bool := e.answer.bytesOut.headD 0 == 2

/-- Whether an event writes bytes whose first is that of `session`, the line that starts a
session. -/
def startsSession (e : Event) : Bool := e.call.bytesIn.headD 0 == 115

/-- The protocol of the initiator, as a monitor. -/
def protocol : Trace.Monitor Phase where
  start := ⟨false, false, false, 0⟩
  step p e :=
    if e.call.name = .syscall 44 then
      if kindOf e = 1 then some { p with pending := true, answered := false }
      else if kindOf e = 4 ∧ p.live = true ∧ p.next ≤ counterOf e ∧
          counterOf e < rejectAfterMessages then
        some { p with next := counterOf e + 1 }
      else none
    else if e.call.name = .cfn "mp_recvfrom" then
      some { p with answered := p.answered || (p.pending && receivesResponse e) }
    else if e.call.name = .syscall 1 ∧ startsSession e = true then
      if p.pending = true ∧ p.answered = true then some ⟨false, false, true, 0⟩ else none
    else some p

/-- The monitor's step, for `grind`. -/
@[grind =] theorem step_eq (p : Phase) (e : Event) : protocol.step p e =
    if e.call.name = .syscall 44 then
      if kindOf e = 1 then some { p with pending := true, answered := false }
      else if kindOf e = 4 ∧ p.live = true ∧ p.next ≤ counterOf e ∧
          counterOf e < rejectAfterMessages then
        some { p with next := counterOf e + 1 }
      else none
    else if e.call.name = .cfn "mp_recvfrom" then
      some { p with answered := p.answered || (p.pending && receivesResponse e) }
    else if e.call.name = .syscall 1 ∧ startsSession e = true then
      if p.pending = true ∧ p.answered = true then some ⟨false, false, true, 0⟩ else none
    else some p := rfl

/-- The monitor starts with no initiation and no session. -/
@[grind =] theorem start_eq : protocol.start = ⟨false, false, false, 0⟩ := rfl

/-- The header of the transport message `c` to the receiver `receiver`. -/
def header (receiver c : Nat) : List UInt8 := [4, 0, 0, 0] ++ encodeLE 4 receiver ++ encodeLE 8 c

/-- The `w` bytes of a number are `w` bytes. -/
theorem length_encodeBE (w v : Nat) : (encodeBE w v).length = w := by
  induction w generalizing v <;> simp_all [encodeBE]

/-- The `w` little-endian bytes of a number are `w` bytes. -/
theorem length_encodeLE (w v : Nat) : (encodeLE w v).length = w := by
  simp [encodeLE, length_encodeBE]

/-- The type of a transport message is 4. -/
@[grind =] theorem headD_header (receiver c : Nat) : (header receiver c).headD 0 = 4 := rfl

/-- The counter of a transport message is its counter modulo `2^64`. -/
@[grind =] theorem decodeLE_header (receiver c : Nat) :
    decodeLE ((header receiver c).drop 8) = c % 2 ^ 64 := by
  simp only [header, List.cons_append, List.drop_succ_cons, List.nil_append,
    List.drop_left' (length_encodeLE 4 receiver), decodeLE_encodeLE]

/-- The counter of a transport message whose counter is a word is that word. -/
theorem decodeLE_header_u64 (receiver : Nat) (c : UInt64) :
    decodeLE ((header receiver c.toNat).drop 8) = c.toNat := by
  rw [decodeLE_header, Nat.mod_eq_of_lt c.toNat_lt]

/-- The first of the first `k` bytes of a buffer, for `k` at least 1, is its first byte. -/
@[grind =] theorem headD_take {n k : Nat} (v : Vector UInt8 n) (hn : 0 < n) (hk : 0 < k) :
    (v.toList.take k).headD 0 = v[0] := by
  rcases v with ⟨⟨l⟩, h⟩
  cases l with
  | nil => simp at h; omega
  | cons a l => cases k with
    | zero => omega
    | succ k => rfl

/-- The head of the bytes of a buffer is its first byte. -/
@[grind =] theorem headD_toList {n : Nat} (v : Vector UInt8 n) (hn : 0 < n) :
    v.toList.headD 0 = v[0] := by
  rcases v with ⟨⟨l⟩, h⟩
  cases l with
  | nil => simp at h; omega
  | cons a l => rfl

/-- The first byte of a buffer is the head of its bytes. -/
theorem getElem_zero_eq {n : Nat} (v : Vector UInt8 n) (hn : 0 < n) :
    v[0] = v.toList.headD 0 := by
  rcases v with ⟨⟨l⟩, h⟩
  cases l with
  | nil => simp at h; omega
  | cons a l => rfl

/-- The first `k` bytes of a message sent from the first `n` bytes of a buffer, with `k ≤ n`, are
the buffer's first `k`. -/
theorem take_take_append {α : Type} {k n : Nat} {l a : List α} (h : k ≤ n) (hl : k ≤ l.length) :
    List.take k (List.take n l ++ a) = List.take k l := by
  rw [List.take_append_of_le_length (by simp; omega), List.take_take, Nat.min_eq_left h]

/-- An event that neither sends nor receives a datagram nor starts a session, which the monitor
lets pass. -/
def Quiet (e : Event) : Prop :=
  e.call.name ≠ .syscall 44 ∧ e.call.name ≠ .cfn "mp_recvfrom" ∧
    (e.call.name = .syscall 1 → startsSession e = false)

/-- An event of another extern than `sendto`, `recvfrom` and `write` is quiet. -/
theorem quiet_of_name {e : Event} (h44 : e.call.name ≠ .syscall 44)
    (hrecv : e.call.name ≠ .cfn "mp_recvfrom") (h1 : e.call.name ≠ .syscall 1) : Quiet e :=
  ⟨h44, hrecv, fun h => absurd h h1⟩

/-- The monitor runs over quiet events to the state it started in. -/
@[grind =] theorem run_quiet {p : Phase} {t : List Event} (quiet : Trace.Always Quiet t) :
    protocol.run p t = some p := by
  induction t with
  | nil => rfl
  | cons e t ih =>
    simp only [Trace.always_cons] at quiet
    obtain ⟨⟨h44, hrecv, h1⟩, rest⟩ := quiet
    rw [Trace.Monitor.run_cons, show protocol.step p e = some p by
      by_cases hw : e.call.name = .syscall 1
      · simp [protocol, h44, hrecv, h1 hw]
      · simp [protocol, h44, hrecv, hw], Option.bind_some, ih rest]

/-- The first sixteen elements of an array of at least sixteen, one by one. -/
theorem take_sixteen {α : Type} {n : Nat} (v : Vector α n) (h : 16 ≤ n) :
    v.toList.take 16 = List.ofFn fun i : Fin 16 => v[i.val] := by
  apply List.ext_getElem (by simp; omega)
  intro i _ _
  simp only [List.getElem_take, Vector.getElem_toList, List.getElem_ofFn]

end Millipede.Examples.Wg
