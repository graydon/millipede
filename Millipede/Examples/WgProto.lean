module

public import Millipede.Lib.Bytes
public import Millipede.Meta.Trace

/-!
# The initiator's side of WireGuard as a monitor

`protocol` is the order in which the initiator of a WireGuard session may send its messages, as a
monitor over the events of its trace. It reads the datagrams the peer sends with `sendto` by their
first byte, the message's type, and by the counter at bytes 8 to 16 of a transport message:

- the initiation, of type 1, is sent once and first;
- a transport message, of type 4, is sent only after the initiation and after a datagram whose
  first byte is a response's type 2 has been received with `recvfrom`;
- the counters of the transport messages strictly increase, so no counter is used twice under the
  key of the session, and no nonce of ChaCha20-Poly1305 is used twice.

Every other event, the reads of the configuration, the clock, the exit and the report, leaves the
state as it was. `phaseOf` of `Examples/Wg.lean` reads the state from the root, and the contracts
of `wgInit` and `wgStep` say that each moves the monitor from the root's state before it to the
root's state after it, whatever the network sends.

The lemmas tagged for `grind` read the type and the counter of a message from the first 16 bytes
of the array it is sent from, and `run_quiet` lets the other events pass.
-/

@[expose] public section

namespace Millipede.Examples.Wg

open Millipede Millipede.Lib

/-- The state of the protocol. This is proof-only data. -/
structure Phase where
  /-- whether the initiation is sent -/
  initSent : Bool
  /-- whether a datagram of a response's type arrived after the initiation -/
  responded : Bool
  /-- the least counter the next transport message may carry -/
  next : Nat
  deriving DecidableEq

/-- The type of the message an event sends, its first byte. -/
def kindOf (e : Event) : Nat := ((e.call.bytesIn.take 16).headD 0).toNat

/-- The counter of the transport message an event sends, the little-endian number of its bytes 8
to 16. -/
def counterOf (e : Event) : Nat := decodeLE ((e.call.bytesIn.take 16).drop 8)

/-- Whether an event receives a datagram whose first byte is a response's type 2. -/
def receivesResponse (e : Event) : Bool := e.answer.bytesOut.headD 0 == 2

/-- The protocol of the initiator, as a monitor. -/
def protocol : Trace.Monitor Phase where
  start := ⟨false, false, 0⟩
  step p e :=
    if e.call.name = .syscall 44 then
      if kindOf e = 1 ∧ p.initSent = false then some { p with initSent := true }
      else if kindOf e = 4 ∧ p.initSent = true ∧ p.responded = true ∧ p.next ≤ counterOf e then
        some { p with next := counterOf e + 1 }
      else none
    else if e.call.name = .cfn "mp_recvfrom" then
      some { p with responded := p.responded || (p.initSent && receivesResponse e) }
    else some p

/-- The monitor's step, for `grind`. -/
@[grind =] theorem step_eq (p : Phase) (e : Event) : protocol.step p e =
    if e.call.name = .syscall 44 then
      if kindOf e = 1 ∧ p.initSent = false then some { p with initSent := true }
      else if kindOf e = 4 ∧ p.initSent = true ∧ p.responded = true ∧ p.next ≤ counterOf e then
        some { p with next := counterOf e + 1 }
      else none
    else if e.call.name = .cfn "mp_recvfrom" then
      some { p with responded := p.responded || (p.initSent && receivesResponse e) }
    else some p := rfl

/-- The monitor starts before the initiation, with no counter used. -/
@[grind =] theorem start_eq : protocol.start = ⟨false, false, 0⟩ := rfl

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

/-- The first of the first sixteen bytes of a buffer of a message is its first byte. -/
@[grind =] theorem headD_take_sixteen (v : Vector UInt8 256) :
    (v.toList.take 16).headD 0 = v[0] := by
  rcases v with ⟨⟨l⟩, h⟩
  cases l with
  | nil => simp at h
  | cons a l => rfl

/-- The first `k` bytes of a message sent from the first `n` bytes of a buffer, with `k ≤ n`, are
the buffer's first `k`. -/
theorem take_take_append {α : Type} {k n : Nat} {l a : List α} (h : k ≤ n) (hl : k ≤ l.length) :
    List.take k (List.take n l ++ a) = List.take k l := by
  rw [List.take_append_of_le_length (by simp; omega), List.take_take, Nat.min_eq_left h]

/-- An event that neither sends nor receives a datagram, which the monitor lets pass. -/
def Quiet (e : Event) : Prop := e.call.name ≠ .syscall 44 ∧ e.call.name ≠ .cfn "mp_recvfrom"

/-- The monitor runs over events that neither send nor receive to the state it started in. -/
@[grind =] theorem run_quiet {p : Phase} {t : List Event} (quiet : Trace.Always Quiet t) :
    protocol.run p t = some p := by
  induction t with
  | nil => rfl
  | cons e t ih =>
    simp only [Trace.always_cons] at quiet
    rw [Trace.Monitor.run_cons, show protocol.step p e = some p by
      simp [protocol, quiet.1.1, quiet.1.2], Option.bind_some, ih quiet.2]

/-- The first sixteen elements of an array of at least sixteen, one by one. -/
theorem take_sixteen {α : Type} {n : Nat} (v : Vector α n) (h : 16 ≤ n) :
    v.toList.take 16 = List.ofFn fun i : Fin 16 => v[i.val] := by
  apply List.ext_getElem (by simp; omega)
  intro i _ _
  simp only [List.getElem_take, Vector.getElem_toList, List.getElem_ofFn]

end Millipede.Examples.Wg
