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

`step_initiation`, `step_transport` and `step_receive` give the monitor's step on each kind of
event, which the proofs of the program's functions cite.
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
def kindOf (e : Event) : Nat := (e.call.bytesIn.headD 0).toNat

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

/-- The header of the transport message `c` to the receiver `receiver`. -/
def header (receiver c : Nat) : List UInt8 := [4, 0, 0, 0] ++ encodeLE 4 receiver ++ encodeLE 8 c

/-- The `w` bytes of a number are `w` bytes. -/
theorem length_encodeBE (w v : Nat) : (encodeBE w v).length = w := by
  induction w generalizing v <;> simp_all [encodeBE]

/-- The `w` little-endian bytes of a number are `w` bytes. -/
theorem length_encodeLE (w v : Nat) : (encodeLE w v).length = w := by
  simp [encodeLE, length_encodeBE]

/-- The monitor's step on the initiation, which it allows once. -/
theorem step_initiation {p : Phase} {e : Event} (send : e.call.name = .syscall 44)
    (kind : e.call.bytesIn.head? = some 1) (first : p.initSent = false) :
    protocol.step p e = some { p with initSent := true } := by
  simp [protocol, send, kindOf, kind, first]

/-- The monitor's step on a transport message whose first 16 bytes are the header of the counter
`c`, below `2^64`, after a response: the least counter allowed after it is `c + 1`. -/
theorem step_transport {p : Phase} {e : Event} {receiver c : Nat} (send : e.call.name = .syscall 44)
    (head : e.call.bytesIn.take 16 = header receiver c) (fits : c < 2 ^ 64)
    (sent : p.initSent = true) (responded : p.responded = true) (above : p.next ≤ c) :
    protocol.step p e = some { p with next := c + 1 } := by
  -- the counter is the last eight bytes of the header, and the type its first
  have hc : counterOf e = c := by
    rw [counterOf, head, header]
    simp only [List.cons_append, List.drop_succ_cons, List.nil_append,
      List.drop_left' (length_encodeLE 4 receiver), decodeLE_encodeLE, Nat.mod_eq_of_lt fits]
  have hk : kindOf e = 4 := by
    have := congrArg List.head? head
    simp only [List.head?_take, header, List.cons_append, List.head?_cons] at this
    obtain ⟨rest, hrest⟩ := List.head?_eq_some_iff.mp (show e.call.bytesIn.head? = some 4 by
      simpa using this)
    simp [kindOf, hrest]
  simp [protocol, send, hk, hc, sent, responded, above]

/-- The monitor's step on a receive, which notes a datagram of a response's type. -/
theorem step_receive {p : Phase} {e : Event} (recv : e.call.name = .cfn "mp_recvfrom") :
    protocol.step p e =
      some { p with responded := p.responded || (p.initSent && receivesResponse e) } := by
  simp [protocol, recv]

/-- The monitor's step on any other event leaves the state as it was. -/
theorem step_other {p : Phase} {e : Event} (send : e.call.name ≠ .syscall 44)
    (recv : e.call.name ≠ .cfn "mp_recvfrom") : protocol.step p e = some p := by
  simp [protocol, send, recv]

/-- An event that neither sends nor receives a datagram, which the monitor lets pass. -/
def Quiet (e : Event) : Prop := e.call.name ≠ .syscall 44 ∧ e.call.name ≠ .cfn "mp_recvfrom"

/-- The monitor runs over events that neither send nor receive to the state it started in. -/
@[grind =] theorem run_quiet {p : Phase} {t : List Event} (quiet : Trace.Always Quiet t) :
    protocol.run p t = some p := by
  induction t with
  | nil => rfl
  | cons e t ih =>
    simp only [Trace.always_cons] at quiet
    rw [Trace.Monitor.run_cons, step_other quiet.1.1 quiet.1.2, Option.bind_some, ih quiet.2]

/-- The first sixteen elements of an array of at least sixteen, one by one. -/
theorem take_sixteen {α : Type} {n : Nat} (v : Vector α n) (h : 16 ≤ n) :
    v.toList.take 16 = List.ofFn fun i : Fin 16 => v[i.val] := by
  apply List.ext_getElem (by simp; omega)
  intro i _ _
  simp only [List.getElem_take, Vector.getElem_toList, List.getElem_ofFn]

end Millipede.Examples.Wg
