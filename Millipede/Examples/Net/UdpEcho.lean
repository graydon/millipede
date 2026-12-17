module

public import Millipede.Lib.Args
public import Millipede.Link.Traces

/-!
# A UDP echo server

`udpEcho PORT` binds a UDP socket to port `PORT` of the loopback address 127.0.0.1 and sends each
datagram it receives, of up to 1536 bytes, back to its sender. An empty datagram ends it with
status 0. It exits with status 2 when its argument is not a port from 1 to 65535, and with 1 when
the socket cannot be bound or a receive fails.

`udpEchoInit` reads the port from the command line with the helpers of `Millipede.Lib.Args`,
parses it as an unsigned decimal integer in `1..65535` (`parsePortSpec` / `parseDecimalPort`),
opens a datagram socket (`socket 2 2 0`), and binds `127.0.0.1:PORT` (`loopbackAddr`).
Each `udpEchoStep` receives one datagram with `mp_recvfrom` and either exits (`0` on an empty
datagram, `1` on an error or oversize read) or sends back the exact received slice and peer address
with `sendto`.

`echoOnce` and `udpEchoStep` establish both the step transition of `echoProtocol` and the full
per-step datagram and address preservation `EchoStepEvents`. `udpEcho_traceObligations` and
`udpEcho_correct` lift these contracts through `Headline.Holds` to every trace prefix up to exit,
and `udpEcho_protocol` shows every trace after initialization is accepted by `echoProtocol`.
-/

set_option experimental.vcgen true
set_option mp.targets "x86_64-linux aarch64-linux riscv64-linux"

namespace Millipede.Examples.UdpEcho

open Millipede.Lib.Sys Millipede.Lib.Args

/-- The root of `udpEcho`. This is data. -/
public structure EchoRoot where
  /-- the socket's descriptor -/
  fd : UInt64
  /-- the datagram received and sent back -/
  datagram : Arr UInt8 1536
  /-- the address of the datagram's sender, a `sockaddr_in` -/
  peer : Arr UInt8 16
  /-- the command line -/
  line : Arr UInt8 4096
  deriving Data

/-- The phase of the echo protocol: waiting for a datagram, answering one, or closed by the exit.
This is proof-only data. -/
public inductive EchoPhase where
  | waiting
  | answering
  | closed

/-- The echo protocol as a monitor: a receive is answered by one send, or by the exit. -/
@[expose] public def echoProtocol : Trace.Monitor EchoPhase where
  start := .waiting
  step phase e :=
    match phase with
    | .waiting => if e.call.name = .cfn "mp_recvfrom" then some .answering else none
    | .answering =>
      if e.call.name = .syscall 44 then some .waiting
      else if e.call.name = .syscall 60 then some .closed
      else none
    | .closed => none

/-! ## Pure specifications and protocol predicates -/

/-- One step of `parsePort`'s decimal scan at index `i`. This is proof-only. -/
@[expose] public def parsePortStep (buf : Arr UInt8 4096) (start stop i : Nat)
    (st : Bool × UInt64) : Bool × UInt64 :=
  if _ : i < 4096 then
    if st.1 && start ≤ i && i < stop then
      let d := buf[i]
      if d < 48 || d > 57 || st.2 > 6553 then (false, st.2)
      else (true, st.2 * 10 + (d - 48).toUInt64)
    else st
  else st

/-- The state `(good, port)` after scanning indices `0 ..< n` in `parsePort`. This is proof-only. -/
@[expose] public def parsePortLoop (buf : Arr UInt8 4096) (start stop : Nat) :
    Nat → Bool × UInt64
  | 0 => (decide (start < stop), 0)
  | n + 1 => parsePortStep buf start stop n (parsePortLoop buf start stop n)

/-- Exact specification of `parsePort buf start stop`: the decimal port in `0..65535`, or `0` on
an empty range, a non-digit, or overflow above `65535`. This is proof-only. -/
@[expose] public def parsePortSpec (buf : Arr UInt8 4096) (start stop : Nat) : UInt64 :=
  let st := parsePortLoop buf start stop 4096
  if !st.1 || st.2 > 65535 then 0 else st.2

/-- Decimal value of a byte slice when non-empty, all ASCII digits `'0'..'9'`, and at most
`65535`; otherwise `0`. This is proof-only. -/
@[expose] public def parseDecimalPort (bs : List UInt8) : Nat :=
  if !bs.isEmpty && bs.all (fun b => 48 ≤ b.toNat && b.toNat ≤ 57) then
    let v := bs.foldl (fun acc b => acc * 10 + (b.toNat - 48)) 0
    if v ≤ 65535 then v else 0
  else 0

private def decAcc : List UInt8 → Bool × UInt64 → Bool × UInt64
  | [], st => st
  | d :: rest, st =>
    if st.1 then
      if d < 48 || d > 57 || st.2 > 6553 then decAcc rest (false, st.2)
      else decAcc rest (true, st.2 * 10 + (d - 48).toUInt64)
    else decAcc rest (false, st.2)

private theorem parsePortStep_false (buf : Arr UInt8 4096) (start stop i : Nat) (port : UInt64) :
    parsePortStep buf start stop i (false, port) = (false, port) := by
  simp [parsePortStep]

private theorem parsePortLoop_false (buf : Arr UInt8 4096) {start stop : Nat} (h : ¬ start < stop) :
    ∀ n, (parsePortLoop buf start stop n).1 = false
  | 0 => by simp [parsePortLoop, h]
  | n + 1 => by
    have ih := parsePortLoop_false buf h n
    have heq : parsePortLoop buf start stop n = (false, (parsePortLoop buf start stop n).2) :=
      Prod.ext ih rfl
    simp only [parsePortLoop]
    rw [heq, parsePortStep_false]

private theorem parsePortLoop_before (buf : Arr UInt8 4096) {start stop : Nat} (h : start < stop) :
    ∀ n, n ≤ start → parsePortLoop buf start stop n = (true, 0)
  | 0, _ => by simp [parsePortLoop, h]
  | n + 1, hn => by
    rw [parsePortLoop, parsePortLoop_before buf h n (by omega)]
    simp only [parsePortStep]
    split <;> simp [show ¬ start ≤ n by omega]

private theorem parsePortLoop_after (buf : Arr UInt8 4096) (start stop : Nat) :
    ∀ n, stop ≤ n → parsePortLoop buf start stop n = parsePortLoop buf start stop stop
  | 0, hn => by simp [show stop = 0 by omega]
  | n + 1, hn => by
    by_cases hstop : stop = n + 1
    · subst hstop; rfl
    · rw [parsePortLoop, parsePortLoop_after buf start stop n (by omega)]
      simp only [parsePortStep]
      split
      · simp [show ¬ n < stop by omega]
      · rfl

private theorem decAcc_false (bs : List UInt8) (port : UInt64) :
    (decAcc bs (false, port)).1 = false := by
  induction bs with
  | nil => simp [decAcc]
  | cons d rest ih => simpa [decAcc] using ih

private theorem decAcc_append (xs ys : List UInt8) (st : Bool × UInt64) :
    decAcc (xs ++ ys) st = decAcc ys (decAcc xs st) := by
  induction xs generalizing st with
  | nil => rfl
  | cons d rest ih =>
    rcases st with ⟨good, port⟩
    by_cases hok : good
    · subst hok
      by_cases hbad : (d < 48 || d > 57 || port > 6553) = true <;>
        simp [List.cons_append, decAcc, hbad, ih]
    · obtain rfl : good = false := Bool.eq_false_iff.mpr hok
      simp only [List.cons_append, decAcc]
      exact ih _

private theorem list_drop_take_succ {α : Type} (xs : List α) {s n : Nat}
    (hs : s ≤ n) (hn : n < xs.length) :
    (xs.take (n + 1)).drop s = (xs.take n).drop s ++ [xs[n]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hn, Option.toList_some, List.drop_append]
  have hlen : (xs.take n).length = n := List.length_take_of_le (by omega)
  simp [hlen, hs]

private theorem parsePortLoop_eq_decAcc (buf : Arr UInt8 4096) {start stop : Nat}
    (hlt : start < stop) (hstop : stop ≤ 4096) :
    ∀ k, k ≤ stop - start →
      parsePortLoop buf start stop (start + k) =
        decAcc ((buf.toList.take (start + k)).drop start) (true, 0)
  | 0, _ => by
    rw [Nat.add_zero, parsePortLoop_before buf hlt start (Nat.le_refl _)]
    have : (buf.toList.take start).drop start = [] :=
      List.drop_eq_nil_of_le (List.length_take_le (i := start) (l := buf.toList))
    rw [this]
    rfl
  | k + 1, hk => by
    have ih := parsePortLoop_eq_decAcc buf hlt hstop k (by omega)
    rw [show start + (k + 1) = (start + k) + 1 by omega, parsePortLoop, ih]
    have hi : start + k < 4096 := by omega
    have hdrop : (buf.toList.take (start + k + 1)).drop start =
        (buf.toList.take (start + k)).drop start ++ [buf[start + k]] := by
      have hlen : start + k < buf.toList.length := by simp [hi]
      simpa using list_drop_take_succ buf.toList (s := start) (by omega) hlen
    rw [hdrop, decAcc_append]
    simp only [parsePortStep, hi, dite_true]
    rcases hacc : decAcc ((buf.toList.take (start + k)).drop start) (true, 0) with ⟨good, port⟩
    by_cases hok : good
    · subst hok
      simp only [decAcc, Bool.true_and]
      have hge : decide (start ≤ start + k) = true := decide_eq_true (by omega)
      have hlt' : decide (start + k < stop) = true := decide_eq_true (by omega)
      simp only [hge, hlt', Bool.and_self, ↓reduceIte]
    · obtain rfl : good = false := Bool.eq_false_iff.mpr hok
      simp [decAcc]

private theorem foldl_ge_init (bs : List UInt8) (acc : Nat) :
    acc ≤ bs.foldl (fun a b => a * 10 + (b.toNat - 48)) acc := by
  induction bs generalizing acc with
  | nil => exact Nat.le_refl _
  | cons b rest ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (by omega) (ih _)

private theorem decAcc_eval_aux (bs : List UInt8) (acc : UInt64) (hacc : acc.toNat ≤ 65539) :
    (let st := decAcc bs (true, acc)
     if !st.1 || st.2 > 65535 then 0 else st.2.toNat) =
      if bs.all (fun b => 48 ≤ b.toNat && b.toNat ≤ 57) then
        let v := bs.foldl (fun a b => a * 10 + (b.toNat - 48)) acc.toNat
        if v ≤ 65535 then v else 0
      else 0 := by
  induction bs generalizing acc with
  | nil =>
    simp only [decAcc, List.all_nil, List.foldl_nil, ite_true, UInt64.lt_iff_toNat_lt,
      UInt64.reduceToNat]
    by_cases h : acc.toNat ≤ 65535
    · have hgt : ¬ 65535 < acc.toNat := by omega
      simp [h, hgt]
    · have hgt : 65535 < acc.toNat := by omega
      simp [h, hgt]
  | cons d rest ih =>
    by_cases hdig : 48 ≤ d.toNat ∧ d.toNat ≤ 57
    · have hd48 : 48 ≤ d := UInt8.le_iff_toNat_le.mpr hdig.1
      have hdg1 : ¬ d < 48 := by simp [UInt8.lt_iff_toNat_lt]; omega
      have hdg2 : ¬ d > 57 := by simp [UInt8.lt_iff_toNat_lt]; omega
      have hsub : (d - 48).toNat = d.toNat - 48 := by
        rw [UInt8.toNat_sub_of_le d 48 hd48]; rfl
      by_cases h6553 : acc.toNat ≤ 6553
      · have hnot : ¬ acc > 6553 := by
          simp only [GT.gt, UInt64.lt_iff_toNat_lt, UInt64.reduceToNat]; omega
        have hmul : acc.toNat * 10 < 2 ^ 64 := by omega
        have hstep : (acc * 10 + (d - 48).toUInt64).toNat = acc.toNat * 10 + (d.toNat - 48) := by
          rw [UInt64.toNat_add, UInt64.toNat_mul, UInt8.toNat_toUInt64, hsub]
          have : (10 : UInt64).toNat = 10 := rfl
          rw [this, Nat.mod_eq_of_lt hmul, Nat.mod_eq_of_lt (by omega)]
        simp only [decAcc, hdg1, hdg2, hnot, decide_false, Bool.false_or, Bool.false_eq_true,
          ↓reduceIte]
        rw [ih _ (by omega)]
        simp only [List.all_cons, hdig, decide_true, Bool.true_and, List.foldl_cons, hstep]
        rfl
      · have hgt : acc > 6553 := by
          simp only [GT.gt, UInt64.lt_iff_toNat_lt, UInt64.reduceToNat]; omega
        simp only [decAcc, hgt, decide_true, Bool.or_true, ↓reduceIte]
        have hf : (decAcc rest (false, acc)).1 = false := decAcc_false rest acc
        rw [hf]
        simp only [Bool.not_false, Bool.true_or, ↓reduceIte]
        cases hrest : rest with
        | nil =>
          simp only [List.all_cons, hdig, decide_true, Bool.true_and, List.all_nil, ↓reduceIte]
          have hfold : List.foldl (fun a b => a * 10 + (b.toNat - 48)) acc.toNat [d] =
              acc.toNat * 10 + (d.toNat - 48) := rfl
          rw [hfold]
          have hno : ¬ acc.toNat * 10 + (d.toNat - 48) ≤ 65535 := by omega
          simp [hno]
        | cons h t =>
          have hge := foldl_ge_init t ((acc.toNat * 10 + (d.toNat - 48)) * 10 + (h.toNat - 48))
          have hno : ¬ List.foldl (fun a b => a * 10 + (b.toNat - 48))
              ((acc.toNat * 10 + (d.toNat - 48)) * 10 + (h.toNat - 48)) t ≤ 65535 := by
            omega
          simp only [List.foldl_cons, hno, ↓reduceIte, ite_self]
    · have h48 : (48 : UInt8).toNat = 48 := rfl
      have h57 : (57 : UInt8).toNat = 57 := rfl
      have hbad : d < 48 ∨ d > 57 := by
        simp only [UInt8.lt_iff_toNat_lt, h48, h57]; omega
      have hcond : (d < 48 || d > 57 || acc > 6553) = true := by
        rcases hbad with h1 | h2
        · simp [h1]
        · simp [h2]
      have hdigf : (48 ≤ d.toNat && d.toNat ≤ 57) = false := by
        simp; omega
      simp only [decAcc, hcond, ↓reduceIte, List.all_cons, hdigf, Bool.false_and]
      have hf : (decAcc rest (false, acc)).1 = false := decAcc_false rest acc
      simp [hf]

/-- Every output of `parsePortSpec` fits below `65536`. -/
public theorem parsePortSpec_lt (buf : Arr UInt8 4096) (start stop : Nat) :
    (parsePortSpec buf start stop).toNat < 65536 := by
  simp only [parsePortSpec]
  split
  · simp
  · next h =>
    have h2 : ¬ ((parsePortLoop buf start stop 4096).2 > 65535) := fun hgt =>
      h (by simp [hgt])
    simp only [GT.gt, UInt64.lt_iff_toNat_lt, UInt64.reduceToNat] at h2
    omega

/-- When `stop ≤ 4096`, `parsePortSpec buf start stop` computes `parseDecimalPort` on the slice
`[start, stop)` of `buf`. -/
public theorem parsePortSpec_eq_decimal (buf : Arr UInt8 4096) (start stop : Nat)
    (hstop : stop ≤ 4096) :
    (parsePortSpec buf start stop).toNat =
      parseDecimalPort ((buf.toList.take stop).drop start) := by
  by_cases hlt : start < stop
  · have h4096 := parsePortLoop_after buf start stop 4096 hstop
    have hdec := parsePortLoop_eq_decAcc buf hlt hstop (stop - start) (Nat.le_refl _)
    rw [show start + (stop - start) = stop by omega] at hdec
    have heval := decAcc_eval_aux ((buf.toList.take stop).drop start) 0 (by simp)
    rw [UInt64.toNat_zero] at heval
    have hlen : ((buf.toList.take stop).drop start).length = stop - start := by
      simp [List.length_drop, List.length_take, Nat.min_eq_left hstop]
    have hne : ((buf.toList.take stop).drop start).isEmpty = false := by
      cases hs : (buf.toList.take stop).drop start with
      | nil => rw [hs, List.length_nil] at hlen; omega
      | cons _ _ => rfl
    have htoNat :
        (let st := decAcc ((buf.toList.take stop).drop start) (true, 0)
         if !st.1 || st.2 > 65535 then (0 : UInt64) else st.2).toNat =
        (let st := decAcc ((buf.toList.take stop).drop start) (true, 0)
         if !st.1 || st.2 > 65535 then 0 else st.2.toNat) := by
      dsimp only; split <;> simp
    rw [parsePortSpec, h4096, hdec, htoNat, heval]
    simp [parseDecimalPort, hne]
  · have hnil : (buf.toList.take stop).drop start = [] := by
      apply List.drop_eq_nil_of_le
      exact Nat.le_trans (List.length_take_le (i := stop) (l := buf.toList)) (by omega)
    have hf : (parsePortLoop buf start stop 4096).1 = false :=
      parsePortLoop_false buf hlt 4096
    simp [parsePortSpec, hf, hnil, parseDecimalPort]

/-- The `sockaddr_in` byte representation of `127.0.0.1` at port `port`. This is proof-only. -/
@[expose] public def loopbackAddr (port : Nat) : List UInt8 :=
  [2, 0, UInt8.ofNat (port / 256), UInt8.ofNat (port % 256), 127, 0, 0, 1,
    0, 0, 0, 0, 0, 0, 0, 0]

/-- The event exits with status `code`. This is proof-only. -/
@[expose] public def ExitsWith (code : Nat) (e : Event) : Prop :=
  e.call.name = .syscall 60 ∧ (e.call.args = [code] ∨ e.call.args = [code, 0])

/-- No event in the list exits the process. This is proof-only. -/
@[expose] public def NoExit (events : List Event) : Prop :=
  ∀ e ∈ events, e.call.name ≠ .syscall 60

/-- Any exit event is the last event in the trace. This is proof-only. -/
@[expose] public def ExitAfter (events : List Event) : Prop :=
  ∀ before e after, events = before ++ e :: after → e.call.name = .syscall 60 → after = []

/-- Events of `bindLoopback port` returning `res`: failing socket creation, failing bind to
`127.0.0.1:port`, or binding successfully with `res ≥ 0` equal to the opened descriptor.
This is proof-only. -/
@[expose] public def BindEvents (port : Nat) (events : List Event) (res : Int) : Prop :=
  (∃ eOpen, events = [eOpen] ∧ eOpen.call.name = .syscall 41 ∧
      (eOpen.call.args = [2, 2, 0] ∨ eOpen.call.args = [2, 0, 2, 0, 0, 0]) ∧
      2 ^ 63 ≤ eOpen.answer.result % 2 ^ 64 ∧
      res = (eOpen.answer.result % 2 ^ 64 : Int) - 2 ^ 64 ∧ res < 0) ∨
  (∃ eOpen eBind, events = [eOpen, eBind] ∧
      eOpen.call.name = .syscall 41 ∧
      (eOpen.call.args = [2, 2, 0] ∨ eOpen.call.args = [2, 0, 2, 0, 0, 0]) ∧
      eOpen.answer.result % 2 ^ 64 < 2 ^ 63 ∧
      eBind.call.name = .syscall 49 ∧
      eBind.call.bytesIn = loopbackAddr port ∧
      eBind.answer.result % 2 ^ 64 ≠ 0 ∧
      res = -1) ∨
  (∃ eOpen eBind, events = [eOpen, eBind] ∧
      eOpen.call.name = .syscall 41 ∧
      (eOpen.call.args = [2, 2, 0] ∨ eOpen.call.args = [2, 0, 2, 0, 0, 0]) ∧
      eOpen.answer.result % 2 ^ 64 < 2 ^ 63 ∧
      res = (eOpen.answer.result % 2 ^ 64 : Int) ∧
      0 ≤ res ∧
      eBind.call.name = .syscall 49 ∧
      eBind.call.bytesIn = loopbackAddr port ∧
      eBind.answer.result % 2 ^ 64 = 0)

/-- Initialization events where `udpEchoInit` succeeds and binds `127.0.0.1:port`.
This is proof-only. -/
@[expose] public def InitBound (events : List Event) (port : Nat) : Prop :=
  ∃ cmdEv eOpen eBind, events = cmdEv ++ [eOpen, eBind] ∧
    Trace.Always ReadsFile cmdEv ∧
    eOpen.call.name = .syscall 41 ∧
    (eOpen.call.args = [2, 2, 0] ∨ eOpen.call.args = [2, 0, 2, 0, 0, 0]) ∧
    eOpen.answer.result % 2 ^ 64 < 2 ^ 63 ∧
    eBind.call.name = .syscall 49 ∧
    eBind.call.bytesIn = loopbackAddr port ∧
    eBind.answer.result % 2 ^ 64 = 0

/-- Initialization events where `udpEchoInit` exits cleanly with status 2 (bad/missing port) or
status 1 (socket/bind failure). This is proof-only. -/
@[expose] public def InitExited (events : List Event) : Prop :=
  ∃ cmdEv pre eExit, events = cmdEv ++ pre ++ [eExit] ∧
    Trace.Always ReadsFile cmdEv ∧
    ((pre = [] ∧ ExitsWith 2 eExit) ∨
     (∃ eOpen, pre = [eOpen] ∧ eOpen.call.name = .syscall 41 ∧
        (eOpen.call.args = [2, 2, 0] ∨ eOpen.call.args = [2, 0, 2, 0, 0, 0]) ∧
        ExitsWith 1 eExit) ∨
     (∃ eOpen eBind port, pre = [eOpen, eBind] ∧
        eOpen.call.name = .syscall 41 ∧
        (eOpen.call.args = [2, 2, 0] ∨ eOpen.call.args = [2, 0, 2, 0, 0, 0]) ∧
        eOpen.answer.result % 2 ^ 64 < 2 ^ 63 ∧
        eBind.call.name = .syscall 49 ∧
        eBind.call.bytesIn = loopbackAddr port ∧
        eBind.answer.result % 2 ^ 64 ≠ 0 ∧
        1 ≤ port ∧ port < 65536 ∧ ExitsWith 1 eExit))

/-- Complete postcondition of `udpEchoInit` tying bound port to decimal command-line argument 1.
This is proof-only. -/
@[expose] public def InitEvents (events : List Event) (line : Arr UInt8 4096) : Prop :=
  (∃ port, 1 ≤ port ∧ port < 65536 ∧ InitBound events port ∧ NoExit events ∧
    ∃ len start stop, len ≤ 4096 ∧ start ≤ stop ∧ stop ≤ len ∧
      port = parseDecimalPort ((line.toList.take stop).drop start)) ∨
  (InitExited events ∧ ExitAfter events ∧ ¬ NoExit events)

/-- The datagram buffer produced by a receive event. This is proof-only. -/
@[expose] public def nextDatagram (d : List UInt8) (eRecv : Event) : List UInt8 :=
  Core.layBytes d eRecv.answer.bytesOut

/-- The peer buffer produced by a receive event. This is proof-only. -/
@[expose] public def nextPeer (p : List UInt8) (eRecv : Event) : List UInt8 :=
  Core.layBytes p (eRecv.answer.bytesOut.drop 1536)

/-- One step of `udpEchoStep` / `echoOnce` from buffers `(d, p)` to `(d', p')`. This is
proof-only. -/
@[expose] public def EchoStepEvents (d p d' p' : List UInt8) (events : List Event) : Prop :=
  ∃ eRecv, eRecv.call.name = .cfn "mp_recvfrom" ∧
    eRecv.call.bytesIn = d ++ p ∧
    d' = nextDatagram d eRecv ∧
    p' = nextPeer p eRecv ∧
    let count := eRecv.answer.result % 2 ^ 64
    ((count = 0 ∧ ∃ eExit, events = [eRecv, eExit] ∧ ExitsWith 0 eExit) ∨
     (1536 < count ∧ ∃ eExit, events = [eRecv, eExit] ∧ ExitsWith 1 eExit) ∨
     (1 ≤ count ∧ count ≤ 1536 ∧ ∃ eSend, events = [eRecv, eSend] ∧
        eSend.call.name = .syscall 44 ∧
        eSend.call.bytesIn = d'.take count ++ p'))

/-! ## Server code and function proofs -/

private theorem natBytes_8_small {n : Nat} (hn : n < 256) :
    Memory.natBytes n 8 = [UInt8.ofNat n, 0, 0, 0, 0, 0, 0, 0] := by
  have h0 : Memory.natBytes 0 7 = [0, 0, 0, 0, 0, 0, 0] := by decide
  rw [show (8 : Nat) = 7 + 1 from rfl, Memory.natBytes_succ, Nat.div_eq_of_lt hn, h0]

open Std.WP in
private theorem sysExit_triple (ctx : Core.Ctx) (status : UInt64) (w : World) :
    Std.WP.Triple
      (Effect.call ctx (Core.Callee.syscall 60) sysExit.sig [Data.toVal status] w
        fun x : UInt64 => (Data.toVal x, ([] : List Core.Val)))
      (status.toNat < 256)
      (fun v => ∃ e, v.2 = w ++ [e] ∧ ExitsWith status.toNat e)
      Lean.Order.bot := by
  apply Triple.intro
  intro hb
  have hbase := @Effect.extern_triple UInt64 ctx (.syscall 60) sysExit.sig
    [Data.toVal status] w (fun x : UInt64 => (Data.toVal x, []))
    (.syscall 60) (fun _ _ => rfl)
  have hpre : ∃ r, ctx.callExtern (.syscall 60) sysExit.sig [Data.toVal status] w = some r ∧
      ∃ x : UInt64, (Data.toVal x, ([] : List Core.Val)) = (r.result, r.finals) := by
    rcases ctx with ⟨⟨_, hwt | hwt⟩, _, _⟩ <;> subst hwt
    · simp (disch := first | omega | decide) [Core.Ctx.callExtern, Core.Sig.syscallForm,
        sysExit.sig, Core.externParams, Core.externParam_scalar, Core.externResult_scalar,
        Core.externFinals, Core.scalarWords, Core.Scalar.size, Core.Scalar.bytes,
        Core.Width.bytes, Data.toVal_u64, natBytes_8_small hb, Core.Layout.bytesToNat,
        Nat.mod_eq_of_lt hb, Millipede.toNat_lt_u64, Millipede.Effect.exists_toNat_u64]
      exact Nat.mod_lt _ (by decide)
    · simp (disch := first | omega | decide) [Core.Ctx.callExtern, Core.Sig.syscallForm,
        sysExit.sig, Core.externParams, Core.externParam_scalar, Core.externResult_scalar,
        Core.externFinals, Core.scalarWords, Core.Scalar.size, Core.Scalar.bytes,
        Core.Width.bytes, Data.toVal_u64, Core.Layout.bytesToNat_natBytes,
        Millipede.toNat_lt_u64, Millipede.Effect.exists_toNat_u64]
      exact Nat.mod_lt _ (by decide)
  obtain ⟨v, hv, r, hr, -, hw⟩ := Triple.option_some hbase hpre
  rw [hv]
  obtain ⟨params, _, _, hparams, hworld, -⟩ := Effect.callExtern_answered hr
  refine ⟨_, hw.trans hworld, ⟨rfl, ?_⟩⟩
  have hlt64 : status.toNat < 18446744073709551616 := status.toNat_lt
  rcases ctx with ⟨⟨_, hwt | hwt⟩, _, _⟩ <;> subst hwt
  · simp (disch := first | omega | decide) [sysExit.sig, Core.externParams,
      Core.externParam_scalar, Core.scalarWords, Core.Scalar.size, Core.Scalar.bytes,
      Core.Width.bytes, Data.toVal_u64, natBytes_8_small hb, Core.Layout.bytesToNat,
      Nat.mod_eq_of_lt hb, hlt64] at hparams
    subst hparams; exact Or.inr rfl
  · simp (disch := first | omega | decide) [sysExit.sig, Core.externParams,
      Core.externParam_scalar, Core.scalarWords, Core.Scalar.size, Core.Scalar.bytes,
      Core.Width.bytes, Data.toVal_u64, Core.Layout.bytesToNat_natBytes,
      Millipede.toNat_lt_u64] at hparams
    subst hparams; exact Or.inl rfl

open Std.WP in
private theorem socketOpen_dgram_triple (ctx : Core.Ctx) (d k p : UInt64) (w : World) :
    Std.WP.Triple
      (Effect.call ctx (Core.Callee.syscall 41) socketOpen.sig
        [Data.toVal d, Data.toVal k, Data.toVal p] w
        fun x : Int64 => (Data.toVal x, ([] : List Core.Val)))
      (d = 2 ∧ k = 2 ∧ p = 0)
      (fun v => ∃ e, v.2 = w ++ [e] ∧ e.call.name = .syscall 41 ∧
        (e.call.args = [2, 2, 0] ∨ e.call.args = [2, 0, 2, 0, 0, 0]) ∧
        v.1.toBitVec.toNat = e.answer.result % 2 ^ 64)
      Lean.Order.bot := by
  apply Triple.intro
  rintro ⟨rfl, rfl, rfl⟩
  have h2 : Memory.natBytes 2 8 = [2, 0, 0, 0, 0, 0, 0, 0] := by decide
  have h0 : Memory.natBytes 0 8 = [0, 0, 0, 0, 0, 0, 0, 0] := by decide
  have hbase := @Effect.extern_triple Int64 ctx (.syscall 41) socketOpen.sig
    [Data.toVal (2 : UInt64), Data.toVal (2 : UInt64), Data.toVal (0 : UInt64)] w
    (fun x : Int64 => (Data.toVal x, [])) (.syscall 41) (fun _ _ => rfl)
  have hpre : ∃ r, ctx.callExtern (.syscall 41) socketOpen.sig
      [Data.toVal (2 : UInt64), Data.toVal (2 : UInt64), Data.toVal (0 : UInt64)] w = some r ∧
      ∃ x : Int64, (Data.toVal x, ([] : List Core.Val)) = (r.result, r.finals) := by
    rcases ctx with ⟨⟨_, hwt | hwt⟩, _, _⟩ <;> subst hwt
    · simp (disch := first | omega | decide) [Core.Ctx.callExtern, Core.Sig.syscallForm,
        socketOpen.sig, Core.externParams, Core.externParam_scalar, Core.externResult_scalar,
        Core.externFinals, Core.scalarWords, Core.Scalar.size, Core.Scalar.bytes,
        Core.Width.bytes, Data.toVal_u64, Data.toVal_i64, UInt64.reduceToNat, h2, h0,
        Core.Layout.bytesToNat, Millipede.Effect.exists_toNat_i64]
      exact Nat.mod_lt _ (by decide)
    · simp (disch := first | omega | decide) [Core.Ctx.callExtern, Core.Sig.syscallForm,
        socketOpen.sig, Core.externParams, Core.externParam_scalar, Core.externResult_scalar,
        Core.externFinals, Core.scalarWords, Core.Scalar.size, Core.Scalar.bytes,
        Core.Width.bytes, Data.toVal_u64, Data.toVal_i64, Core.Layout.bytesToNat_natBytes,
        Millipede.Effect.exists_toNat_i64]
      exact Nat.mod_lt _ (by decide)
  obtain ⟨v, hv, r, hr, henc, hw⟩ := Triple.option_some hbase hpre
  rw [hv]
  obtain ⟨params, bytesIn, _, hparams, hworld, hres⟩ := Effect.callExtern_answered hr
  have hv1 : v.1.toBitVec.toNat =
      (ctx.oracle w ⟨.syscall 41, params.flatMap (·.words), bytesIn⟩).result % 2 ^ 64 := by
    have hres1 : r.result = Data.toVal v.1 := (Prod.mk.inj henc).1.symm
    rw [hres1, Data.toVal_i64] at hres
    rcases ctx with ⟨⟨_, hwt | hwt⟩, _, _⟩ <;> subst hwt <;>
    · simp only [socketOpen.sig, Core.externResult_scalar (by decide : Core.Scalar.i64 ≠ .bool),
        Core.Scalar.size] at hres
      have hval := Core.Val.scalar.inj (Option.some.inj hres)
      exact hval.2.symm
  refine ⟨_, hw.trans hworld, rfl, ?_, hv1⟩
  rcases ctx with ⟨⟨_, hwt | hwt⟩, _, _⟩ <;> subst hwt
  · simp (disch := first | omega | decide) [socketOpen.sig, Core.externParams,
      Core.externParam_scalar, Core.scalarWords, Core.Scalar.size, Core.Scalar.bytes,
      Core.Width.bytes, Data.toVal_u64, UInt64.reduceToNat, h2, h0,
      Core.Layout.bytesToNat] at hparams
    subst hparams; exact Or.inr rfl
  · simp (disch := first | omega | decide) [socketOpen.sig, Core.externParams,
      Core.externParam_scalar, Core.scalarWords, Core.Scalar.size, Core.Scalar.bytes,
      Core.Width.bytes, Data.toVal_u64, Core.Layout.bytesToNat_natBytes] at hparams
    subst hparams; exact Or.inl rfl

-- The number written in decimal in bytes `start` to `stop` of `buf`, or `0` when the range is
-- empty, has a non-digit, or exceeds `65535`.
set_option mp.autoProve false in
mp def parsePort (buf : &Arr UInt8 4096) (start : usize) (stop : usize)
    ensures result < 65536 ∧ result = (parsePortSpec buf start stop).toNat : UInt64 := do
  let mut port : UInt64 := 0
  let mut ok := start < stop
  for i in 0...<4096 do
    if ok && start ≤ i && i < stop then
      let d := buf[i]
      if d < 48 || d > 57 || port > 6553 then
        ok := false
      else
        port := port * 10 + (d - 48).toUInt64
  if !ok || port > 65535 then
    return 0
  return port

private theorem parsePortLoop_succ (buf : Arr UInt8 4096) (start stop cur : Nat)
    (hlt : cur < 4096) {good : Bool} {port : UInt64}
    (hinv : (good, port) = parsePortLoop buf start stop cur) :
    parsePortLoop buf start stop (cur + 1) =
      if good && start ≤ cur && cur < stop then
        if buf[cur] < 48 || buf[cur] > 57 || port > 6553 then (false, port)
        else (true, port * 10 + (buf[cur] - 48).toUInt64)
      else (good, port) := by
  rw [parsePortLoop, ← hinv]
  simp [parsePortStep, hlt]

private theorem parsePortSpec_eq_zero {buf : Arr UInt8 4096} {start stop : Nat}
    {ok : Bool} {port : UInt64} (h : (ok, port) = parsePortLoop buf start stop 4096)
    (hbad : (!ok || port > 65535) = true) :
    0 < 65536 ∧ 0 = (parsePortSpec buf start stop).toNat := by
  have h1 : (parsePortLoop buf start stop 4096).1 = ok := (congrArg Prod.fst h).symm
  have h2 : (parsePortLoop buf start stop 4096).2 = port := (congrArg Prod.snd h).symm
  simp [parsePortSpec, h1, h2, hbad]

private theorem parsePortSpec_eq_port {buf : Arr UInt8 4096} {start stop : Nat}
    {ok : Bool} {port : UInt64} (h : (ok, port) = parsePortLoop buf start stop 4096)
    (hok : ¬ (!ok || port > 65535) = true) :
    port.toNat < 65536 ∧ port.toNat = (parsePortSpec buf start stop).toNat := by
  have h1 : (parsePortLoop buf start stop 4096).1 = ok := (congrArg Prod.fst h).symm
  have h2 : (parsePortLoop buf start stop 4096).2 = port := (congrArg Prod.snd h).symm
  have hfalse : (!ok || port > 65535) = false := Bool.eq_false_iff.mpr hok
  have hgt : port.toNat ≤ 65535 := by
    cases hok' : ok
    · simp [hok'] at hfalse
    · simp only [hok', Bool.not_true, Bool.false_or, decide_eq_false_iff_not,
        GT.gt, UInt64.lt_iff_toNat_lt, UInt64.reduceToNat] at hfalse
      omega
  refine ⟨by omega, ?_⟩
  simp [parsePortSpec, h1, h2, hfalse]

private theorem u8_not_ge_48_absurd {b : UInt8} (h1 : ¬decide (b < 48) = true)
    (h2 : ¬Scalar.toNat (48 : Nat) ≤ Scalar.toNat b) : False := by
  have h48 : (48 : UInt8).toNat = 48 := rfl
  have h48n : Scalar.toNat (48 : Nat) = 48 := rfl
  simp only [decide_eq_true_eq, UInt8.lt_iff_toNat_lt, Scalar.toNat_u8, h48, h48n] at h1 h2
  omega

private theorem u64_mul_10_not_lt_absurd {a : UInt64} (h1 : ¬decide (6553 < a) = true)
    (h2 : ¬Scalar.toNat a * Scalar.toNat (10 : Nat) < Scalar.bound UInt64) : False := by
  have h10n : Scalar.toNat (10 : Nat) = 10 := rfl
  have h6553 : (6553 : UInt64).toNat = 6553 := rfl
  simp only [decide_eq_true_eq, UInt64.lt_iff_toNat_lt, Scalar.toNat_u64, Scalar.bound_u64,
    h10n, h6553] at h1 h2
  omega

private theorem u64_step_add_not_lt_absurd {a : UInt64} {b : UInt8}
    (h1 : ¬decide (b < 48) = true) (h2 : ¬decide (57 < b) = true)
    (h3 : ¬decide (6553 < a) = true)
    (h4 : ¬Scalar.toNat (a * 10) + Scalar.toNat (b - 48).toUInt64 < Scalar.bound UInt64) :
    False := by
  have h48 : (48 : UInt8).toNat = 48 := rfl
  have h57 : (57 : UInt8).toNat = 57 := rfl
  have h10 : (10 : UInt64).toNat = 10 := rfl
  have h6553 : (6553 : UInt64).toNat = 6553 := rfl
  simp only [decide_eq_true_eq, UInt8.lt_iff_toNat_lt, UInt64.lt_iff_toNat_lt,
    Scalar.toNat_u64, Scalar.bound_u64, UInt64.toNat_mul,
    UInt8.toNat_toUInt64, h48, h57, h10, h6553] at h1 h2 h3 h4
  rw [Nat.mod_eq_of_lt (by omega)] at h4
  rw [UInt8.toNat_sub_of_le b 48 (UInt8.le_iff_toNat_le.mpr (by rw [h48]; omega))] at h4
  omega

mp prove parsePort by
  intro buf start stop
  vcgen [parsePort, parsePort.Pre, parsePort.Post] invariants
    · fun pref _ (s : Option Empty × UInt64 × Bool) =>
        s.1 = none ∧ (s.2.2, s.2.1) = parsePortLoop buf start stop pref.length
  all_goals mp_name_vcs
  all_goals try contradiction
  all_goals try cases ‹false = true›
  all_goals try exact absurd (rfl : true = true) ‹¬ true = true›
  all_goals try exact False.elim (‹¬ _ ≤ 4096› (by simp only [Scalar.toNat_usize]; omega))
  all_goals try (simp only [parsePortLoop, List.length_nil]; done)
  all_goals
    first
    | (have hsp := Range.split_usize ‹_ = _ ++ _ :: _›
       first
       | omega
       | exact False.elim (u8_not_ge_48_absurd (by assumption) (by assumption))
       | exact False.elim (u64_mul_10_not_lt_absurd (by assumption) (by assumption))
       | exact False.elim (u64_step_add_not_lt_absurd (by assumption) (by assumption)
           (by assumption) (by assumption))
       | (obtain ⟨_, hloop⟩ := ‹_ = none ∧ _›
          have hcur := hsp.1.symm
          rw [hcur] at hloop
          rw [List.length_append, List.length_singleton, hcur,
            parsePortLoop_succ buf start stop _ (by omega) hloop]
          clear hloop hcur
          split <;> (try split) <;>
            simp_all only [GT.gt, Bool.true_and, Bool.false_and, Bool.and_eq_true,
              Bool.or_eq_true, decide_eq_true_eq,
              true_or, or_true, or_false, and_true, true_and, and_false, false_and,
              not_true_eq_false, not_false_eq_true]))
    | (obtain ⟨_, hloop⟩ := ‹_ = none ∧ _›
       rw [length_range_usize] at hloop
       simp only [parsePort.Post, UInt64.toNat_zero]
       first
       | exact parsePortSpec_eq_zero hloop (by
           simp only [Bool.or_eq_true, GT.gt]
           first | exact Or.inl ‹(!_) = true› | exact Or.inr ‹decide (_ < _) = true›)
       | exact parsePortSpec_eq_port hloop (by
           simp only [Bool.or_eq_true, GT.gt]; rintro (h | h) <;> contradiction))

private theorem loopback_vec_toList (port : UInt64) :
    (#v[(2 : UInt8), 0, (port / 256).toUInt8, (port % 256).toUInt8, 127, 0, 0, 1,
      0, 0, 0, 0, 0, 0, 0, 0]).toList = loopbackAddr port.toNat := by
  have h1 : (port / 256).toUInt8 = UInt8.ofNat (port.toNat / 256) := UInt8.toNat_inj.mp (by
    rw [UInt64.toNat_toUInt8, UInt64.toNat_div, show (256 : UInt64).toNat = 256 from rfl,
      UInt8.toNat_ofNat'])
  have h2 : (port % 256).toUInt8 = UInt8.ofNat (port.toNat % 256) := UInt8.toNat_inj.mp (by
    rw [UInt64.toNat_toUInt8, UInt64.toNat_mod, show (256 : UInt64).toNat = 256 from rfl,
      UInt8.toNat_ofNat'])
  rw [show (#v[(2 : UInt8), 0, (port / 256).toUInt8, (port % 256).toUInt8, 127, 0, 0, 1,
      0, 0, 0, 0, 0, 0, 0, 0] : Arr UInt8 16).toList =
      [2, 0, (port / 256).toUInt8, (port % 256).toUInt8, 127, 0, 0, 1,
        0, 0, 0, 0, 0, 0, 0, 0] from rfl, h1, h2]
  rfl

private theorem i64_neg_toInt {fd : Int64} (h : fd < 0) :
    2 ^ 63 ≤ fd.toBitVec.toNat ∧
      fd.toInt = (fd.toBitVec.toNat : Int) - 2 ^ 64 ∧ fd.toInt < 0 := by
  have hi : fd.toInt = if 2 * fd.toBitVec.toNat < 2 ^ 64 then (fd.toBitVec.toNat : Int)
      else (fd.toBitVec.toNat : Int) - 2 ^ 64 := by
    rw [← Int64.toInt_toBitVec, BitVec.toInt_eq_toNat_cond]; rfl
  have hlt := fd.toBitVec.isLt
  simp only [Int64.lt_iff_toInt_lt, show (0 : Int64).toInt = 0 from rfl, hi] at h ⊢
  split at h <;> omega

private theorem i64_ge_zero_toBitVec {fd : Int64} (h : ¬ fd < 0) :
    0 ≤ fd.toInt ∧ fd.toBitVec.toNat < 2 ^ 63 ∧ fd.toInt = (fd.toBitVec.toNat : Int) := by
  have hi : fd.toInt = if 2 * fd.toBitVec.toNat < 2 ^ 64 then (fd.toBitVec.toNat : Int)
      else (fd.toBitVec.toNat : Int) - 2 ^ 64 := by
    rw [← Int64.toInt_toBitVec, BitVec.toInt_eq_toNat_cond]; rfl
  have hlt := fd.toBitVec.isLt
  simp only [Int64.lt_iff_toInt_lt, show (0 : Int64).toInt = 0 from rfl, hi] at h ⊢
  omega

private theorem i64_neg_decide {fd : Int64} (h : decide (fd < Int64.ofNat 0) = true) :
    2 ^ 63 ≤ fd.toBitVec.toNat ∧
      fd.toInt = (fd.toBitVec.toNat : Int) - 2 ^ 64 ∧ fd.toInt < 0 :=
  i64_neg_toInt (by simpa using h)

private theorem i64_not_neg {fd : Int64} (h : ¬ decide (fd < Int64.ofNat 0) = true) :
    0 ≤ fd.toInt ∧ fd.toBitVec.toNat < 2 ^ 63 ∧ fd.toInt = (fd.toBitVec.toNat : Int) :=
  i64_ge_zero_toBitVec (by simpa using h)

private theorem i64_eq_zero {x : Int64} (h : ¬ (x != Int64.ofNat 0) = true) :
    x.toBitVec.toNat = 0 := by
  have h0 : x = 0 := by simpa using h
  simp [h0]

private theorem i64_ne_zero {x : Int64} (h : (x != Int64.ofNat 0) = true) :
    x.toBitVec.toNat ≠ 0 := by
  have hbne : x ≠ 0 := by simpa using h
  exact fun hz => hbne (Int64.toBitVec_inj.mp (BitVec.eq_of_toNat_eq hz))

-- The socket bound to `port` of 127.0.0.1, or a negative number on an error.
set_option mp.autoProve false in
mp def bindLoopback (port : UInt64) requires port < 65536
    ensures BindEvents port events result : Int64 := do
  let fd := socketOpen 2 2 0
  if fd < 0 then
    return fd
  let addr : Arr UInt8 16 := #v[2, 0, (port / 256).toUInt8, (port % 256).toUInt8, 127, 0, 0, 1,
    0, 0, 0, 0, 0, 0, 0, 0]
  let bound := socketBind fd.toUInt64 (&addr[0...<16])
  if bound != 0 then
    return -1
  return fd

private theorem u64_256_ne_zero_absurd (h : ¬¬Scalar.toNat (256 : UInt64) = 0) : False := by
  have h256 : Scalar.toNat (256 : UInt64) = 256 := rfl
  rw [h256] at h
  omega

private theorem u64_div_256_lt_absurd {p : UInt64} (hp : p < 65536)
    (h : ¬(p / 256).toNat < 256) : False := by
  rw [UInt64.lt_iff_toNat_lt] at hp
  rw [UInt64.toNat_div] at h
  have h256 : (256 : UInt64).toNat = 256 := rfl
  have h65536 : (65536 : UInt64).toNat = 65536 := rfl
  rw [h256] at h
  rw [h65536] at hp
  omega

private theorem u64_mod_256_lt_absurd {p : UInt64} (h : ¬(p % 256).toNat < 256) : False := by
  rw [UInt64.toNat_mod] at h
  have h256 : (256 : UInt64).toNat = 256 := rfl
  rw [h256] at h
  omega

mp prove bindLoopback by
  intro ctx _ world
  have h_open := socketOpen_dgram_triple ctx
  have h_bind := socketBind.triple ctx
  mp_vcgen [h_open, h_bind]
  all_goals try exact ⟨rfl, rfl, rfl⟩
  all_goals try exact (i64_not_neg h_else).1
  all_goals try ((try simp only [Millipede.sizeMax_eq] at *); omega)
  all_goals try (exfalso; exact absurd (i64_not_neg h_else).1 (by assumption))
  all_goals try exact False.elim (u64_256_ne_zero_absurd (by assumption))
  all_goals try exact False.elim (u64_div_256_lt_absurd
    (by try unfold bindLoopback.Pre at h_pre; exact h_pre) (by assumption))
  all_goals try exact False.elim (u64_mod_256_lt_absurd (by assumption))
  · obtain ⟨eOpen, hew, ho1, ho2, ho3⟩ := ‹∃ e : Event, _ = world ++ [e] ∧ _›
    have ⟨hb, hi, hlt⟩ := i64_neg_decide h_then
    refine ⟨[eOpen], hew, ?_⟩
    simp only [bindLoopback.Post, BindEvents]
    exact Or.inl ⟨eOpen, rfl, ho1, ho2, by omega, by omega, hlt⟩
  · obtain ⟨eOpen, hew1, ho1, ho2, ho3⟩ :=
      ‹∃ e : Event, _ = world ++ [e] ∧ e.call.name = .syscall 41 ∧ _›
    obtain ⟨eBind, hew2, hb1, hb2, hb3⟩ := ‹∃ e : Event, _ ∧ e.call.name = .syscall 49 ∧ _›
    have ⟨_hle, hbit, _hint⟩ := i64_not_neg h_else
    have hnz := i64_ne_zero h_then
    refine ⟨[eOpen, eBind], by simp [hew2, hew1], ?_⟩
    simp only [bindLoopback.Post, BindEvents]
    exact Or.inr (Or.inl ⟨eOpen, eBind, rfl, ho1, ho2, by omega, hb1,
      by
        simp only [true_and, ↓reduceIte] at *
        exact hb2.trans (‹_ = (#v[(2 : UInt8), 0, (port / 256).toUInt8, (port % 256).toUInt8,
          127, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] : Arr UInt8 16).toList›.trans
          (loopback_vec_toList port)),
      by omega, by decide⟩)
  · obtain ⟨eOpen, hew1, ho1, ho2, ho3⟩ :=
      ‹∃ e : Event, _ = world ++ [e] ∧ e.call.name = .syscall 41 ∧ _›
    obtain ⟨eBind, hew2, hb1, hb2, hb3⟩ := ‹∃ e : Event, _ ∧ e.call.name = .syscall 49 ∧ _›
    have ⟨hle, _hbit, _hint⟩ := i64_not_neg h_else
    have hz := i64_eq_zero h_else_2
    refine ⟨[eOpen, eBind], by simp [hew2, hew1], ?_⟩
    simp only [bindLoopback.Post, BindEvents]
    exact Or.inr (Or.inr ⟨eOpen, eBind, rfl, ho1, ho2, by omega, by omega, hle, hb1,
      by
        simp only [true_and, ↓reduceIte] at *
        exact hb2.trans (‹_ = (#v[(2 : UInt8), 0, (port / 256).toUInt8, (port % 256).toUInt8,
          127, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] : Arr UInt8 16).toList›.trans
          (loopback_vec_toList port)),
      by omega⟩)

private theorem noExit_of_readsFile {ev : List Event} (h : Trace.Always ReadsFile ev) :
    NoExit ev := by
  intro e he
  rcases h e he with ha | hb | hc
  · simp [ha]
  · simp [hb]
  · simp [hc]

-- Reads arg 1, parses the port, opens a UDP socket, and binds `127.0.0.1:PORT`, or exits
-- with status 2 on invalid syntax / port 0 or status 1 on socket/bind error.
set_option mp.autoProve false in
public mp def udpEchoInit (r : &mut EchoRoot)
    ensures InitEvents events r'.line : Unit := do
  let len := readCmdline (&mut r.line)
  let start := argStart (&r.line) len 1
  let stop := argEnd (&r.line) len start
  let port := parsePort (&r.line) start stop
  if port == 0 then
    let _ := sysExit 2
  else
    let fd := bindLoopback port
    if fd < 0 then
      let _ := sysExit 1
    else
      r.fd := fd.toUInt64

mp prove udpEchoInit by
  intro ctx meets world
  have h_cmd := fun buf w =>
    Millipede.Effect.call_triple
      (meets "Millipede.Lib.Args.readCmdline" readCmdline.coreSpec (by simp [udpEchoInit.specs]))
      (by intro _ _ h
          simp only [Prod.mk.injEq, List.cons.injEq, and_true, Millipede.Data.toVal_inj] at h
          simp [Prod.ext_iff, h])
      buf w
  have h_bind := fun port w =>
    Millipede.Effect.call_triple
      (meets "_private.Millipede.Examples.Net.UdpEcho.0.Millipede.Examples.UdpEcho.bindLoopback"
        bindLoopback.coreSpec (by simp [udpEchoInit.specs]))
      (by intro _ _ h
          simp only [Prod.mk.injEq, Millipede.Data.toVal_inj] at h
          exact h.1)
      port w
  have h_exit := sysExit_triple ctx
  mp_vcgen [h_cmd, h_bind, h_exit]
  all_goals try exact trivial
  all_goals try (
    refine And.intro ?_ ?_
    · exact trivial
    · simp (disch := mp_admits_disch) only [↓ Millipede.Data.admits_of_fits,
        Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList,
        Millipede.Core.Ty.admitsPassed, Bool.and_true, readCmdline.sig]
      done)
  all_goals obtain ⟨evCmd, hewCmd, hcmdPost⟩ :=
    ‹∃ events, _ = world ++ events ∧ readCmdline.Post _ _ _ world events ctx.width›
  all_goals simp only [readCmdline.Post] at hcmdPost
  all_goals obtain ⟨hlenCmd, hreadsCmd⟩ := hcmdPost
  all_goals try (simp only [UInt64.reduceToNat]; omega)
  all_goals try (
    try simp only [argStart.Pre, argEnd.Pre, parsePort.Pre,
      argStart.Post, argEnd.Post, parsePort.Post] at *
    first | omega | (constructor <;> omega))
  all_goals try (
    refine And.intro ?_ ?_
    · simp only [bindLoopback.Pre, parsePort.Post] at *
      first
      | exact h_parsePort.1
      | exact UInt64.lt_iff_toNat_lt.mpr h_parsePort.1
    · simp (disch := mp_admits_disch) only [↓ Millipede.Data.admits_of_fits,
        Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList,
        Millipede.Core.Ty.admitsPassed, Bool.and_true, bindLoopback.sig]
      done)
  all_goals try exact And.intro (by omega) (by omega)
  all_goals try (
    exfalso
    exact absurd (i64_not_neg h_else_2).1 (by assumption))
  · obtain ⟨eExit, hewExit, hEx⟩ := ‹∃ e, _ = _ ++ [e] ∧ ExitsWith _ e›
    refine ⟨evCmd ++ [eExit], by simp [hewExit, hewCmd], ?_⟩
    simp only [udpEchoInit.Post, InitEvents, InitExited, ExitAfter, NoExit]
    refine Or.inr ⟨⟨evCmd, [], eExit, by simp, hreadsCmd, Or.inl ⟨rfl, hEx⟩⟩, ?_, ?_⟩
    · intro before e after heq hex
      have hno := noExit_of_readsFile hreadsCmd
      rcases List.append_eq_append_iff.mp (by simpa [List.append_assoc] using heq) with
        ⟨s, h1, hs⟩ | ⟨s, h1, hs⟩
      · cases s with
        | nil =>
          cases hs
          rfl
        | cons _ _ =>
          have hlen := congrArg List.length hs
          simp only [List.length_cons, List.length_append, List.length_nil] at hlen
          omega
      · cases s with
        | nil =>
          cases hs
          rfl
        | cons _ _ =>
          cases hs
          exact absurd hex (hno e (by simp [h1]))
    · intro hno
      exact absurd hEx.1 (hno _ (by simp))
  · obtain ⟨evBind, hewBind, hBind⟩ :=
      ‹∃ events, _ = _ ++ events ∧ bindLoopback.Post _ _ _ events ctx.width›
    simp only [bindLoopback.Post] at hBind
    obtain ⟨eExit, hewExit, hEx⟩ := ‹∃ e, _ = _ ++ [e] ∧ ExitsWith _ e›
    refine ⟨evCmd ++ evBind ++ [eExit], by simp [hewExit, hewBind, hewCmd], ?_⟩
    simp only [udpEchoInit.Post, InitEvents]
    simp only [parsePort.Post] at h_parsePort
    have hpNat : 1 ≤ r.toNat ∧ r.toNat < 65536 := by
      have hne : r ≠ 0 := by simpa using h_else
      have hnzNat : r.toNat ≠ 0 := fun h => hne (UInt64.toNat_inj.mp h)
      exact ⟨Nat.pos_of_ne_zero hnzNat, h_parsePort.1⟩
    rcases hBind with
      ⟨eOpen, rfl, ho1, ho2, -, -, _hneg⟩ |
      ⟨eOpen, eBind, rfl, ho1, ho2, hlt, hb1, hb2, hnz, -⟩ |
      ⟨eOpen, eBind, rfl, _ho1, _ho2, -, -, _hle, _hb1, _hb2, _hbz⟩
    · refine Or.inr ⟨⟨evCmd, [eOpen], eExit, by simp, hreadsCmd,
          Or.inr (Or.inl ⟨eOpen, rfl, ho1, ho2, hEx⟩)⟩, ?_, ?_⟩
      · intro before e after heq hex
        have hno := noExit_of_readsFile hreadsCmd
        rw [List.append_assoc] at heq
        rcases List.append_eq_append_iff.mp heq with ⟨s, h1, hs2⟩ | ⟨s, h1, hs2⟩
        · cases s with
          | nil =>
            simp only [List.nil_append, List.cons_append] at hs2
            cases hs2
            exact absurd hex (by simp [ho1])
          | cons _ t =>
            cases t with
            | nil =>
              cases hs2
              rfl
            | cons _ _ =>
              have hlen := congrArg List.length hs2
              simp only [List.length_cons, List.length_append, List.length_nil] at hlen
              omega
        · cases s with
          | nil =>
            simp only [List.nil_append, List.cons_append] at hs2
            cases hs2
            exact absurd hex (by simp [ho1])
          | cons _ _ =>
            cases hs2
            exact absurd hex (hno e (by simp [h1]))
      · intro hno
        exact absurd hEx.1 (hno _ (by simp))
    · refine Or.inr ⟨⟨evCmd, [eOpen, eBind], eExit, by simp, hreadsCmd,
          Or.inr (Or.inr ⟨eOpen, eBind, r.toNat, rfl, ho1, ho2, hlt, hb1, hb2, hnz,
            hpNat.1, hpNat.2, hEx⟩)⟩, ?_, ?_⟩
      · intro before e after heq hex
        have hno := noExit_of_readsFile hreadsCmd
        rw [List.append_assoc] at heq
        rcases List.append_eq_append_iff.mp heq with ⟨s, h1, hs2⟩ | ⟨s, h1, hs2⟩
        · cases s with
          | nil =>
            simp only [List.nil_append, List.cons_append] at hs2
            cases hs2
            exact absurd hex (by simp [ho1])
          | cons _ t =>
            cases t with
            | nil =>
              simp only [List.cons_append] at hs2
              cases hs2
              exact absurd hex (by simp [hb1])
            | cons _ u =>
              cases u with
              | nil =>
                cases hs2
                rfl
              | cons _ _ =>
                have hlen := congrArg List.length hs2
                simp only [List.length_cons, List.length_append, List.length_nil] at hlen
                omega
        · cases s with
          | nil =>
            simp only [List.nil_append, List.cons_append] at hs2
            cases hs2
            exact absurd hex (by simp [ho1])
          | cons _ _ =>
            cases hs2
            exact absurd hex (hno e (by simp [h1]))
      · intro hno
        exact absurd hEx.1 (hno _ (by simp))
    · have hneg := (i64_neg_decide h_then).2.2
      omega
  · obtain ⟨evBind, hewBind, hBind⟩ :=
      ‹∃ events, _ = _ ++ events ∧ bindLoopback.Post _ _ _ events ctx.width›
    simp only [bindLoopback.Post] at hBind
    refine ⟨evCmd ++ evBind, by simp [hewBind, hewCmd], ?_⟩
    simp only [udpEchoInit.Post, InitEvents]
    simp only [parsePort.Post, argStart.Post, argEnd.Post] at h_parsePort h_argStart h_argEnd
    obtain ⟨hportLt, hportEq⟩ := h_parsePort
    have hpNat : 1 ≤ r.toNat ∧ r.toNat < 65536 := by
      have hne : r ≠ 0 := by simpa using h_else
      have hnzNat : r.toNat ≠ 0 := fun h => hne (UInt64.toNat_inj.mp h)
      exact ⟨Nat.pos_of_ne_zero hnzNat, hportLt⟩
    rcases hBind with
      ⟨eOpen, rfl, -, -, -, -, hneg⟩ |
      ⟨eOpen, eBind, rfl, -, -, -, -, -, -, hneg⟩ |
      ⟨eOpen, eBind, rfl, ho1, ho2, hlt63, -, _hle, hb1, hb2, hbz⟩
    · omega
    · omega
    · refine Or.inl ⟨r.toNat, hpNat.1, hpNat.2, ⟨evCmd, eOpen, eBind, rfl,
          hreadsCmd, ho1, ho2, hlt63,
          hb1, hb2, hbz⟩, ?_, _, _, _, hlenCmd, h_argEnd.1, h_argEnd.2, ?_⟩
      · intro e he
        rcases List.mem_append.mp he with h1 | h2
        · exact noExit_of_readsFile hreadsCmd e h1
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
          rcases h2 with rfl | rfl <;> simp [ho1, hb1]
      · rw [hportEq]
        exact parsePortSpec_eq_decimal _ _ _ (by omega)

private theorem i64_branches (n : Int64) :
    (n == 0 → n.toBitVec.toNat = 0) ∧
    (¬ (n == 0) → (n < 0 ∨ n > 1536) → 1536 < n.toBitVec.toNat) ∧
    (¬ (n == 0) → ¬ (n < 0 ∨ n > 1536) →
      1 ≤ n.toBitVec.toNat ∧ n.toBitVec.toNat ≤ 1536 ∧
      0 ≤ n.toInt ∧ n.toInt ≤ sizeMax ∧ n.toInt.toNat = n.toBitVec.toNat) := by
  have hi : n.toInt = if 2 * n.toBitVec.toNat < 2 ^ 64 then (n.toBitVec.toNat : Int)
      else (n.toBitVec.toNat : Int) - 2 ^ 64 := by
    rw [← Int64.toInt_toBitVec, BitVec.toInt_eq_toNat_cond]; rfl
  have hlt := n.toBitVec.isLt
  have hs : sizeMax = 4294967295 := rfl
  have hlt0 : (n < 0) ↔ n.toInt < 0 := Int64.lt_iff_toInt_lt
  have hgt1536 : (n > 1536) ↔ (1536 : Int) < n.toInt := Int64.lt_iff_toInt_lt
  have heq0 : (n == 0) ↔ n = 0 := by simp
  refine ⟨fun h => ?_, fun hne hor => ?_, fun hne hnot => ?_⟩
  · have := heq0.mp h; subst this; simp
  · have hnz : n.toBitVec.toNat ≠ 0 := fun h =>
      hne (heq0.mpr (Int64.toBitVec_inj.mp (BitVec.eq_of_toNat_eq h)))
    rcases hor with hl | hg
    · rw [hlt0] at hl; omega
    · rw [hgt1536] at hg; omega
  · have hnz : n.toBitVec.toNat ≠ 0 := fun h =>
      hne (heq0.mpr (Int64.toBitVec_inj.mp (BitVec.eq_of_toNat_eq h)))
    rw [not_or, hlt0, hgt1536] at hnot
    omega

private theorem i64_eq_zero_nat {n : Int64} (h : (n == Int64.ofNat 0) = true) :
    n.toBitVec.toNat = 0 :=
  (i64_branches n).1 (by simpa using h)

private theorem i64_oob_lt {n : Int64} (hne : ¬ (n == Int64.ofNat 0) = true)
    (h : decide (n < Int64.ofNat 0) = true) : 1536 < n.toBitVec.toNat :=
  (i64_branches n).2.1 (by simpa using hne) (Or.inl (by simpa using h))

private theorem i64_oob_gt {n : Int64} (hne : ¬ (n == Int64.ofNat 0) = true)
    (h : decide (Int64.ofNat 1536 < n) = true) : 1536 < n.toBitVec.toNat :=
  (i64_branches n).2.1 (by simpa using hne) (Or.inr (by simpa using h))

private theorem i64_in_range {n : Int64} (hne : ¬ (n == Int64.ofNat 0) = true)
    (hl : ¬ decide (n < Int64.ofNat 0) = true)
    (hg : ¬ decide (Int64.ofNat 1536 < n) = true) :
    1 ≤ n.toBitVec.toNat ∧ n.toBitVec.toNat ≤ 1536 ∧
      (0 ≤ n.toInt ∧ n.toInt ≤ sizeMax) ∧ n.toInt.toNat = n.toBitVec.toNat := by
  have ⟨h1, h2, h3, h4, h5⟩ := (i64_branches n).2.2 (by simpa using hne) (by
    rintro (h | h)
    · exact hl (by simpa using h)
    · exact hg (by simpa using h))
  exact ⟨h1, h2, ⟨h3, h4⟩, h5⟩

-- Receive one datagram on `fd` and send it back to its sender, or exit cleanly on EOF/error.
set_option mp.autoProve false in
mp def echoOnce (fd : UInt64) (datagram : &mut Arr UInt8 1536) (peer : &mut Arr UInt8 16)
    ensures (echoProtocol.run .waiting events = some .waiting ∨
      echoProtocol.run .waiting events = some .closed) ∧
      EchoStepEvents datagram.toList peer.toList datagram'.toList peer'.toList events : Unit := do
  let n := socketRecvFrom fd (&mut datagram[0...<1536]) (&mut peer[0...<16])
  if n == 0 then
    let _ := sysExit 0
  else if n < 0 || n > 1536 then
    let _ := sysExit 1
  else
    let _ := socketSendTo fd (&datagram[0...<n.toUsize]) 0 (&peer[0...<16])

mp prove echoOnce by
  intro ctx _ world
  have h_recv := socketRecvFrom.triple ctx
  have h_send := socketSendTo.triple ctx
  have h_exit := sysExit_triple ctx
  mp_vcgen [h_recv, h_send, h_exit]
  all_goals try contradiction
  all_goals try cases ‹false = true›
  all_goals try exact absurd (rfl : true = true) ‹¬ true = true›
  all_goals try ((try simp only [Millipede.sizeMax_eq] at *); omega)
  all_goals try (exfalso; (try simp only [Millipede.sizeMax_eq] at *); omega)
  all_goals try (
    obtain ⟨_, -, -, -, hdR, hpR, -⟩ := ‹∃ e : Event, _ = world ++ [e] ∧ _›
    refine And.intro (by omega) ?_
    simp_all only [Core.layBytes_length, Vector.length_toList, true_and, ↓reduceIte]
    done)
  all_goals try exact (by decide : (0 : UInt64).toNat < 256)
  all_goals try exact (by decide : (1 : UInt64).toNat < 256)
  all_goals try (
    have ⟨h1, h1536, hbounds, hnat⟩ := i64_in_range h_else h_else_2 h_else_3
    first
    | exact hbounds
    | exact False.elim (absurd hbounds (by assumption))
    | ((try simp only [Millipede.sizeMax_eq] at *); omega)
    | (exfalso; (try simp only [Millipede.sizeMax_eq] at *); omega))
  all_goals
    first
    | (obtain ⟨eRecv, hewR, hRN, hRB, hdR, hpR, hRn⟩ := ‹∃ e : Event, _ = world ++ [e] ∧ _›
       obtain ⟨eExit, hewE, hEx⟩ := ‹∃ e : Event, _ ∧ ExitsWith _ e›
       first
       | (have hcnt : eRecv.answer.result % 2 ^ 64 = 0 := by
            have := i64_eq_zero_nat h_then
            omega
          refine ⟨[eRecv, eExit], by simp [hewE, hewR], Or.inr ?_,
            eRecv, hRN, ?_, ?_, ?_, Or.inl ⟨hcnt, eExit, rfl, hEx⟩⟩
          · simp [Trace.Monitor.run_cons, Trace.Monitor.run_nil, echoProtocol, hRN, hEx.1]
          · simp_all only [true_and, ↓reduceIte]
          · try simp only [true_and, ↓reduceIte] at *
            unfold nextDatagram
            simp_all
          · try simp only [true_and, ↓reduceIte] at *
            unfold nextPeer
            simp_all)
       | (have hcnt : 1536 < eRecv.answer.result % 2 ^ 64 := by
            first
            | exact hRn ▸ i64_oob_lt h_else (by assumption)
            | exact hRn ▸ i64_oob_gt h_else (by assumption)
          refine ⟨[eRecv, eExit], by simp [hewE, hewR], Or.inr ?_,
            eRecv, hRN, ?_, ?_, ?_, Or.inr (Or.inl ⟨hcnt, eExit, rfl, hEx⟩)⟩
          · simp [Trace.Monitor.run_cons, Trace.Monitor.run_nil, echoProtocol, hRN, hEx.1]
          · simp_all only [true_and, ↓reduceIte]
          · try simp only [true_and, ↓reduceIte] at *
            unfold nextDatagram
            simp_all
          · try simp only [true_and, ↓reduceIte] at *
            unfold nextPeer
            simp_all))
    | (obtain ⟨eRecv, hewR, hRN, hRB, hdR, hpR, hRn⟩ := ‹∃ e : Event, _ = world ++ [e] ∧ _›
       obtain ⟨eSend, hewS, hSN, hSB, _⟩ :=
         ‹∃ e : Event, _ = _ ++ [e] ∧ e.call.name = .syscall 44 ∧ _›
       have ⟨h1, h1536, _hbounds, hnat⟩ := i64_in_range h_else h_else_2 h_else_3
       refine ⟨[eRecv, eSend], by simp [hewS, hewR], Or.inl ?_,
         eRecv, hRN, ?_, ?_, ?_, Or.inr (Or.inr ⟨by omega, by omega, eSend, rfl, hSN, ?_⟩)⟩
       · simp [Trace.Monitor.run_cons, Trace.Monitor.run_nil, echoProtocol, hRN, hSN]
       · simp_all only [true_and, ↓reduceIte]
       · try simp only [true_and, ↓reduceIte] at *
         unfold nextDatagram
         simp_all
       · try simp only [true_and, ↓reduceIte] at *
         unfold nextPeer
         simp_all
       · (try simp only [true_and, ↓reduceIte, Nat.sub_zero, List.drop_zero] at *)
         rw [hSB]
         by_cases hfull : eRecv.answer.result % 2 ^ 64 = 1536
         · rw [hfull]
           rw [List.take_of_length_le (by simp)]
           simp_all
         · simp_all)

-- Receive one datagram on `r.fd` and answer or exit according to `EchoStepEvents`.
set_option mp.autoProve false in
public mp def udpEchoStep (r : &mut EchoRoot)
    ensures (echoProtocol.run .waiting events = some .waiting ∨
      echoProtocol.run .waiting events = some .closed) ∧
      EchoStepEvents r.datagram.toList r.peer.toList r'.datagram.toList r'.peer.toList events :
    Unit := do
  echoOnce r.fd (&mut r.datagram) (&mut r.peer)

mp prove udpEchoStep by
  intro ctx meets world
  have h_echo := fun fd dg pr w =>
    Millipede.Effect.call_triple
      (meets "_private.Millipede.Examples.Net.UdpEcho.0.Millipede.Examples.UdpEcho.echoOnce"
        echoOnce.coreSpec (by simp [udpEchoStep.specs]))
      (by intro _ _ h
          simp only [Prod.mk.injEq, List.cons.injEq, and_true, Millipede.Data.toVal_inj] at h
          simp [Prod.ext_iff, h])
      (fd, dg, pr) w
  dsimp only at h_echo
  mp_vcgen [h_echo]
  · simp (disch := mp_admits_disch) only [echoOnce.Pre, Millipede.Core.Sig.admitsArgs,
      Millipede.Core.admitsArgList, Millipede.Core.Ty.admitsPassed, Bool.and_true,
      echoOnce.sig, ↓ Millipede.Data.admits_of_fits]
    repeat' apply And.intro <;> exact True.intro
  · obtain ⟨ev, hev, hpost⟩ :=
      ‹∃ events, _ = world ++ events ∧ echoOnce.Post _ _ _ _ _ _ _ events _›
    exact ⟨ev, hev, hpost⟩

mp program udpEcho units [Millipede.Lib.Sys, Millipede.Lib.Io, Millipede.Lib.Args]
  (root : EchoRoot) init udpEchoInit step udpEchoStep invariant fun _ => True

/-! ## Trace correctness and monitor conformance -/

/-- Either `udpEchoInit` bound `127.0.0.1:port` (`1 ≤ port < 65536`) or it exited cleanly.
This is proof-only. -/
@[expose] public def CompleteInit (events : List Event) : Prop :=
  (∃ port, 1 ≤ port ∧ port < 65536 ∧ InitBound events port) ∨ InitExited events

/-- Complete receive-and-send echo steps starting from `(d0, p0)` and ending at `(d1, p1)`.
This is proof-only. -/
public inductive EchoLoopRunning :
    List UInt8 → List UInt8 → List UInt8 → List UInt8 → List Event → Prop where
  | nil (d p : List UInt8) : EchoLoopRunning d p d p []
  | snoc {d0 p0 d1 p1 d2 p2 : List UInt8} {ev : List Event} {eRecv eSend : Event} :
      EchoLoopRunning d0 p0 d1 p1 ev →
      eRecv.call.name = .cfn "mp_recvfrom" →
      eRecv.call.bytesIn = d1 ++ p1 →
      d2 = nextDatagram d1 eRecv →
      p2 = nextPeer p1 eRecv →
      1 ≤ eRecv.answer.result % 2 ^ 64 →
      eRecv.answer.result % 2 ^ 64 ≤ 1536 →
      eSend.call.name = .syscall 44 →
      eSend.call.bytesIn = d2.take (eRecv.answer.result % 2 ^ 64) ++ p2 →
      EchoLoopRunning d0 p0 d2 p2 (ev ++ [eRecv, eSend])

/-- Complete echo loop ending with an exit after `mp_recvfrom`. This is proof-only. -/
public inductive EchoLoopClosed (d0 p0 : List UInt8) : List Event → Prop where
  | exit {d1 p1 : List UInt8} {ev : List Event} {eRecv eExit : Event} :
      EchoLoopRunning d0 p0 d1 p1 ev →
      eRecv.call.name = .cfn "mp_recvfrom" →
      eRecv.call.bytesIn = d1 ++ p1 →
      ((eRecv.answer.result % 2 ^ 64 = 0 ∧ ExitsWith 0 eExit) ∨
       (1536 < eRecv.answer.result % 2 ^ 64 ∧ ExitsWith 1 eExit)) →
      EchoLoopClosed d0 p0 (ev ++ [eRecv, eExit])

/-- The prefix of `trace` before and including its first `exit` event. This is proof-only. -/
@[expose] public def cutExit (trace : List Event) : List Event :=
  (Link.Reactor.cutAtExit (fun c => c.name = .syscall 60) trace).1

/-- End-to-end trace property of `udpEcho` up to the first exit event. This is proof-only. -/
@[expose] public def EchoTraceOk (trace : List Event) : Prop :=
  ExitAfter trace ∧
  ((∃ full, CompleteInit full ∧ trace <+: full) ∨
   (∃ initEv loopEv port d0 p0, trace = initEv ++ loopEv ∧
      1 ≤ port ∧ port < 65536 ∧ InitBound initEv port ∧ NoExit initEv ∧
      d0.length = 1536 ∧ p0.length = 16 ∧
      ∃ full, loopEv <+: full ∧
        ((∃ d2 p2, EchoLoopRunning d0 p0 d2 p2 full) ∨ EchoLoopClosed d0 p0 full)))

/-- Invariant carried over the reactor root value and event world by `udpEcho_traceObligations`.
This is proof-only. -/
@[expose] public def EchoInv (rootVal : Core.Val) (world : List Event) : Prop :=
  EchoTraceOk (cutExit world) ∧
  (NoExit world →
    ∃ initEv loopEv port d0 p0, world = initEv ++ loopEv ∧
      1 ≤ port ∧ port < 65536 ∧ InitBound initEv port ∧ NoExit initEv ∧ NoExit loopEv ∧
      d0.length = 1536 ∧ p0.length = 16 ∧
      ∃ root : EchoRoot, rootVal = Data.toVal root ∧
        EchoLoopRunning d0 p0 root.datagram.toList root.peer.toList loopEv)

private theorem exitAfter_prefix {a p : List Event} (ha : ExitAfter a) (hp : p <+: a) :
    ExitAfter p := by
  obtain ⟨rest, rfl⟩ := hp
  intro before e after heq hex
  have h := ha before e (after ++ rest) (by rw [heq, List.append_assoc, List.cons_append]) hex
  cases after with
  | nil => rfl
  | cons _ _ => cases h

private theorem prefix_append_cases {α : Type} {a b p : List α} (h : p <+: a ++ b) :
    p <+: a ∨ ∃ q, p = a ++ q ∧ q <+: b := by
  obtain ⟨rest, hrest⟩ := h
  rcases List.append_eq_append_iff.mp hrest.symm with ⟨s, ha, hb⟩ | ⟨s, hp, hs⟩
  · exact Or.inr ⟨s, ha, ⟨rest, hb.symm⟩⟩
  · exact Or.inl ⟨s, hp.symm⟩

private theorem echoTraceOk_prefixClosed : Trace.PrefixClosed EchoTraceOk := by
  intro p t hp ⟨hea, hbody⟩
  refine ⟨exitAfter_prefix hea hp, ?_⟩
  rcases hbody with ⟨full, hc, htf⟩ |
      ⟨initEv, loopEv, port, d0, p0, rfl, hp1, hp2, hbound, hnoI, hd0, hp0, full, hlf, hfull⟩
  · exact Or.inl ⟨full, hc, hp.trans htf⟩
  · rcases prefix_append_cases hp with hpi | ⟨lp, rfl, hlp⟩
    · exact Or.inl ⟨initEv, Or.inl ⟨port, hp1, hp2, hbound⟩, hpi⟩
    · exact Or.inr ⟨initEv, lp, port, d0, p0, rfl, hp1, hp2, hbound, hnoI, hd0, hp0,
        full, hlp.trans hlf, hfull⟩

private theorem exitAfter_nil : ExitAfter [] := by
  intro before _ _ heq _
  cases before <;> cases heq

private theorem echoTraceOk_nil : EchoTraceOk [] :=
  ⟨exitAfter_nil,
   Or.inl ⟨[⟨⟨.syscall 60, [2], []⟩, ⟨0, []⟩⟩],
     Or.inr ⟨[], [], _, rfl, by simp, Or.inl ⟨rfl, rfl, Or.inl rfl⟩⟩, List.nil_prefix⟩⟩

private theorem noExit_append {a b : List Event} : NoExit (a ++ b) ↔ NoExit a ∧ NoExit b := by
  simp [NoExit, List.mem_append, or_imp, forall_and]

private theorem exitAfter_append_left {a b : List Event} (ha : NoExit a) (hb : ExitAfter b) :
    ExitAfter (a ++ b) := by
  intro before e after heq hex
  rcases List.append_eq_append_iff.mp heq with ⟨s, -, hbeq⟩ | ⟨s, haeq, hbeq⟩
  · exact hb s e after hbeq hex
  · cases s with
    | nil => simp only [List.nil_append] at hbeq; exact hb [] e after hbeq.symm hex
    | cons _ _ =>
      simp only [List.cons_append, List.cons.injEq] at hbeq
      exact absurd hex (ha e (by rw [haeq, hbeq.1]; simp))

private theorem exitAfter_of_noExit {a : List Event} (h : NoExit a) : ExitAfter a := by
  intro before e after heq hex
  exact absurd hex (h e (by rw [heq]; simp))

private theorem cutExit_eq_of_noExit : ∀ {a : List Event}, NoExit a → cutExit a = a
  | [], _ => rfl
  | e :: rest, h => by
    have hne : e.call.name ≠ .syscall 60 := h e List.mem_cons_self
    have hrest : NoExit rest := fun x hx => h x (List.mem_cons_of_mem e hx)
    simp only [cutExit, Link.Reactor.cutAtExit, hne, decide_false, Bool.false_eq_true, ite_false]
    congr 1
    exact cutExit_eq_of_noExit hrest

private theorem cutExit_append_of_noExit :
    ∀ {a b : List Event}, NoExit a → cutExit (a ++ b) = a ++ cutExit b
  | [], b, _ => rfl
  | e :: rest, b, h => by
    have hne : e.call.name ≠ .syscall 60 := h e List.mem_cons_self
    have hrest : NoExit rest := fun x hx => h x (List.mem_cons_of_mem e hx)
    simpa [cutExit, Link.Reactor.cutAtExit, hne] using cutExit_append_of_noExit (b := b) hrest

private theorem cutExit_append_of_exited :
    ∀ {a b : List Event}, ¬ NoExit a → cutExit (a ++ b) = cutExit a
  | [], _, h => absurd (fun _ hm => nomatch hm) h
  | e :: rest, b, h => by
    by_cases hex : e.call.name = .syscall 60
    · simp [cutExit, Link.Reactor.cutAtExit, hex]
    · have hrest : ¬ NoExit rest := fun hno => h fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact hex
        · exact hno x hmem
      simpa [cutExit, Link.Reactor.cutAtExit, hex] using cutExit_append_of_exited (b := b) hrest

private theorem cutExit_of_exitAfter {a : List Event} (hea : ExitAfter a) (hex : ¬ NoExit a) :
    cutExit a = a := by
  induction a with
  | nil => exact absurd (fun _ hm => nomatch hm) hex
  | cons e rest ih =>
    by_cases he : e.call.name = .syscall 60
    · have hnil := hea [] e rest rfl he
      subst hnil
      simp [cutExit, Link.Reactor.cutAtExit, he]
    · have hrest : ¬ NoExit rest := fun hno => hex fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hm
        · exact he
        · exact hno x hm
      have hrea : ExitAfter rest := fun before x after h =>
        hea (e :: before) x after (by simp [h])
      simpa [cutExit, Link.Reactor.cutAtExit, he] using ih hrea hrest

private theorem echoLoopRunning_noExit {d0 p0 d1 p1 : List UInt8} {ev : List Event}
    (h : EchoLoopRunning d0 p0 d1 p1 ev) : NoExit ev := by
  induction h with
  | nil => intro e hm; nomatch hm
  | snoc _ h1 _ _ _ _ _ h8 _ ih =>
    rw [noExit_append]
    refine ⟨ih, fun e hm => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> simp [h1, h8]

private theorem echoLoopRunning_run {d0 p0 d1 p1 : List UInt8} {ev : List Event}
    (h : EchoLoopRunning d0 p0 d1 p1 ev) : echoProtocol.run .waiting ev = some .waiting := by
  induction h with
  | nil => rfl
  | snoc _ h1 _ _ _ _ _ h8 _ ih =>
    rw [Trace.Monitor.run_append, ih, Option.bind_some]
    simp [Trace.Monitor.run_cons, Trace.Monitor.run_nil, echoProtocol, h1, h8]

private theorem echoLoopRunning_prefix_accepts {d0 p0 d1 p1 : List UInt8} {ev lp : List Event}
    (h : EchoLoopRunning d0 p0 d1 p1 ev) (hlp : lp <+: ev) : echoProtocol.Accepts lp := by
  induction h generalizing lp with
  | nil =>
    obtain rfl : lp = [] := List.prefix_nil.mp hlp
    exact ⟨.waiting, rfl⟩
  | snoc hr h1 _ _ _ _ _ h8 _ ih =>
    rcases prefix_append_cases hlp with hprev | ⟨q, rfl, hq⟩
    · exact ih hprev
    · have hrun : echoProtocol.run EchoPhase.waiting _ = some EchoPhase.waiting :=
        echoLoopRunning_run hr
      have hstart : echoProtocol.start = EchoPhase.waiting := rfl
      unfold Trace.Monitor.Accepts
      rw [Trace.Monitor.run_append, hstart, hrun, Option.bind_some]
      dsimp only [echoProtocol]
      rcases hq with ⟨rest, hrest⟩
      cases q with
      | nil => exact ⟨.waiting, rfl⟩
      | cons a qt =>
        cases qt with
        | nil =>
          cases hrest
          exact ⟨.answering, by simp [Trace.Monitor.run_cons, Trace.Monitor.run_nil, h1]⟩
        | cons b qtt =>
          cases qtt with
          | nil =>
            cases hrest
            exact ⟨.waiting, by simp [Trace.Monitor.run_cons, Trace.Monitor.run_nil, h1, h8]⟩
          | cons _ _ => cases hrest

private theorem echoLoopClosed_prefix_accepts {d0 p0 : List UInt8} {ev lp : List Event}
    (h : EchoLoopClosed d0 p0 ev) (hlp : lp <+: ev) : echoProtocol.Accepts lp := by
  cases h with
  | exit hr h1 _ hpair =>
    rename_i eRecv eExit _
    rcases prefix_append_cases hlp with hprev | ⟨q, rfl, hq⟩
    · exact echoLoopRunning_prefix_accepts hr hprev
    · have hrun : echoProtocol.run EchoPhase.waiting _ = some EchoPhase.waiting :=
        echoLoopRunning_run hr
      have hstart : echoProtocol.start = EchoPhase.waiting := rfl
      unfold Trace.Monitor.Accepts
      rw [Trace.Monitor.run_append, hstart, hrun, Option.bind_some]
      dsimp only [echoProtocol]
      rcases hq with ⟨rest, hrest⟩
      cases q with
      | nil => exact ⟨.waiting, rfl⟩
      | cons a qt =>
        cases qt with
        | nil =>
          cases hrest
          exact ⟨.answering, by simp [Trace.Monitor.run_cons, Trace.Monitor.run_nil, h1]⟩
        | cons b qtt =>
          cases qtt with
          | nil =>
            cases hrest
            have hex : eExit.call.name = .syscall 60 := by
              rcases hpair with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h.1
            exact ⟨.closed, by simp [Trace.Monitor.run_cons, Trace.Monitor.run_nil, h1, hex]⟩
          | cons _ _ => cases hrest

private theorem initBound_eq_prefix {init1 init2 tail1 tail2 : List Event} {p1 p2 : Nat}
    (h1 : InitBound init1 p1) (h2 : InitBound init2 p2)
    (heq : init1 ++ tail1 = init2 ++ tail2) :
    init1 = init2 ∧ tail1 = tail2 := by
  obtain ⟨c1, o1, b1, rfl, hc1, ho1, _, _, hb1, _, _⟩ := h1
  obtain ⟨c2, o2, b2, rfl, hc2, ho2, _, _, hb2, _, _⟩ := h2
  have hnc1 : ∀ e ∈ c1, e.call.name ≠ .syscall 49 := fun e he => by
    rcases hc1 e he with ha | ha | ha <;> simp [ha]
  have hnc2 : ∀ e ∈ c2, e.call.name ≠ .syscall 49 := fun e he => by
    rcases hc2 e he with ha | ha | ha <;> simp [ha]
  have hbindAt : ∀ {ca cb : List Event} {oa ob ba bb : Event} {ta tb : List Event},
      (∀ e ∈ cb, e.call.name ≠ .syscall 49) →
      ob.call.name = .syscall 41 →
      ba.call.name = .syscall 49 →
      ca ++ [oa, ba] ++ ta = cb ++ [ob, bb] ++ tb →
      ¬ ca.length < cb.length := by
    intro ca cb oa ob ba bb ta tb hnc hob hba he hlt
    have hget := congrArg (·[ca.length + 1]?) he
    rw [List.append_assoc, List.getElem?_append_right (by omega),
      show ca.length + 1 - ca.length = 1 by omega] at hget
    simp only [List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero] at hget
    rw [List.append_assoc] at hget
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hlt) with hlt' | heq'
    · rw [List.getElem?_append_left hlt'] at hget
      exact absurd hba (by
        have hh := List.getElem?_eq_some_iff.mp hget.symm
        obtain ⟨hlm, hval⟩ := hh
        rw [← hval]; exact hnc _ (List.getElem_mem hlm))
    · have hsub : ca.length + 1 - cb.length = 0 := by omega
      rw [List.getElem?_append_right (by omega), hsub] at hget
      simp only [List.cons_append, List.getElem?_cons_zero, Option.some.injEq] at hget
      exact absurd hba (by simp [hget, hob])
  have hlen : c1.length = c2.length := by
    rcases Nat.lt_trichotomy c1.length c2.length with hlt | heqLen | hgt
    · exact absurd hlt (hbindAt hnc2 ho2 hb1 heq)
    · exact heqLen
    · exact absurd hgt (hbindAt hnc1 ho1 hb2 heq.symm)
  have heq' : (c1 ++ [o1, b1]) ++ tail1 = (c2 ++ [o2, b2]) ++ tail2 := by
    simpa [List.append_assoc] using heq
  exact List.append_inj heq' (by simp [hlen])

private theorem pair_exitAfter {e1 e2 : Event} (h1 : e1.call.name ≠ .syscall 60) :
    ExitAfter [e1, e2] := by
  intro before e after heq hex
  cases before with
  | nil => cases heq; exact absurd hex h1
  | cons _ t =>
    cases t with
    | nil => cases after with | nil => rfl | cons _ _ => cases heq
    | cons _ _ => have hl := congrArg List.length heq; simp at hl

private theorem cutExit_prefix {p t : List Event} (hp : p <+: t) : cutExit p <+: cutExit t := by
  obtain ⟨rest, rfl⟩ := hp
  by_cases hno : NoExit p
  · rw [cutExit_eq_of_noExit hno, cutExit_append_of_noExit hno]
    exact ⟨cutExit rest, rfl⟩
  · rw [cutExit_append_of_exited hno]
    exact List.prefix_refl _

open Link in
/-- The trace obligations of `udpEcho`, establishing `EchoTraceOk` of every prefix trace up to
the first `exit`. This is proof-only. -/
public theorem udpEcho_traceObligations (toolchain : Toolchain) (specs : ProgramSpecs)
    (contracts : specs.contracts udpEcho.init = udpEchoInit.coreSpec.contract ∧
      specs.contracts udpEcho.step = udpEchoStep.coreSpec.contract) :
    TraceObligations toolchain udpEcho specs (fun _ => True) EchoInv
      (fun trace => EchoTraceOk (cutExit trace)) := by
  refine { establishes := ?_, preserves := ?_, gives := ?_ }
  · intro root _ root' r events hreq hens finals hworld _
    rw [contracts.1] at hreq hens
    obtain ⟨x, hx, pre⟩ := hreq
    obtain ⟨⟨_, out⟩, added, henc, hworld', post⟩ := hens x hx pre
    rw [hworld, List.nil_append] at hworld'
    obtain rfl : events = added := hworld'
    have hroot' : root' = Data.toVal out := by
      have hf := (Prod.mk.inj henc).2
      rw [finals, List.cons.injEq] at hf
      exact hf.1.symm
    rcases post with ⟨port, hp1, hp2, hbound, hno, _⟩ | ⟨hexit, hea, hnex⟩
    · dsimp only [EchoInv]
      rw [hworld, List.nil_append, cutExit_eq_of_noExit hno]
      refine ⟨⟨exitAfter_of_noExit hno,
          Or.inl ⟨events, Or.inl ⟨port, hp1, hp2, hbound⟩, List.prefix_refl _⟩⟩,
        fun _ => ⟨events, [], port, out.datagram.toList, out.peer.toList,
          by simp, hp1, hp2, hbound, hno,
          (fun _ hm => nomatch hm), by simp [Vector.length_toList],
          by simp [Vector.length_toList], out, hroot', EchoLoopRunning.nil _ _⟩⟩
    · dsimp only [EchoInv]
      rw [hworld, List.nil_append, cutExit_of_exitAfter hea hnex]
      refine ⟨⟨hea, Or.inl ⟨events, Or.inr hexit, List.prefix_refl _⟩⟩,
        fun h => absurd h hnex⟩
  · intro root world inv root' r events hreq hens finals hworld _
    obtain ⟨hTrace, hRun⟩ := inv
    rw [contracts.2] at hreq hens
    obtain ⟨x, hx, pre⟩ := hreq
    obtain ⟨⟨_, out⟩, added, henc, hworld', post⟩ := hens x hx pre
    rw [hworld] at hworld'
    obtain rfl : events = added := List.append_cancel_left hworld'
    have hroot' : root' = Data.toVal out := by
      have hf := (Prod.mk.inj henc).2
      rw [finals, List.cons.injEq] at hf
      exact hf.1.symm
    by_cases hnw : NoExit world
    · obtain ⟨initEv, loopEv, port, d0, p0, rfl, hp1, hp2, hbound, hnoI, hnoL, hd0, hp0,
        rOld, hrOld, hloop⟩ := hRun hnw
      have hxOld : x = rOld := by
        have hveq : Data.toVal rOld = Data.toVal x := by
          rw [← hrOld]
          exact (List.cons.inj hx).1
        exact (Data.toVal_inj.mp hveq).symm
      rw [hxOld] at post
      obtain ⟨eRecv, hRecvN, hRecvB, hdOut, hpOut, hstep⟩ := post.2
      have hnoBefore : NoExit (initEv ++ loopEv) := noExit_append.mpr ⟨hnoI, hnoL⟩
      rcases hstep with ⟨hcnt, eExit, rfl, hex0⟩ | ⟨hcnt, eExit, rfl, hex1⟩ |
          ⟨h1, h1536, eSend, rfl, hSendN, hSendB⟩
      · have hpairEa : ExitAfter [eRecv, eExit] := pair_exitAfter (by simp [hRecvN])
        have hnoAll : ¬ NoExit (initEv ++ loopEv ++ [eRecv, eExit]) := fun h =>
          absurd hex0.1 (h eExit (by simp))
        refine ⟨?_, fun h => absurd (by simpa [hworld] using h) hnoAll⟩
        · dsimp only [EchoTraceOk]
          rw [hworld, List.append_assoc, cutExit_append_of_noExit hnoI,
            cutExit_append_of_noExit hnoL, cutExit_of_exitAfter hpairEa (fun h =>
              absurd hex0.1 (h eExit (by simp)))]
          have hclosed := EchoLoopClosed.exit hloop hRecvN hRecvB (Or.inl ⟨hcnt, hex0⟩)
          refine ⟨exitAfter_append_left hnoI (exitAfter_append_left hnoL hpairEa),
            Or.inr ⟨initEv, loopEv ++ [eRecv, eExit], port, d0, p0, by simp, hp1, hp2, hbound,
              hnoI, hd0, hp0, loopEv ++ [eRecv, eExit], List.prefix_refl _, Or.inr hclosed⟩⟩
      · have hpairEa : ExitAfter [eRecv, eExit] := pair_exitAfter (by simp [hRecvN])
        have hnoAll : ¬ NoExit (initEv ++ loopEv ++ [eRecv, eExit]) := fun h =>
          absurd hex1.1 (h eExit (by simp))
        refine ⟨?_, fun h => absurd (by simpa [hworld] using h) hnoAll⟩
        · dsimp only [EchoTraceOk]
          rw [hworld, List.append_assoc, cutExit_append_of_noExit hnoI,
            cutExit_append_of_noExit hnoL, cutExit_of_exitAfter hpairEa (fun h =>
              absurd hex1.1 (h eExit (by simp)))]
          have hclosed := EchoLoopClosed.exit hloop hRecvN hRecvB (Or.inr ⟨hcnt, hex1⟩)
          refine ⟨exitAfter_append_left hnoI (exitAfter_append_left hnoL hpairEa),
            Or.inr ⟨initEv, loopEv ++ [eRecv, eExit], port, d0, p0, by simp, hp1, hp2, hbound,
              hnoI, hd0, hp0, loopEv ++ [eRecv, eExit], List.prefix_refl _, Or.inr hclosed⟩⟩
      · have hrunning := EchoLoopRunning.snoc hloop hRecvN hRecvB hdOut hpOut h1 h1536 hSendN hSendB
        have hnoPair : NoExit [eRecv, eSend] := fun e he => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl <;> simp [hRecvN, hSendN]
        have hnoLoop' : NoExit (loopEv ++ [eRecv, eSend]) := noExit_append.mpr ⟨hnoL, hnoPair⟩
        have hnoAll : NoExit ((initEv ++ loopEv) ++ [eRecv, eSend]) :=
          noExit_append.mpr ⟨hnoBefore, hnoPair⟩
        dsimp only [EchoInv]
        refine ⟨?_, fun _ => ?_⟩
        · rw [hworld, cutExit_eq_of_noExit hnoAll]
          exact ⟨exitAfter_of_noExit hnoAll, Or.inr ⟨initEv, loopEv ++ [eRecv, eSend], port, d0,
            p0, by simp, hp1, hp2, hbound, hnoI, hd0, hp0, loopEv ++ [eRecv, eSend],
            List.prefix_refl _, Or.inl ⟨_, _, hrunning⟩⟩⟩
        · refine ⟨initEv, loopEv ++ [eRecv, eSend], port, d0, p0, ?_, hp1, hp2, hbound, hnoI,
            hnoLoop', hd0, hp0, out, hroot', hrunning⟩
          simpa [List.append_assoc] using hworld
    · have hc := cutExit_append_of_exited hnw (b := events)
      have hnoAll : ¬ NoExit (world ++ events) := fun h => hnw (noExit_append.mp h).1
      dsimp only [EchoInv]
      rw [hworld]
      exact ⟨hc ▸ hTrace, fun h => absurd h hnoAll⟩
  · exact
      { closed := fun _ _ hp hok => echoTraceOk_prefixClosed _ _ (cutExit_prefix hp) hok
        empty := echoTraceOk_nil
        implies := fun _ _ h => h.1 }

open Link Sim in
/-- Where the headline theorem holds of `udpEcho`, its sources meet their obligations and the
reactor contracts are those of `udpEchoInit` and `udpEchoStep`, every trace prefix of the
compiled program up to `exit` satisfies `EchoTraceOk`. -/
public theorem udpEcho_correct {toolchain : Toolchain} {meaning : Oracle → Core.Env}
    {specs : ProgramSpecs} {oracle : Oracle} {sourceStart : Reactor.State} {machine : Semantics}
    {start : machine.State} {stackPointer : machine.State → Nat} {stackTop : Nat}
    {stackBound stepBound : Option Nat}
    (holds : Headline.Holds (Reactor.semantics toolchain.exits (meaning oracle) udpEcho)
      machine sourceStart start stackPointer stackTop stackBound stepBound)
    (obligations : SourceObligations toolchain meaning udpEcho specs)
    (contracts : specs.contracts udpEcho.init = udpEchoInit.coreSpec.contract ∧
      specs.contracts udpEcho.step = udpEchoStep.coreSpec.contract)
    (starts : Reactor.start toolchain.width udpEcho = some sourceStart) :
    ∀ trace, machine.PrefixTraces start trace → EchoTraceOk (cutExit trace) :=
  holds.prefixTraces_of_invariant obligations
    (udpEcho_traceObligations toolchain specs contracts) (fun _ _ => trivial) starts

/-- Every trace satisfying `EchoTraceOk` that has passed a valid `InitBound` initialization is
accepted by `echoProtocol`. This is proof-only. -/
public theorem echoTraceOk_protocol {trace initEv loopEv : List Event} {port : Nat}
    (hok : EchoTraceOk trace) (heq : trace = initEv ++ loopEv) (hbound : InitBound initEv port) :
    echoProtocol.Accepts loopEv := by
  subst heq
  rcases hok.2 with ⟨full, hcomp, hp⟩ |
      ⟨init', loop', _, d0, p0, heq2, _, _, hbound', _, _, _, full, hlf, hfull⟩
  · rcases hcomp with ⟨pF, _, _, hboundF⟩ | hexitF
    · obtain ⟨rest, hrest⟩ := hp
      have heqFull : initEv ++ (loopEv ++ rest) = full ++ [] := by
        simpa [List.append_assoc] using hrest
      obtain ⟨_, htail⟩ := initBound_eq_prefix hbound hboundF heqFull
      have hnil : loopEv = [] := by cases loopEv with | nil => rfl | cons _ _ => cases htail
      subst hnil
      exact ⟨.waiting, rfl⟩
    · obtain ⟨_, o1, b1, rfl, _, _, _, _, hb1, _, hb1z⟩ := hbound
      obtain ⟨cmdF, preF, eExitF, rfl, hcF, hpreF⟩ := hexitF
      have hbMem : b1 ∈ cmdF ++ preF ++ [eExitF] := by
        obtain ⟨rest, hrest⟩ := hp
        rw [← hrest]; simp
      have hncF : ∀ e ∈ cmdF, e.call.name ≠ .syscall 49 := fun e he => by
        rcases hcF e he with ha | ha | ha <;> simp [ha]
      rcases List.mem_append.mp hbMem with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · exact absurd hb1 (hncF b1 h1)
        · rcases hpreF with ⟨rfl, _⟩ | ⟨eO, rfl, hoN, _⟩ |
              ⟨eO, eB, _, rfl, hoN, _, _, hbN, _, hbNz, _⟩
          · cases h2
          · rcases List.mem_singleton.mp h2 with rfl
            exact absurd hb1 (by simp [hoN])
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
            rcases h2 with rfl | rfl
            · exact absurd hb1 (by simp [hoN])
            · exact absurd hb1z hbNz
      · rcases List.mem_singleton.mp h3 with rfl
        rcases hpreF with ⟨_, he⟩ | ⟨_, _, _, _, he⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, he⟩ <;>
          exact absurd hb1 (by simp [he.1])
  · obtain ⟨_, rfl⟩ := initBound_eq_prefix hbound hbound' heq2
    rcases hfull with ⟨d2, p2, hrun⟩ | hcls
    · exact echoLoopRunning_prefix_accepts hrun hlf
    · exact echoLoopClosed_prefix_accepts hcls hlf

open Link Sim in
/-- Where the headline theorem holds of `udpEcho`, every execution suffix after successful
initialization is accepted by `echoProtocol`. -/
public theorem udpEcho_protocol {toolchain : Toolchain} {meaning : Oracle → Core.Env}
    {specs : ProgramSpecs} {oracle : Oracle} {sourceStart : Reactor.State} {machine : Semantics}
    {start : machine.State} {stackPointer : machine.State → Nat} {stackTop : Nat}
    {stackBound stepBound : Option Nat}
    (holds : Headline.Holds (Reactor.semantics toolchain.exits (meaning oracle) udpEcho)
      machine sourceStart start stackPointer stackTop stackBound stepBound)
    (obligations : SourceObligations toolchain meaning udpEcho specs)
    (contracts : specs.contracts udpEcho.init = udpEchoInit.coreSpec.contract ∧
      specs.contracts udpEcho.step = udpEchoStep.coreSpec.contract)
    (starts : Reactor.start toolchain.width udpEcho = some sourceStart)
    {trace initEv loopEv : List Event} {port : Nat}
    (hpre : machine.PrefixTraces start trace) (heq : cutExit trace = initEv ++ loopEv)
    (hbound : InitBound initEv port) :
    echoProtocol.Accepts loopEv :=
  echoTraceOk_protocol (udpEcho_correct holds obligations contracts starts trace hpre) heq hbound

end Millipede.Examples.UdpEcho

mp unit
