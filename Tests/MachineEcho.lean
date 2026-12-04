module

public import Millipede.Top.Refine
public import Millipede.Top.Examples
public import Millipede.Top.BuildSound
meta import Millipede.Top.Refine
meta import Millipede.Top.Examples

@[expose] public section

/-!
# An echo server refines its machine

The program `echo` keeps a buffer of 16 bytes. Each step reads up to 16 bytes into it and writes
back as many bytes as the read's count says, or exits, with 0 at the end of the input and with 1
on an error, a count above 16. When a read delivers fewer bytes than its count, the bytes written
past them are what the buffer held before, so the abstract machine `echoMachine` keeps the buffer
too. Each step of the program is two steps of the machine, a read and then a write or the exit.

The refinement `echo_refines` comes from the theorem proved once, `Program.Simulation.refines`:
the root stands for the machine's waiting state with the same buffer, and the contract of the step
moves the machine through a read and a write back to that state. Under every oracle the trace is
then a prefix of the machine's whole trace (`echo_prefix`), and the bytes of a sound compiler
show only traces of the machine (`echo_behaviour`).

The program `badEcho` exits with 0 on an error. Its simulation fails at the machine's exit after
an error, which is `exit(1)` and not the program's `exit(0)`, and under an oracle whose first read
answers 17 its trace is not a trace of the machine (`badEcho_not_refines`).
-/

namespace Millipede.Tests.MachineEcho

open Millipede Millipede.Examples Millipede.Examples.RevChunks Std.WP

set_option experimental.vcgen true

/-- The root: a buffer of 16 bytes. -/
structure EBuf where
  bytes : Arr UInt8 16
deriving Data

mp def echoInit : EBuf := { bytes := Vector.replicate 16 0 }

/-! ## The machine -/

/-- The state of the abstract echo server: waiting to read into the buffer, owing a write of
`out`, or owing the exit with a status. -/
inductive EState where
  | ready (buf : List UInt8)
  | owe (buf out : List UInt8)
  | closing (code : UInt64)

/-- The call `exit(code)`. -/
def exitCall (code : UInt64) : Call := ⟨"exit", [code], [], []⟩

/-- The call the machine makes in each state, and whether it is final. -/
def echoNext : EState → Option (Call × Bool)
  | .ready _ => some (readCall, false)
  | .owe _ out => some (writeCall out, false)
  | .closing code => some (exitCall code, true)

/-- The state after the reply `r`. After a read the bytes delivered overwrite the first cells of
the buffer, and the machine owes the write of as many bytes as the count says, or the exit. -/
def echoAfter : EState → Reply → EState
  | .ready buf, r =>
    let b := fill buf ((fitOut [16] r.bytesOut).headD [])
    if r.result = 0 then .closing 0
    else if r.result ≤ 16 then .owe b (b.take r.result.toNat)
    else .closing 1
  | .owe buf _, _ => .ready buf
  | .closing code, _ => .closing code

/-- The echo server as an abstract machine, waiting with a buffer of zeros. -/
def echoMachine : AbsMachine :=
  AbsMachine.ofFn (.ready (List.replicate 16 0)) echoNext echoAfter

/-! ## The program -/

/-- One round of an echo server from the history `h` and the buffer `buf`: the history after it,
whether it exited, and the buffer. On an error it exits with the status `err`. -/
def round (err : UInt64) (oracle : Oracle) (h : List Event) (buf : List UInt8) :
    List Event × Bool × List UInt8 :=
  let r := oracle.answer h readCall
  let h' := h ++ [readCall.event r]
  let b := fill buf ((fitOut [16] r.bytesOut).headD [])
  if r.result = 0 then (h' ++ [exitEvent 0], true, b)
  else if r.result ≤ 16 then
    (h' ++ [(writeCall (b.take r.result.toNat)).event
      (oracle.answer h' (writeCall (b.take r.result.toNat)))], false, b)
  else (h' ++ [exitEvent err], true, b)

/-- The first `n` cells of a buffer, in the form the automatic proof of `echoStep`'s contract
needs. -/
@[simp] theorem vrange_zero (B : Vector UInt8 16) (n : Nat) : vrange B 0 n = B.toList.take n := by
  simp [vrange]

set_option maxRecDepth 8192 in
/-- One step: read up to 16 bytes into the buffer, then write as many as the count says, or exit
with 0 at the end of the input and with 1 on an error. -/
mp def echoStep (r : &mut EBuf)
    ensures history ++ events = (round 1 oracle history r.bytes.toList).1 ∧
      exited = (round 1 oracle history r.bytes.toList).2.1 ∧
      (exited = false → r'.bytes.toList = (round 1 oracle history r.bytes.toList).2.2)
    : Unit := do
  let n := sysReadInto 0 (&mut r.bytes[0...<16])
  if n == 0 then
    let _x := sysExit 0
    ()
  else if n <= 16 then
    let _w := sysWriteS 1 (&r.bytes[0...<n.toUsize])
    ()
  else
    let _x := sysExit 1
    ()

set_option maxRecDepth 8192 in
mp program echo (root : EBuf) init echoInit step echoStep

set_option maxRecDepth 8192 in
/-- `echoStep` with the wrong status on an error: it exits with 0. -/
mp def badStep (r : &mut EBuf)
    ensures history ++ events = (round 0 oracle history r.bytes.toList).1 ∧
      exited = (round 0 oracle history r.bytes.toList).2.1 ∧
      (exited = false → r'.bytes.toList = (round 0 oracle history r.bytes.toList).2.2)
    : Unit := do
  let n := sysReadInto 0 (&mut r.bytes[0...<16])
  if n == 0 then
    let _x := sysExit 0
    ()
  else if n <= 16 then
    let _w := sysWriteS 1 (&r.bytes[0...<n.toUsize])
    ()
  else
    let _x := sysExit 0
    ()

set_option maxRecDepth 8192 in
mp program badEcho (root : EBuf) init echoInit step badStep

/-! ## The refinement -/

/-- A round, step by step on the machine: from the waiting state with the round's buffer the
machine reads, then writes back to the waiting state or exits. The machine's status after an error
is 1, so the round must have `err = 1`. -/
theorem round_moves (err : UInt64) (herr : err = 1) (oracle : Oracle) (h evs : List Event) (e : Bool)
    (buf buf' : List UInt8) (he : h ++ evs = (round err oracle h buf).1)
    (hx : e = (round err oracle h buf).2.1) (hb : e = false → buf' = (round err oracle h buf).2.2) :
    0 < evs.length ∧ evs.length ≤ 2 ∧
      echoMachine.Moves oracle h (.ready buf) evs e (fun symTab => symTab = .ready buf') := by
  simp only [round] at he hx hb
  generalize ha : oracle.answer h readCall = a at he hx hb
  generalize hb' : fill buf ((fitOut [16] a.bytesOut).headD []) = b at he hx hb
  -- a read and then the exit with `code`, which the machine makes after the reply `a`
  have hstop : ∀ code, a.result = 0 ∧ code = 0 ∨ a.result ≠ 0 ∧ ¬ a.result ≤ 16 ∧ code = 1 →
      h ++ evs = h ++ [readCall.event a] ++ [exitEvent code] → e = true →
      0 < evs.length ∧ evs.length ≤ 2 ∧
        echoMachine.Moves oracle h (.ready buf) evs e (fun symTab => symTab = .ready buf') := by
    intro code hcode he hx
    simp only [List.append_assoc, List.append_cancel_left_eq] at he
    subst he hx
    have hc : echoMachine.call (.ready buf) readCall a (.closing code) :=
      ⟨rfl, by rcases hcode with ⟨h0, rfl⟩ | ⟨h0, h16, rfl⟩ <;> simp [echoAfter, *]⟩
    exact ⟨by simp, by simp, [(readCall, a)], _, .cons hc (.nil _), ⟨ha.symm, trivial⟩,
      fun h => (nomatch h), fun _ => ⟨exitCall code, rfl, rfl⟩⟩
  by_cases h0 : a.result = 0
  · simp only [h0, ↓reduceIte] at he hx
    exact hstop 0 (.inl ⟨h0, rfl⟩) he hx
  by_cases h16 : a.result ≤ 16
  · simp only [h0, h16, ↓reduceIte, List.append_assoc, List.append_cancel_left_eq] at he hx hb
    subst he hx
    have hc : echoMachine.call (.ready buf) readCall a (.owe b (b.take a.result.toNat)) :=
      ⟨rfl, by subst hb'; simp [echoAfter, h0, h16]⟩
    have hc' : echoMachine.call (.owe b (b.take a.result.toNat)) (writeCall (b.take a.result.toNat))
        (oracle.answer (h ++ [readCall.event a]) (writeCall (b.take a.result.toNat))) (.ready b) :=
      ⟨rfl, rfl⟩
    exact ⟨by simp, by simp, _, _, .cons hc (.cons hc' (.nil _)), ⟨ha.symm, rfl, trivial⟩,
      fun _ => ⟨rfl, by rw [hb rfl]⟩, fun h => (nomatch h)⟩
  · simp only [h0, h16, ↓reduceIte] at he hx
    exact hstop err (.inr ⟨h0, h16, herr⟩) he hx

/-- The echo server simulates `echoMachine`: the root stands for the waiting state with the same
buffer, and each step makes a read and then a write or the exit. -/
def echoSim : echo.Simulation echoMachine echo.initRel echo.stepRel where
  R r symTab := symTab = .ready (r : EBuf).bytes.toList
  pace0 := 0
  pace := 2
  init oracle r evs e hi := by
    obtain ⟨rfl, rfl, rfl⟩ := hi
    exact ⟨Nat.le_refl _, [], _, .nil _, trivial, fun _ => ⟨rfl, rfl⟩, fun h => (nomatch h)⟩
  step oracle r symTab h evs e r' hR hE := by
    obtain ⟨he, hx, hb⟩ := hE
    subst hR
    exact round_moves 1 rfl oracle h evs e _ _ he hx hb

/-- The echo server refines `echoMachine`, by the theorem proved once. -/
theorem echo_refines : echo.Refines echoMachine := echoSim.refines echo.reach

/-- Under every oracle the trace of `echo` is a prefix of the machine's whole trace, whenever the
machine has one, and has at most two events per step. -/
theorem echo_prefix (oracle : Oracle) (n : Nat) {T : List Event} (hT : echoMachine.Complete oracle T) :
    echo.events oracle n <+: T ∧ (echo.events oracle n).length ≤ 2 * n :=
  ⟨(AbsMachine.ofFn_det _ _ _).prefix (echo_refines oracle n).1 hT,
    by simpa [echoSim] using echoSim.events_length_le echo.reach oracle n⟩

/-- The bytes of `echo` built as one module by `Mod.buildOne` load, and for every oracle the
machine never gets stuck, every trace it shows is a trace of `echoMachine`, and for every `n` it
shows `n` events or a whole trace of `echoMachine`. -/
theorem echo_behaviour {b : ByteArray} (hb : Mod.buildOne {} echo x64Linux = .ok b) :
    ∃ s₀, x64Linux.fmt.load b.data.toList = some s₀ ∧
      ∀ oracle : Oracle, let m := Machine.run x64Linux s₀ oracle
        m.NeverStuck ∧ (∀ k, echoMachine.Accepts oracle (m.trace k)) ∧
        ∀ n, ∃ k, n ≤ (m.trace k).length ∨ echoMachine.Complete oracle (m.trace k) :=
  (Mod.buildOne_sound_lib echo.compLib hb echo.safe).refines echo_refines

/-! ## A program that does not refine the machine

The simulation of `echoMachine` by `badEcho`, with the relation of `echoSim`, fails at the one
goal where the two differ, the status of the exit after an error. -/

/--
error: Tactic `decide` proved that the proposition
  0 = 1
is false
-/
#guard_msgs in
example : badEcho.Simulation echoMachine badEcho.initRel badEcho.stepRel where
  R r symTab := symTab = .ready (r : EBuf).bytes.toList
  pace0 := 0
  pace := 2
  init oracle r evs e hi := by
    obtain ⟨rfl, rfl, rfl⟩ := hi
    exact ⟨Nat.le_refl _, [], _, .nil _, trivial, fun _ => ⟨rfl, rfl⟩, fun h => (nomatch h)⟩
  step oracle r symTab h evs e r' hR hE := by
    obtain ⟨he, hx, hb⟩ := hE
    subst hR
    exact round_moves 0 (by decide) oracle h evs e _ _ he hx hb

/-- The oracle that answers every call with the count 17 and no bytes, an error for a read of at
most 16 bytes. -/
def ans17 : Oracle := ⟨fun _ _ => ⟨17, [], 0⟩⟩

/-- What the contracts of `badEcho` allow under `ans17` before any step and after one step. -/
theorem badEcho_reach (n : Nat) (s : RunState badEcho.State)
    (h : badEcho.Reach (badEcho.initRel ans17) (badEcho.stepRel ans17) n s) :
    (n = 0 → s.world = ⟨[], false⟩) ∧ (n = 1 → s.world = ⟨[readCall.event ⟨17, [], 0⟩, exitEvent 0], true⟩) := by
  induction h with
  | init r evs e hi => obtain ⟨-, rfl, rfl⟩ := hi; exact ⟨fun _ => rfl, fun h => nomatch h⟩
  | step n r r' h evs e _ hE ih =>
    refine ⟨fun h => (nomatch h), fun hn => ?_⟩
    obtain rfl : n = 0 := by omega
    cases ih.1 rfl
    obtain ⟨he, hx, -⟩ := hE
    simp_all [round, ans17]
  | halted n r r' w _ hw ih =>
    refine ⟨fun h => (nomatch h), fun hn => ?_⟩
    obtain rfl : n = 0 := by omega
    have := ih.1 rfl; simp only at this; simp [this] at hw

/-- Under `ans17`, `badEcho` reads and exits with 0 in its first step. -/
theorem badEcho_trace :
    badEcho.events ans17 1 = [readCall.event ⟨17, [], 0⟩, exitEvent 0] ∧ badEcho.halted ans17 1 := by
  obtain ⟨r, hr⟩ := badEcho.events_reach ans17 1
  have := (badEcho_reach 1 _ hr).2 rfl
  simp only [World.mk.injEq] at this
  exact ⟨this.1, this.2⟩

/-- `badEcho` does not refine `echoMachine`: under `ans17` the machine exits with 1. -/
theorem badEcho_not_refines : ¬ badEcho.Refines echoMachine := by
  intro h
  obtain ⟨he, hx⟩ := badEcho_trace
  have hc := (h ans17 1).2.1 hx
  rw [he] at hc
  have hm : echoMachine.Complete ans17 [readCall.event ⟨17, [], 0⟩, exitEvent 1] :=
    ⟨[(readCall, ⟨17, [], 0⟩)], .closing 1, exitCall 1, .cons ⟨rfl, rfl⟩ (.nil _), ⟨rfl, trivial⟩,
      rfl, rfl⟩
  have := (AbsMachine.ofFn_det _ _ _).complete_eq hc hm
  simp [exitEvent] at this

end Millipede.Tests.MachineEcho
