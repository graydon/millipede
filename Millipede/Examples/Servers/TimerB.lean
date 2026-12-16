module

public import Millipede.Examples.Servers.TimerA

/-!
# A timer queue: the reactor

The reactor's root holds the scheduler of `Millipede.Examples.Servers.TimerA`, a clock and a checksum of
the work it ran. Each step advances the clock by ten, moves the due timers to the ready queue,
then runs the ready work in order. Running work folds its connection and kind into the checksum,
and a retransmission arms a keepalive for the same connection thirty ticks later.

The program `timer` states that every piece of work names a valid connection, and
`timer_preserves` proves it from the contracts of `TimerA` alone, through the lemmas on lists that
`TimerA` proves. The program `timerRun` runs the same steps and exits with the checksum once the
clock reaches 100, so the test runs it to check the order in which the work ran.

Running the ready work is a loop over the ring's elements written as a counted loop that pops the
front until the ring is empty, with a bound the loop's counter cannot pass. The loop's invariant is
the scheduler's validity, and its proof is the same in each round, as it is for `expire`.
-/

set_option experimental.vcgen true

namespace Millipede.Examples.Timer

open Millipede.Lib

/-- The root of the reactor. This is data. -/
public structure Reactor where
  /-- the scheduler -/
  sched : Sched
  /-- the clock, in ticks -/
  now : UInt64
  /-- a checksum of the work run, in the order it ran -/
  sum : UInt64
  deriving Data

-- run one piece of work, and arm a keepalive after a retransmission
set_option mp.autoProve false in
mp def run (r : &mut Reactor) (w : &Work)
    ensures (r.sched.Valid → w.conn.toNat < maxConn → r'.sched.Valid) : Unit := do
  r.sum := r.sum *% 3 +% w.conn *% w.kind
  if w.kind == 1 then
    if r.now < 1000000 then
      let e : Keyed Work := ⟨r.now + 30, ⟨w.conn, 2⟩⟩
      let _ := arm (&mut r.sched) (&e)

mp prove run by
  intro r w
  vcgen [run, run.Pre, run.Post]
  all_goals simp only [run.Post, arm.Pre] at *
  -- a keepalive for the same connection keeps the scheduler valid
  case vc2 => exact fun hv hc => Sched.valid_arm hv hc ‹_›
  case vc4 | vc5 => exact fun hv _ => hv
  all_goals grind

-- the clock ten ticks later, which stops short of overflowing
mp def advance (now : UInt64) : UInt64 := if now < 1000000 then now + 10 else now

-- advance the clock and run the work that is due
set_option mp.autoProve false in
public mp def tick (r : &mut Reactor) ensures (r.sched.Valid → r'.sched.Valid) : Unit := do
  r.now := advance r.now
  expire (&mut r.sched) r.now
  for _ in 0...<16 do
    if Ring.len (&r.sched.ready) == 0 then break
    let w := Ring.popFront (&mut r.sched.ready)
    run (&mut r) (&w)

mp prove tick by
  intro root
  -- each round keeps the scheduler valid
  vcgen [tick, tick.Pre, tick.Post] invariants
    · fun _ _ (st : Option Empty × Reactor) => root.sched.Valid → st.2.sched.Valid
  all_goals simp only [tick.Post, expire.Pre, expire.Post, Ring.len.Pre, Ring.len.Post,
    Ring.popFront.Pre, Ring.popFront.Post, run.Pre, run.Post, advance.Pre, beq_iff_eq] at *
  -- moving the due timers keeps the scheduler valid
  case vc3 => obtain ⟨_, h⟩ := ‹∃ moved, _›; exact Sched.valid_expire ‹_› h
  case vc4 | vc6 => assumption
  -- running the front of the ready queue keeps it valid, and so does what the work arms
  case vc9 =>
    rename_i hinv _ _ ring hpop _ _ hrun _
    intro hv
    obtain ⟨hv', hc⟩ := Sched.valid_popFront (s' := ⟨ring, _⟩) (hinv hv) hpop rfl
    exact hrun hv' hc
  all_goals grind

-- set the clock to zero and arm four timers
set_option mp.autoProve false in
public mp def timerInit (r : &mut Reactor) ensures r'.sched.Valid : Unit := do
  clear (&mut r.sched)
  r.now := 0
  r.sum := 0
  let a : Keyed Work := ⟨25, ⟨3, 1⟩⟩
  let _ := arm (&mut r.sched) (&a)
  let b : Keyed Work := ⟨15, ⟨5, 2⟩⟩
  let _ := arm (&mut r.sched) (&b)
  let c : Keyed Work := ⟨40, ⟨7, 1⟩⟩
  let _ := arm (&mut r.sched) (&c)
  let d : Keyed Work := ⟨15, ⟨9, 2⟩⟩
  let _ := arm (&mut r.sched) (&d)

mp prove timerInit by
  intro r
  vcgen [timerInit, timerInit.Pre, timerInit.Post]
  all_goals simp only [timerInit.Post, clear.Pre, clear.Post, arm.Pre] at *
  -- the cleared scheduler is valid, and each timer armed names a valid connection
  case vc6 =>
    rename_i hc _ _ h1 _ _ h2 _ _ h3 _ _ h4
    have := Sched.valid_empty hc.1 hc.2
    exact Sched.valid_arm (Sched.valid_arm (Sched.valid_arm (Sched.valid_arm this (by decide) h1)
      (by decide) h2) (by decide) h3) (by decide) h4
  all_goals grind

mp program timer units [Millipede.Lib.Vec, Millipede.Lib.Ring, Millipede.Lib.SortedVec,
    Millipede.Examples.Servers.TimerA]
  (root : Reactor) init timerInit step tick invariant fun r => r.sched.Valid

/-- `timerInit` leaves a valid scheduler, by its contract. -/
theorem timer_establishes : timer.InitEstablishes := fun r r' h =>
  Triple.post_of_eq_some r' (timerInit.spec r) (timerInit.pre_of_isSome r) h

/-- Each step keeps the scheduler valid, by the contract of `tick`, which `TimerA`'s lemmas on lists
prove. -/
theorem timer_preserves : timer.StepPreserves := fun r r' inv h =>
  Triple.post_of_eq_some r' (tick.spec r) (tick.pre_of_isSome r) h inv

mp extern syscall 60 timerExit (status : UInt64) : UInt64

-- run a step, and exit with the checksum once the clock reaches 100
public mp def timerRunStep (r : &mut Reactor) ensures Trace.Always (Trace.Calls (.syscall 60)) events :
    Unit := do
  tick (&mut r)
  if 100 ≤ r.now then
    let _ := timerExit r.sum

mp program timerRun units [Millipede.Lib.Vec, Millipede.Lib.Ring, Millipede.Lib.SortedVec,
    Millipede.Examples.Servers.TimerA]
  (root : Reactor) init timerInit step timerRunStep invariant fun _ => True

end Millipede.Examples.Timer

mp unit
