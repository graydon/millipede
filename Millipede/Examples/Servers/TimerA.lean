module

public import Millipede.Lib.Ring
public import Millipede.Lib.SortedVec

/-!
# A timer queue: the scheduler

An event loop keeps two queues of work. Work that is ready to run waits in a `Ring` in the order it
became ready, and work that waits for a deadline is held in a `SortedVec` keyed by the deadline,
so the next timer to fire is always first. `arm` sets a timer, `expire` moves every timer whose
deadline has passed to the ready queue in deadline order, and `Millipede.Examples.Servers.TimerB` runs
them from a reactor's step.

Each contract states what happens to the two lists. `expire` says that the timers it took are a
prefix of the timer list, that they were appended to the ready list in that order, and that each
was due. `Sched.Valid` says that every piece of work names a connection below `maxConn`, and the
lemmas at the end show that each operation keeps it, by reasoning about list membership alone.
-/

set_option experimental.vcgen true

namespace Millipede.Examples.Timer

open Millipede.Lib

/-- The number of connections the server holds, so a valid connection is below it. -/
@[expose] public def maxConn : Nat := 64

/-- A piece of work for a connection. This is data, two words. -/
public structure Work where
  /-- the connection the work is for -/
  conn : UInt64
  /-- what to do: 1 to retransmit, 2 to send a keepalive -/
  kind : UInt64
  deriving Data

/-- The scheduler's queues. This is data. -/
public structure Sched where
  /-- the work ready to run, oldest first -/
  ready : Ring Work 16
  /-- the timers, earliest deadline first -/
  timers : SortedVec Work 32
  deriving Data

/-- Every piece of work, ready or waiting, names a connection the server holds. -/
@[expose] public def Sched.Valid (s : Sched) : Prop :=
  (∀ w ∈ s.ready.toList, w.conn.toNat < maxConn) ∧
    ∀ e ∈ s.timers.toList, e.val.conn.toNat < maxConn

-- empty both queues
public mp def clear (s : &mut Sched) ensures s'.ready.toList = [] ∧ s'.timers.toList = [] : Unit := do
  Ring.clear (&mut s.ready)
  SortedVec.clear (&mut s.timers)

-- set the timer `e`, unless every timer is in use
public mp def arm (s : &mut Sched) (e : &(Keyed Work))
    ensures (result = true → s'.timers.toList =
        s.timers.toList.insertIdx (Keyed.rank s.timers.toList e.key.toNat) e) ∧
      (result = false → s'.timers = s.timers) ∧ s'.ready = s.ready : Bool := do
  if SortedVec.len (&s.timers) < 32 then
    SortedVec.insert (&mut s.timers) (&e)
    return true
  return false

/-- What `expire` leaves after moving the due timers `moved` from the front of the timer list to the
back of the ready list. -/
@[expose] public def Expired (s s' : Sched) (now : Nat) (moved : List (Keyed Work)) : Prop :=
  s.timers.toList = moved ++ s'.timers.toList ∧
    s'.ready.toList = s.ready.toList ++ moved.map (·.val) ∧ ∀ e ∈ moved, e.key.toNat ≤ now

-- move each timer whose deadline is at most `now` to the ready queue, while it has room
set_option mp.autoProve false in
public mp def expire (s : &mut Sched) (now : UInt64) ensures ∃ moved, Expired s s' now moved :
    Unit := do
  for _ in 0...<32 do
    if SortedVec.len (&s.timers) == 0 then break
    if Ring.len (&s.ready) == 16 then break
    let first := SortedVec.get (&s.timers) 0
    if now < first.key then break
    let due := SortedVec.popFirst (&mut s.timers)
    Ring.pushBack (&mut s.ready) (&due.val)

mp prove expire by
  intro s now
  -- the timers moved so far are a prefix of the timer list, appended to the ready list
  vcgen [expire, expire.Pre, expire.Post] invariants
    · fun _ _ (st : Option Empty × Sched) => ∃ moved, Expired s st.2 now.toNat moved
  all_goals simp only [expire.Post, SortedVec.len.Pre, SortedVec.len.Post, Ring.len.Pre,
    Ring.len.Post, SortedVec.get.Pre, SortedVec.get.Post, SortedVec.popFirst.Pre,
    SortedVec.popFirst.Post, Ring.pushBack.Pre, Ring.pushBack.Post, beq_iff_eq,
    decide_eq_true_eq, UInt64.lt_iff_toNat_lt] at *
  case vc1 => exact ⟨[], by simp [Expired]⟩
  -- a break leaves the moved timers as they are
  case vc2 | vc4 | vc6 | vc8 => exact ‹∃ moved, _›
  case vc7 | vc9 => grind
  -- a due timer taken from the front of the list joins the moved ones
  case vc11 =>
    rename_i e _ _ _ _ _ _ _ _
    obtain ⟨moved, ht, hr, hdue⟩ := ‹∃ moved, Expired _ _ _ moved›
    refine ⟨moved ++ [e], ?_⟩
    simp only [Expired]
    refine ⟨?_, ?_, ?_⟩ <;> grind
  all_goals grind

/-- An empty scheduler is valid. -/
public theorem Sched.valid_empty {s : Sched} (hr : s.ready.toList = []) (ht : s.timers.toList = []) :
    s.Valid := by
  simp [Sched.Valid, hr, ht]

/-- Setting a timer for a valid connection keeps the scheduler valid. -/
public theorem Sched.valid_arm {s s' : Sched} {e : Keyed Work} {ok : Bool} (hv : s.Valid)
    (he : e.val.conn.toNat < maxConn) (h : arm.Post s e ok s') : s'.Valid := by
  obtain ⟨htrue, hfalse, hready⟩ := h
  refine ⟨by rw [hready]; exact hv.1, fun x hx => ?_⟩
  cases ok
  · rw [hfalse rfl] at hx; exact hv.2 x hx
  · rw [htrue rfl, List.mem_insertIdx (Keyed.rank_le _ _)] at hx
    rcases hx with rfl | hx
    · exact he
    · exact hv.2 x hx

/-- Moving due timers to the ready queue keeps the scheduler valid. -/
public theorem Sched.valid_expire {s s' : Sched} {now : Nat} {moved : List (Keyed Work)}
    (hv : s.Valid) (h : Expired s s' now moved) : s'.Valid := by
  obtain ⟨ht, hr, -⟩ := h
  obtain ⟨hvr, hvt⟩ := hv
  rw [ht] at hvt
  refine ⟨fun w hw => ?_, fun e he => hvt e (by simp [he])⟩
  rw [hr, List.mem_append, List.mem_map] at hw
  rcases hw with hw | ⟨e, he, rfl⟩
  · exact hvr w hw
  · exact hvt e (by simp [he])

/-- Taking the front of the ready queue keeps the scheduler valid, and the work taken names a
valid connection. -/
public theorem Sched.valid_popFront {s s' : Sched} {w : Work} (hv : s.Valid)
    (hr : s.ready.toList = w :: s'.ready.toList) (ht : s'.timers = s.timers) :
    s'.Valid ∧ w.conn.toNat < maxConn := by
  obtain ⟨hvr, hvt⟩ := hv
  rw [hr] at hvr
  exact ⟨⟨fun x hx => hvr x (by simp [hx]), ht ▸ hvt⟩, hvr w (by simp)⟩

end Millipede.Examples.Timer

mp unit
