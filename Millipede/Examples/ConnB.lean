module

public import Millipede.Examples.ConnA

/-!
# A connection table: the server

The root of a small server holds its configuration, which `serverInit` sets and nothing changes
afterwards, a monotone counter that gives each accepted connection its identifier, a table of eight
connections and an inbox of four segments. Each step reads the inbox and moves the connections the
segments name, with a work budget for the step that only falls as the bytes of data segments are
charged to it.

The functions of `Millipede.Examples.ConnA` are seen here through their declarations alone, whose
`keeps` say that a connection's state moved only along its diagram and that the budget was only
spent. So `serverStep.keeps`, which `mp def` proves without an invariant, relates the root before a
step to the root after it, and `mp program` publishes it as `server.StepKeeps`. The theorems at the
end of the file read three cross-step facts from it alone: a closed connection stays closed, an
identifier handed out before a step is below the counter after it, so it is never handed out again,
and the configuration never changes, which proves the program's invariant without unfolding
`serverStep`.
-/

set_option experimental.vcgen true

@[expose] public section

namespace Millipede.Examples.Conn

open Millipede

/-- The configuration of the server, which `serverInit` sets. This is data. -/
structure Config where
  /-- the number of slots of the table in use -/
  slots : UInt64
  /-- the units of work a step may spend on data -/
  work : UInt64
  deriving Data

/-- The root of the server. This is data. -/
structure Server where
  /-- the configuration, frozen after `serverInit` -/
  cfg : Config
  /-- the identifier of the next connection, which only rises -/
  nextId : Mono
  /-- the connections, by slot -/
  conns : Arr Conn 8
  /-- the segments of this step -/
  inbox : Arr Segment 4
  deriving Data

mp guard Server frozen [cfg]

mp def serverInit (r : &mut Server) ensures r'.cfg.work = 64 : Unit := do
  r.cfg := ⟨8, 64⟩
  Mono.raise (&mut r.nextId) 1

mp def serverStep (r : &mut Server) : Unit := do
  let mut budget : Budget := ⟨r.cfg.work⟩
  for i in 0...<4 do
    let seg := r.inbox[i]
    if seg.slot < 8 then
      if r.nextId.val < 1000000000 then
        let mut got : UInt64 := 0
        if seg.kind == 5 then
          got := drain (&mut budget) seg.len
        let k := seg.slot.toUsize
        let took := handle (&mut r.conns[k]) seg.kind r.nextId.val got
        if took then
          Mono.incr (&mut r.nextId)
    r.inbox[i].kind := 0

mp program server (root : Server) init serverInit step serverStep
  invariant fun r => r.cfg.work = 64

/-- A connection that has closed is closed at every later step. -/
theorem closed_stays {a b : Server} (i : Nat) (hi : i < 8) (h : Steps serverStep a b)
    (closed : a.conns[i].state = .closed) : b.conns[i].state = .closed := by
  refine Steps.recall (P := fun r => r.conns[i].state = .closed) server.step_keeps
    (fun x y rel hx => ?_) h closed
  simp only [Server.guarded_rel, Guarded.rel_arr, Conn.guarded_rel, ConnState.guarded_rel] at rel
  exact ConnState.closed_stays (hx ▸ rel.2.2 i hi)

/-- An identifier below the counter at one step is below it at every later step, so the counter
never hands it out again. -/
theorem id_fresh {a b : Server} (id : Nat) (h : Steps serverStep a b)
    (taken : id < a.nextId.val.toNat) : id < b.nextId.val.toNat := by
  refine Steps.recall (P := fun r => id < r.nextId.val.toNat) server.step_keeps
    (fun x y rel hx => ?_) h taken
  simp only [Server.guarded_rel, Mono.guarded_rel] at rel
  omega

/-- The configuration is the same at every later step. -/
theorem config_frozen {a b : Server} (h : Steps serverStep a b) : b.cfg = a.cfg :=
  ((h.rel server.step_keeps).1).symm

/-- The program's invariant holds after each step, read from the relation alone. -/
theorem server_preserves : server.StepPreserves := by
  intro r r' inv step
  have rel := server.step_keeps r r' step
  simp only [server.Invariant, Server.guarded_rel] at *
  rw [← rel.1]
  exact inv

end Millipede.Examples.Conn

mp unit
