module

public import Millipede.Examples.Servers.ConnA

/-!
# A connection table: the server

The root of a small server holds its configuration, which `serverInit` sets and nothing changes
afterwards, a monotone counter that gives each accepted connection its identifier, and a table of
eight connections. Each step reads four segments from the world and moves the connections they
name, answering each opening segment through the world, with a work budget for the step that only
falls as the bytes of data segments are charged to it.

The functions of `Millipede.Examples.Servers.ConnA` are seen here through their declarations alone, whose
`keeps` say that a connection's state moved only along its diagram and that the budget was only
spent. `handle` calls the world, so its relation reaches `serverStep` through its postcondition,
and `mp def` proves `serverStep.keeps`, which relates the root before a step to the root after it
whatever the world answered. `mp program` publishes it as `server.StepKeeps`. The theorems at the
end of the file read three facts from it alone across any number of steps of a run: a closed
connection stays closed, an identifier handed out before a step is below the counter after it, so
it is never handed out again, and the configuration never changes, which proves the program's
trace invariant without unfolding `serverStep`.
-/

set_option experimental.vcgen true

namespace Millipede.Examples.Conn

open Millipede

/-- The configuration of the server, which `serverInit` sets. This is data. -/
public structure Config where
  /-- the number of slots of the table in use -/
  slots : UInt64
  /-- the units of work a step may spend on data -/
  work : UInt64
  deriving Data

/-- The root of the server. This is data. -/
public structure Server where
  /-- the configuration, frozen after `serverInit` -/
  cfg : Config
  /-- the identifier of the next connection, which only rises -/
  nextId : Mono
  /-- the connections, by slot -/
  conns : Arr Conn 8
  deriving Data

mp guard Server frozen [cfg]

-- set the configuration and announce the server to the world
public mp def serverInit (r : &mut Server) ensures r'.cfg.work = 64 : Unit := do
  r.cfg := ⟨8, 64⟩
  Mono.raise (&mut r.nextId) 1
  let _ := send 0 0

-- read four segments and apply each to the connection it names
public mp def serverStep (r : &mut Server) : Unit := do
  let mut budget : Budget := ⟨r.cfg.work⟩
  for _ in 0...<4 do
    let seg := recvSeg 0
    let kind := seg % 256
    let slot := (seg / 256) % 256
    if slot < 8 then
      if r.nextId.val < 1000000000 then
        let mut got : UInt64 := 0
        if kind == 5 then
          got := drain (&mut budget) (seg / 65536)
        let k := slot.toUsize
        let took := handle (&mut r.conns[k]) kind r.nextId.val got
        if took then
          Mono.incr (&mut r.nextId)

mp program server (root : Server) init serverInit step serverStep
  trace (fun r _ => r.cfg.work = 64) invariant fun _ => True

/-- The runs of the server's steps at the context `ctx`, from roots that the step's relation
covers. -/
public abbrev ServerRuns (ctx : Core.Ctx) : Server × World → Server × World → Prop :=
  Runs (serverStep ctx) (Guard.Ready serverStep.sig serverStep.Pre ctx.width)

/-- A connection that has closed is closed at every later step, whatever the world answers. -/
theorem closed_stays {ctx : Core.Ctx} (meets : ctx.env.Meets ctx.width serverStep.specs)
    {a b : Server × World} (i : Nat) (hi : i < 8) (h : ServerRuns ctx a b)
    (closed : a.1.conns[i].state = .closed) : b.1.conns[i].state = .closed := by
  refine Runs.recall (P := fun r => r.conns[i].state = .closed) (server.step_keeps ctx meets)
    (fun x y rel hx => ?_) h closed
  simp only [Server.guarded_rel, Guarded.rel_arr, Conn.guarded_rel, ConnState.guarded_rel] at rel
  exact ConnState.closed_stays (hx ▸ rel.2.2 i hi)

/-- An identifier below the counter at one step is below it at every later step, so the counter
never hands it out again. -/
theorem id_fresh {ctx : Core.Ctx} (meets : ctx.env.Meets ctx.width serverStep.specs)
    {a b : Server × World} (id : Nat) (h : ServerRuns ctx a b)
    (taken : id < a.1.nextId.val.toNat) : id < b.1.nextId.val.toNat := by
  refine Runs.recall (P := fun r => id < r.nextId.val.toNat) (server.step_keeps ctx meets)
    (fun x y rel hx => ?_) h taken
  simp only [Server.guarded_rel, Mono.guarded_rel] at rel
  omega

/-- The configuration is the same at every later step. -/
theorem config_frozen {ctx : Core.Ctx} (meets : ctx.env.Meets ctx.width serverStep.specs)
    {a b : Server × World} (h : ServerRuns ctx a b) : b.1.cfg = a.1.cfg :=
  ((h.rel (server.step_keeps ctx meets)).1).symm

/-- The program's trace invariant holds: `serverInit` sets the configuration, and each step keeps
it, read from the relation in `serverStep`'s postcondition alone. -/
theorem server_traceObligations : server.TraceObligations where
  establishes _ _ _ _ _ _ post := post
  preserves _ _ _ _ _ inv _ _ post := by
    simp only [serverStep.Post, Server.guarded_rel] at post
    simp only [server.TraceInvariant] at inv ⊢
    rw [← post.2.1]
    exact inv
  enables _ _ _ := trivial

end Millipede.Examples.Conn

mp unit
