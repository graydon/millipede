module

public import Millipede.Meta.Trace

/-!
# Two-party protocols

A two-party protocol is one monitor, the global protocol, over the messages that pass between a
server and a client. Each party's own protocol is derived from it. A port reads each event of a
party as the letters the event sends or receives, and `Monitor.project` pulls the global monitor
back along the port, reading a send of the server or a receipt of the client as a message to the
client, and the other two as a message to the server. When the two parties reach the world
through the same externs, one port serves both, so their protocols cannot drift apart.

A letter that ends a stream, such as the close of a party's output, may come from either party in
the same state, because either may hang up. The theorems of this module therefore set such letters
apart with a predicate `data`, and speak of the conversation's data letters. `EndsFinal` says that
the global monitor accepts no data after an end, so the data of a view it accepts is accepted too.

`coupled` says what conformance of both parties gives. Each party's trace shows its own view of
the conversation, the messages it sent and received in its order. When the global monitor lets one
party speak in each state, `OneSpeaker`, and the channel delivers each direction in order, so that
what one party received is a prefix of what the other sent, `InOrder`, then one view is a prefix
of the other, by `comparable`. The longer view holds every message either party sent, so it merges
the two, and the global monitor accepts it. `project_coupled` states this of the traces of two
parties that conform to their projections.
-/

namespace Millipede.Trace

@[expose] public section

/-- The direction of a message between the two parties. This is proof-only data. -/
inductive Dir where
  /-- from the client to the server -/
  | toServer
  /-- from the server to the client -/
  | toClient
  deriving DecidableEq

/-- A message between the two parties: its direction and the letter it carries. This is
proof-only data. -/
structure Msg (α : Type) where
  /-- which way the message goes -/
  dir : Dir
  /-- the letter the message carries -/
  payload : α
  deriving DecidableEq

end

/-- What an event of one party does with a letter: sends it to the other party or receives it from
it. This is proof-only data. -/
public inductive Port (α : Type) where
  /-- the party sends the letter -/
  | send (letter : α)
  /-- the party receives the letter -/
  | recv (letter : α)

/-- The two parties of a protocol. This is proof-only data. -/
public inductive Role where
  /-- the party that answers requests -/
  | server
  /-- the party that makes them -/
  | client

/-- The message that a send or a receipt of `role` is: the server sends to the client and receives
from it, and the client the other way round. -/
@[expose]
public def Role.msg {α : Type} : Role → Port α → Msg α
  | .server, .send letter => ⟨.toClient, letter⟩
  | .server, .recv letter => ⟨.toServer, letter⟩
  | .client, .send letter => ⟨.toServer, letter⟩
  | .client, .recv letter => ⟨.toClient, letter⟩

@[expose] public section

/-- A letter of a byte stream: a byte, the end of the input a party reads, or the close of the
output it writes. A party sees the end of its input wherever its peer closes or fails, so a
protocol accepts `eof` wherever the party reads, and says by `close` where a party may hang up. -/
inductive Chunk where
  /-- one byte, below 256 -/
  | byte (value : Nat)
  /-- the end of the input -/
  | eof
  /-- the close of the output -/
  | close
  deriving DecidableEq

end

/-- The letter is a byte rather than an end of the stream. -/
@[expose]
public def Chunk.isByte : Chunk → Bool
  | .byte _ => true
  | _ => false

/-- The messages of a view that go the way `dir` says. -/
@[expose]
public def along {α : Type} (dir : Dir) (view : List (Msg α)) : List (Msg α) :=
  view.filter (·.dir == dir)

/-- The channel delivers each direction in order: the messages to the server in the server's view,
which it received, are a prefix of those in the client's view, which it sent, and the messages to
the client in the client's view are a prefix of those in the server's view. This is proof-only. -/
public structure InOrder {α : Type} (server client : List (Msg α)) : Prop where
  /-- the server received a prefix of what the client sent -/
  toServer : along .toServer server <+: along .toServer client
  /-- the client received a prefix of what the server sent -/
  toClient : along .toClient client <+: along .toClient server

/-- The transcript `merged` holds what each party sent: its messages to the client are those of the
server's view, and its messages to the server those of the client's. This is proof-only. -/
public structure Merges {α : Type} (merged server client : List (Msg α)) : Prop where
  /-- the messages to the client are the server's sends -/
  toClient : along .toClient merged = along .toClient server
  /-- the messages to the server are the client's sends -/
  toServer : along .toServer merged = along .toServer client

/-- Pushing a map of options into the branches of an `if`, which `monitor_step` does to the letters
of a port. -/
public theorem option_map_ite {α β : Type} {c : Prop} [Decidable c] (f : α → β) (a b : Option α) :
    (if c then a else b).map f = if c then a.map f else b.map f := by split <;> rfl

/-- Pushing a bind of options into the branches of an `if`. -/
public theorem option_bind_ite {α β : Type} {c : Prop} [Decidable c] (a b : Option α)
    (f : α → Option β) : (if c then a else b).bind f = if c then a.bind f else b.bind f := by
  split <;> rfl

/-- Two views that differ only after a common first message deliver in order when the rest do. -/
theorem InOrder.tail {α : Type} {m : Msg α} {server client : List (Msg α)}
    (h : InOrder (m :: server) (m :: client)) : InOrder server client := by
  constructor
  · have h := h.toServer
    simp only [along, List.filter_cons] at h
    split at h
    · exact (List.prefix_cons_inj m).mp h
    · exact h
  · have h := h.toClient
    simp only [along, List.filter_cons] at h
    split at h
    · exact (List.prefix_cons_inj m).mp h
    · exact h

namespace Monitor

-- the states of the global monitor
variable {σ : Type}
-- the letters messages carry
variable {α : Type}

/-- The protocol of `role`: the global monitor read through `port`, which gives the sends and
receipts each event of a party stands for, or `none` for an event that is no part of the
protocol. -/
@[expose]
public def project (global : Monitor σ (Msg α)) (port : Event → Option (List (Port α)))
    (role : Role) : Monitor σ :=
  global.comap fun e => (port e).map (List.map role.msg)

/-- The conversation as the trace `t` of `role` shows it: the messages its events stand for, in its
order. -/
@[expose]
public def view (port : Event → Option (List (Port α))) (role : Role) (t : List Event) :
    List (Msg α) :=
  (t.filterMap fun e => (port e).map (List.map role.msg)).flatten

/-- In each state the global monitor lets one party speak: two data letters it accepts in one
state go the same way. -/
@[expose]
public def OneSpeaker (global : Monitor σ (Msg α)) (data : α → Bool) : Prop :=
  ∀ state (a b : Msg α) (next next' : σ),
    data a.payload →
      data b.payload →
      global.step state a = some next → global.step state b = some next' → a.dir = b.dir

/-- After a letter that is not data the global monitor accepts no data: such a letter leads to a
state where `ended` holds, and from such a state every letter the monitor accepts leads to another
and is not data. This is proof-only. -/
public structure EndsFinal (global : Monitor σ (Msg α)) (data : α → Bool) (ended : σ → Prop) :
    Prop where
  /-- a letter that is not data ends the conversation -/
  enters :
    ∀ state (m : Msg α) next, data m.payload = false → global.step state m = some next → ended next
  /-- an ended conversation stays ended and carries no more data -/
  stays :
    ∀ state (m : Msg α) next,
      ended state → global.step state m = some next → ended next ∧ data m.payload = false

/-- The data of a view: its messages whose letters are data. -/
@[expose]
public def dataOf (data : α → Bool) (view : List (Msg α)) : List (Msg α) :=
  view.filter fun m => data m.payload

@[simp]
public theorem dataOf_nil (data : α → Bool) : dataOf data [] = [] :=
  rfl

@[simp]
public theorem dataOf_cons (data : α → Bool) (m : Msg α) (view : List (Msg α)) :
    dataOf data (m :: view) =
      if data m.payload then m :: dataOf data view else dataOf data view := by
  simp [dataOf, List.filter_cons]

/-- Two views of one conversation from the state `state` of the global protocol: the global monitor
runs both from it, every letter of both is data, and the channel delivers them in order. This is
proof-only. -/
public structure Views (global : Monitor σ (Msg α)) (data : α → Bool) (state : σ)
    (server client : List (Msg α)) : Prop where
  /-- the monitor runs the server's view -/
  runsServer : (global.run state server).isSome
  /-- the monitor runs the client's view -/
  runsClient : (global.run state client).isSome
  /-- the letters of both views are data -/
  isData : ∀ m ∈ server ++ client, data m.payload
  /-- the channel delivers in order -/
  inOrder : InOrder server client

/-- Where only one party may speak, two views that deliver in order are one a prefix of the other.
Both first messages are accepted in the same state, so they go the same way, and the channel makes
the receiver's message the sender's; so the views agree message by message until one ends. -/
public theorem comparable {global : Monitor σ (Msg α)} {data : α → Bool}
    (one : global.OneSpeaker data) :
    ∀ {state : σ} {server client : List (Msg α)},
      Views global data state server client → server <+: client ∨ client <+: server
  | _, [], _, _ => .inl (List.nil_prefix)
  | _, _ :: _, [], _ => .inr (List.nil_prefix)
  | state, a :: server, b :: client, views => by
    obtain ⟨sa, stepA, runA⟩ :
      ∃ next, global.step state a = some next ∧ (global.run next server).isSome := by
      have h := views.runsServer
      rw [run_cons] at h
      cases found : global.step state a <;> simp_all
    obtain ⟨sb, stepB, runB⟩ :
      ∃ next, global.step state b = some next ∧ (global.run next client).isSome := by
      have h := views.runsClient
      rw [run_cons] at h
      cases found : global.step state b <;> simp_all
    have dir :=
      one state a b sa sb (views.isData a (by simp)) (views.isData b (by simp)) stepA stepB
    -- the receiver's first message is the sender's first
    have same : a = b := by
      have toServer := views.inOrder.toServer
      have toClient := views.inOrder.toClient
      simp only [along, List.filter_cons, dir] at toServer toClient
      cases hb : b.dir <;> simp_all [List.cons_prefix_cons]
    subst same
    obtain rfl : sa = sb := Option.some.inj (stepA.symm.trans stepB)
    have rest :=
      comparable one (state := sa)
        ⟨runA, runB, fun m mem =>
          views.isData m (by rcases List.mem_append.mp mem with h | h <;> simp [h]),
          views.inOrder.tail⟩
    exact rest.imp (List.prefix_cons_inj a).mpr (List.prefix_cons_inj a).mpr

/-- Two views in which one is a prefix of the other, and which deliver in order, agree on the
messages the longer one sent and the shorter one received. -/
theorem along_eq_of_prefix {dir : Dir} {short long : List (Msg α)} (isPrefix : short <+: long)
    (inOrder : along dir long <+: along dir short) : along dir long = along dir short :=
  inOrder.eq_of_length (Nat.le_antisymm inOrder.length_le (isPrefix.filter _).length_le)

/-- Where only one party may speak, two views that the global monitor accepts from its start and
that deliver in order merge into a transcript the global monitor accepts, the longer of the two. -/
public theorem coupled {global : Monitor σ (Msg α)} {data : α → Bool} (one : global.OneSpeaker data)
    {server client : List (Msg α)} (views : Views global data global.start server client) :
    ∃ merged, Merges merged server client ∧ global.Accepts merged := by
  rcases comparable one views with shorter | shorter
  · refine ⟨client, ⟨along_eq_of_prefix shorter views.inOrder.toClient, rfl⟩, ?_⟩
    exact Option.isSome_iff_exists.mp views.runsClient
  · refine ⟨server, ⟨rfl, along_eq_of_prefix shorter views.inOrder.toServer⟩, ?_⟩
    exact Option.isSome_iff_exists.mp views.runsServer

/-- From an ended state the monitor accepts no data. -/
theorem dataOf_of_ended {global : Monitor σ (Msg α)} {data : α → Bool} {ended : σ → Prop}
    (ends : global.EndsFinal data ended) :
    ∀ {state : σ} {view : List (Msg α)},
      ended state → (global.run state view).isSome → dataOf data view = []
  | _, [], _, _ => rfl
  | state, m :: view, isEnded, runs => by
    rw [run_cons] at runs
    cases found : global.step state m with
    | none => simp [found] at runs
    | some next =>
      simp only [found, Option.bind_some] at runs
      have stays := ends.stays state m next isEnded found
      simp [stays.2, dataOf_of_ended ends stays.1 runs]

/-- Where the global monitor accepts no data after an end, it runs the data of every view it
runs. -/
theorem run_dataOf {global : Monitor σ (Msg α)} {data : α → Bool} {ended : σ → Prop}
    (ends : global.EndsFinal data ended) :
    ∀ {state : σ} {view : List (Msg α)},
      (global.run state view).isSome → (global.run state (dataOf data view)).isSome
  | _, [], _ => rfl
  | state, m :: view, runs => by
    rw [run_cons] at runs
    cases found : global.step state m with
    | none => simp [found] at runs
    | some next =>
      simp only [found, Option.bind_some] at runs
      cases isData : data m.payload
      · -- an end: nothing of the view after it is data
        simp [isData, dataOf_of_ended ends (ends.enters state m next isData found) runs]
      · simp [isData, run_cons, found, run_dataOf ends runs]

/-- What a conforming trace of `role` shows, the global monitor runs from its start. -/
public theorem run_view {global : Monitor σ (Msg α)} {port : Event → Option (List (Port α))}
    {role : Role} {t : List Event} (conforms : (global.project port role).Accepts t) :
    (global.run global.start (view port role t)).isSome := by
  obtain ⟨final, runs⟩ := conforms
  unfold project at runs
  exact Option.isSome_iff_exists.mpr ⟨final, run_of_comap runs⟩

/-- The coupling of two parties: where the global monitor lets one party speak among data letters
and accepts no data after an end, the traces of a server and a client that conform to their
projections, over a channel that delivers each direction's data in order, merge into a transcript
of their data that the global monitor accepts. Each view's data is accepted, by `run_view` and
`run_dataOf`, and `coupled` merges them. -/
-- readability-allow: binders (public theorem consumed by Millipede/Examples/Ssh/Session.lean)
public theorem project_coupled {global : Monitor σ (Msg α)} {port : Event → Option (List (Port α))}
    {data : α → Bool} {ended : σ → Prop} (one : global.OneSpeaker data)
    (ends : global.EndsFinal data ended) {server client : List Event}
    (conforms :
      (global.project port .server).Accepts server ∧ (global.project port .client).Accepts client)
    (inOrder :
      InOrder (dataOf data (view port .server server)) (dataOf data (view port .client client))) :
    ∃ merged,
      Merges merged (dataOf data (view port .server server))
          (dataOf data (view port .client client)) ∧
        global.Accepts merged :=
  coupled one
    ⟨run_dataOf ends (run_view conforms.1), run_dataOf ends (run_view conforms.2), fun m mem => by
      rcases List.mem_append.mp mem with h | h <;> exact (List.mem_filter.mp h).2, inOrder⟩

end Monitor

end Millipede.Trace
