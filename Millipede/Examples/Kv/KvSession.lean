module

public import Millipede.Examples.Kv.KvClient

/-!
# The server and the client of the key-value protocol, coupled

The server's protocol and the client's are the two projections of `kvGlobal`, so what each
conforming party does is one side of a conversation the global protocol allows. This module states
what holds of the two sides together. In each phase of `kvGlobal` only one party may send bytes,
`kvGlobal_oneSpeaker`, and after the end of a stream no bytes pass, `kvGlobal_endsFinal`. So when
the channel delivers each direction's bytes in order, the bytes both parties sent merge into a
transcript that `kvGlobal` accepts, `kv_coupled`. With `kv_conforms` and `kvClient_conforms`, which
say that the compiled server and client conform to their projections, `kv_session` gives this of
the compiled programs' traces.

The transcript holds the bytes and not the ends of the streams, because the ends race. After the
response to a request to quit, the server may close its output while the client sends another
request, and no order of the close and the request is a conversation the global protocol allows:
after the close no bytes pass, and in the middle of a request the server may not close. The client
then sees the end of its input where it waits for the response, which its protocol allows, since a
party may see the end of its input wherever it reads.
-/

namespace Millipede.Examples.Kv

open Millipede Trace

/-- In each phase only one party may send bytes: the client while a request is due or in progress,
the server while a response is. -/
public theorem kvGlobal_oneSpeaker : kvGlobal.OneSpeaker Chunk.isByte := by
  intro phase a b next next' byteA byteB stepA stepB
  rcases a with ⟨_ | _, _ | _ | _⟩ <;> rcases b with ⟨_ | _, _ | _ | _⟩ <;>
    simp_all [Chunk.isByte, kvGlobal] <;>
    cases phase <;> simp_all [Phase.read, Phase.write]

/-- After the end of a stream the conversation is closed, and a closed conversation carries no more
bytes. -/
public theorem kvGlobal_endsFinal : kvGlobal.EndsFinal Chunk.isByte (· = Phase.closed) where
  enters phase m next notByte step := by
    rcases m with ⟨_ | _, _ | _ | _⟩ <;> simp_all [Chunk.isByte, kvGlobal] <;>
      cases phase <;> simp_all [Phase.read]
  stays phase m next closed step := by
    subst closed
    rcases m with ⟨_ | _, _ | _ | _⟩ <;> simp_all [Chunk.isByte, kvGlobal, Phase.read, Phase.write,
      Phase.exits]

/-- The bytes of the conversation as the trace `t` of `role` shows it. -/
@[expose] public def sessionBytes (role : Role) (t : List Event) : List (Msg Chunk) :=
  Monitor.dataOf Chunk.isByte (Monitor.view kvPort role t)

/-- The traces of a server and a client that conform to their protocols, over a channel that
delivers each direction's bytes in order, merge into a transcript of the bytes both sent that the
global protocol accepts. -/
public theorem kv_coupled {server client : List Event}
    (conforms : protocol.Accepts server ∧ clientProtocol.Accepts client)
    (inOrder : InOrder (sessionBytes .server server) (sessionBytes .client client)) :
    ∃ merged, Merges merged (sessionBytes .server server) (sessionBytes .client client) ∧
      kvGlobal.Accepts merged :=
  Monitor.project_coupled kvGlobal_oneSpeaker kvGlobal_endsFinal conforms inOrder

/-- Where every trace of the compiled server conforms to its protocol, as `kv_conforms` gives, and
every trace of the compiled client to its own, as `Client.kvClient_conforms` gives, two traces of
the programs over a channel that delivers in order merge into a transcript of their bytes that the
global protocol accepts. -/
public theorem kv_session {serverMachine clientMachine : Sim.Semantics}
    {serverStart : serverMachine.State} {clientStart : clientMachine.State}
    (serverConforms : ∀ t, serverMachine.PrefixTraces serverStart t → protocol.Accepts t)
    (clientConforms : ∀ t, clientMachine.PrefixTraces clientStart t → clientProtocol.Accepts t)
    {server client : List Event} (runs : serverMachine.PrefixTraces serverStart server ∧
      clientMachine.PrefixTraces clientStart client)
    (inOrder : InOrder (sessionBytes .server server) (sessionBytes .client client)) :
    ∃ merged, Merges merged (sessionBytes .server server) (sessionBytes .client client) ∧
      kvGlobal.Accepts merged :=
  kv_coupled ⟨serverConforms server runs.1, clientConforms client runs.2⟩ inOrder

end Millipede.Examples.Kv
