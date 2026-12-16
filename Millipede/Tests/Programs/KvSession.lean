module

public import Millipede.Examples.Kv.KvSession

/-!
# Tests of the two projections of the key-value protocol

The server's protocol and the client's are projections of `kvGlobal` along one port, so the two
sides of one exchange are accepted by their projections and show the same conversation. The client
may see the end of its input in the middle of a response, where the server may not exit, and the
client's protocol refuses a client that writes before it has read the greeting. The last tests show
the race that keeps the ends of the streams out of the coupling: after the greeting, a close of the
server and a byte of the client are each allowed, and neither order of the two is.
-/

namespace Millipede.Tests.Programs.KvSession
open Millipede Millipede.Examples.Kv Millipede.Trace

/-- A read of the byte `c`, or `256` at the end of input. -/
def rd (c : Nat) : Event := ⟨⟨readName, [0], []⟩, ⟨c, []⟩⟩

/-- A write of the byte `b`. -/
def wr (b : Nat) : Event := ⟨⟨putName, [b], []⟩, ⟨1, []⟩⟩

/-- An exit. -/
def bye : Event := ⟨⟨.syscall 60, [0], []⟩, ⟨0, []⟩⟩

/-- The greeting. -/
def greeting : List Nat := [0, 10, 0, 0, 0, 0, 0, 0, 3, 107, 118, 49]

/-- A request for statistics of identifier 1. -/
def statsRequest : List Nat := [0, 9, 4, 0, 0, 0, 1, 0, 0, 0, 0]

/-- A response to request 1 with an empty value. -/
def emptyResponse : List Nat := [0, 7, 0, 0, 0, 0, 1, 0, 0]

/-- The server's side of an exchange: it writes the greeting, reads the request, writes the
response and exits. -/
def serverSide : List Event :=
  greeting.map wr ++ statsRequest.map rd ++ emptyResponse.map wr ++ [bye]

/-- The client's side of the same exchange: it reads the greeting, writes the request, reads the
response and exits. -/
def clientSide : List Event :=
  greeting.map rd ++ statsRequest.map wr ++ emptyResponse.map rd ++ [bye]

-- each side is accepted by its projection
example : protocol.run protocol.start serverSide = some .closed := by decide +kernel
example : clientProtocol.run clientProtocol.start clientSide = some .closed := by decide +kernel

-- both sides show the same bytes of the conversation
example : sessionBytes .server serverSide = sessionBytes .client clientSide := by decide +kernel

-- the client may see the end of its input in the middle of a response and then exit, where the
-- server may not exit
example : clientProtocol.run clientProtocol.start [rd 0, rd 256, bye] = some .closed := by
  decide +kernel
example : protocol.run protocol.start [wr 0, bye] = none := by decide +kernel

-- a client that writes before it has read the greeting is refused
example : clientProtocol.run clientProtocol.start [wr 0] = none := by decide +kernel

/-- The greeting as messages to the client. -/
def greetingMsgs : List (Msg Chunk) := greeting.map fun b => ⟨.toClient, .byte b⟩

-- after the greeting the server may close and the client may send a byte, but neither order of the
-- two is a conversation of the protocol
example : kvGlobal.run kvGlobal.start (greetingMsgs ++ [⟨.toClient, .close⟩]) = some .closed := by
  decide +kernel
example : kvGlobal.run kvGlobal.start (greetingMsgs ++ [⟨.toServer, .byte 0⟩]) =
    some (.lenHi 0) := by decide +kernel
example : kvGlobal.run kvGlobal.start
    (greetingMsgs ++ [⟨.toClient, .close⟩, ⟨.toServer, .byte 0⟩]) = none := by decide +kernel
example : kvGlobal.run kvGlobal.start
    (greetingMsgs ++ [⟨.toServer, .byte 0⟩, ⟨.toClient, .close⟩]) = none := by decide +kernel

end Millipede.Tests.Programs.KvSession
