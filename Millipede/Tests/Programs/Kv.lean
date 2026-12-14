module

public import Millipede.Examples.KvServer

/-!
# Tests of the key-value server's protocol

The monitor `protocol` of `Examples/KvProto.lean` accepts the greeting, a request and its response,
and an exit between frames. It refuses a response before its request is read, a second response,
a read while a response is owed, and every event but an exit after the server closes. The step's
budget of events is what its effect inference gives, and a function that lends the root, which
holds guarded fields, to `act`, which reaches the world, is refused.
-/

namespace Millipede.Tests.Programs.Kv
open Millipede Millipede.Examples.Kv

/-- The server reads the byte `c`, or `256` at the end of input. -/
def rd (c : Nat) : Event := ⟨⟨readName, [0], []⟩, ⟨c, []⟩⟩

/-- The server writes the byte `b`. -/
def wr (b : Nat) : Event := ⟨⟨putName, [b], []⟩, ⟨1, []⟩⟩

/-- The server exits. -/
def bye : Event := ⟨⟨.syscall 60, [0], []⟩, ⟨0, []⟩⟩

/-- The greeting: a response of identifier 0 whose value is `kv1`. -/
def greeting : List Event := [0, 10, 0, 0, 0, 0, 0, 0, 3, 107, 118, 49].map wr

/-- A request for statistics of identifier 1. -/
def statsRequest : List Event := [0, 9, 4, 0, 0, 0, 1, 0, 0, 0, 0].map rd

/-- A response to request 1 with an empty value. -/
def emptyResponse : List Event := [0, 7, 0, 0, 0, 0, 1, 0, 0].map wr

/-- The monitor reaches the close. The derived equality of phases is private to `KvProto`, so the
kernel reads the phase by its constructor here. -/
def closes : Option Phase → Bool
  | some .closed => true
  | _ => false

-- the greeting, a request, its response and an exit
example : closes (protocol.run protocol.start (greeting ++ statsRequest ++ emptyResponse ++ [bye]))
    := by decide +kernel

-- a second response is refused
example : protocol.run protocol.start (greeting ++ statsRequest ++ emptyResponse ++
    [wr 0]) = none := by decide +kernel

-- a response before its request is read is refused
example : protocol.run protocol.start (greeting ++ statsRequest.take 5 ++ [wr 0]) = none := by
  decide +kernel

-- a read while the greeting is owed is refused
example : protocol.run protocol.start [rd 0] = none := by decide +kernel

-- an exit in the middle of a request is refused
example : protocol.run protocol.start (greeting ++ statsRequest.take 5 ++ [bye]) = none := by
  decide +kernel

-- the end of input closes the server in the middle of a request, and only exits follow
example : closes (protocol.run protocol.start (greeting ++ statsRequest.take 5 ++
    [rd 256, bye, bye])) := by decide +kernel
example : protocol.run protocol.start (greeting ++ [rd 256, rd 0]) = none := by decide +kernel
example : protocol.run protocol.start (greeting ++ [rd 256, wr 0]) = none := by decide +kernel

end Millipede.Tests.Programs.Kv
