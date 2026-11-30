module

public import Examples.Httpd.Main
public import Millipede.Top.Amplify
public import Millipede.Target.X64.Select

@[expose] public section

/-!
# The server's amplification bound

A peer that sends one byte per `read` makes the server examine only the new bytes in each step,
because the root records where the search for the end of the header block stopped and the decision
on a request whose header block is complete. `Httpd.Amplify.Statement` says that the server meets
`Program.Amplification` under `X64.costModel` with `ampA` steps per byte moved and `ampC` steps per
extern call, where the steps count the server's own and the kernel's declared cost of each call,
`SysCost.sysBase` per call and `SysCost.sysByte` per byte moved. A constant per call that covered a
whole step's static bound would make the statement hold for any server, since every step that runs
makes a call, so `ampC` is set near the kernel's cost of a call plus the cost of a step that reads
one byte and parses nothing.

Tests/HttpdAmplify.lean checks the bound after every step of four runs: three requests delivered
one byte per `read`, of which one has a body and one a header block of short lines, and 37 short
requests delivered in one `read`. A server that searches the input from its start in every step
exceeds it.
-/

namespace Httpd

open Millipede

/-- The steps the server and the kernel may take per byte moved. -/
def ampA : Nat := 10000

/-- The steps the server and the kernel may take per extern call. -/
def ampC : Nat := 10000

/-- The server and the kernel together take at most `ampA` steps per byte moved and `ampC` per
extern call, under `X64.costModel`, for every honest oracle. -/
def Amplify.Statement : Prop := httpd.Amplification X64.costModel ampA ampC

end Httpd
