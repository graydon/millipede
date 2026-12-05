module

public import Examples.Httpd.Server

@[expose] public section

/-!
# The server's program

`httpd` is the program of the server, whose root `Root`, initial state `initR` and step `stepR`
are declared in Examples/Httpd/Server.lean. Its declaration proves the obligations of the whole
program from the contracts of `initR` and `stepR` and the theorems of their callees, so this
module imports the server's modules without their private parts, and an edit of a function's body
that keeps its statements does not change what this module reads.

Tests/EmitModHttpd.lean builds the server's modules one by one.
-/

namespace Httpd

open Millipede Millipede.Format Std.WP

mp policy httpdPol

set_option experimental.vcgen true

set_option maxRecDepth 8192 in
mp program httpd (root : Root) init initR step stepR invariant RootInv

example : httpd.Safe := httpd.safe

end Httpd
