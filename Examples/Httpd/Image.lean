module

public import Examples.Httpd.Main
public import Millipede.Meta.Emit
meta import Examples.Httpd.Main
meta import Millipede.Meta.Emit

@[expose] public section

/-!
# The server's unit file

Building this module writes the unit file `.lake/httpd.mpu` of the program `httpd` of
Examples/Httpd/Main.lean, which `lake exe mpc` compiles for either target, and
`scripts/check/httpd-check.sh` runs the images. The unit file exists only because `httpd.safe` does:
`#mp_emit` refuses a program whose obligations are not all proved. Emitting runs the compiled code
of every function of the server, so this module, and no proof module, imports the server with
`meta import` and is rebuilt after any edit of a body.
-/

namespace Httpd

-- `mp program` built the library of the server's functions from their closures.
example : Millipede.Compile.Lib httpd := httpd.compLib

#mp_emit httpd ".lake/httpd.mpu"

end Httpd
