module

public import Examples.Httpd.Main
public import Millipede.Meta.EmitUnit
meta import Examples.Httpd.Main
meta import Millipede.Meta.EmitUnit

@[expose] public section

/-!
# The server's units

Building this module writes the program `httpd` of Examples/Httpd/Main.lean as one build unit to
the directory `.lake/httpd-units`, which `lake exe mpc --build` compiles for x64 Linux, and
`scripts/check/httpd-check.sh` runs the image. The server is one module because the build of its Lean modules one by one
refuses three of them (Tests/EmitModHttpd.lean). The units exist
only because `httpd.safe` does: `#mp_emit_unit` refuses a program whose obligations
are not all proved. Emitting runs the compiled code
of every function of the server, so this module, and no proof module, imports the server with
`meta import` and is rebuilt after any edit of a body.
-/

namespace Httpd

-- `mp program` built the library of the server's functions from their closures.
example : Millipede.Compile.Lib httpd := httpd.compLib

#mp_emit_unit httpd ".lake/httpd-units"

end Httpd
