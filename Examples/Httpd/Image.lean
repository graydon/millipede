module

public import Examples.Httpd.Main
public import Millipede.Meta.EmitMods
public import Millipede.Meta.Emit
meta import Examples.Httpd.Main
meta import Millipede.Meta.EmitMods
meta import Millipede.Meta.Emit

@[expose] public section

/-!
# The server's units

Building this module writes the program `httpd` of Examples/Httpd/Main.lean as one build unit to
the directory `.lake/httpd-units`, which `lake exe mpc --build` compiles for x64 Linux, and as the
unit file `.lake/httpd.mpu`, which `lake exe mpc` compiles for arm64 Linux, and
`scripts/check/httpd-check.sh` runs the images. The server is one module because its library's
modules export functions that take references to arrays, which `Mod.build` refuses. The units exist
only because `httpd.safe` does: `#mp_emit_mods` and `#mp_emit` refuse a program whose obligations
are not all proved. Emitting runs the compiled code
of every function of the server, so this module, and no proof module, imports the server with
`meta import` and is rebuilt after any edit of a body.
-/

namespace Httpd

-- `mp program` built the library of the server's functions from their closures.
example : Millipede.Compile.Lib httpd := httpd.compLib

set_option mp.emit.oneModule true in
#mp_emit_mods httpd ".lake/httpd-units"

#mp_emit httpd ".lake/httpd.mpu"

end Httpd
