module

public import Examples.Httpd.Main
public import Millipede.Meta.Emit
meta import Examples.Httpd.Main
meta import Millipede.Meta.Emit
-- The table of the program's functions is built from their bodies.
import all Examples.Httpd.Policy
import all Examples.Httpd.Bytes
import all Examples.Httpd.Text
import all Examples.Httpd.Spec
import all Examples.Httpd.OutBuf
import all Examples.Httpd.InBuf
import all Examples.Httpd.Decimal
import all Examples.Httpd.ParseSteps
import all Examples.Httpd.ReqLine
import all Examples.Httpd.Headers
import all Examples.Httpd.Content
import all Examples.Httpd.Response
import all Examples.Httpd.Server

@[expose] public section

/-!
# The server's unit file

Building this module writes the unit file `.lake/httpd.mpu` of the program `httpd` of
Examples/Httpd/Main.lean, which `lake exe mpc` compiles for either target, and
`scripts/httpd-check.sh` runs the images. The unit file exists only because `httpd.safe` does:
`#mp_emit` refuses a program whose obligations are not all proved. Emitting runs the compiled code
of every function of the server and lowers each function once from its body, so this module, and
no proof module, imports the server's modules with `meta import` and `import all` and is rebuilt
after any edit of a body.
-/

namespace Httpd

#mp_emit httpd ".lake/httpd.mpu"

end Httpd
