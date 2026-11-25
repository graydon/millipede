module

public import Examples.Httpd.Server
public import Millipede.Meta.Emit
public import Millipede.Meta.Report
meta import Examples.Httpd.Server
meta import Millipede.Meta.Emit
meta import Millipede.Meta.Report
-- The program's checks read the bodies of all its functions.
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
# The server's program

`httpd` is the program of the server, whose root `Root`, initial state `initR` and step `stepR`
are declared in Examples/Httpd/Server.lean. Its declaration proves the obligations of the whole
program and the flow check of Examples/Httpd/Flow.lean, which read the bodies of all the server's
functions, so this module imports every module of the server with `import all`.

Building this module writes the unit file `.lake/httpd.mpu` of the program, which
`lake exe mpc` compiles for either target, and `scripts/httpd-check.sh` runs the images. The
unit file exists only because `httpd.safe` does: `#mp_emit` refuses a program whose obligations
are not all proved.
-/

namespace Httpd

open Millipede Millipede.Format Std.WP

mp policy httpdPol

set_option experimental.vcgen true

set_option maxRecDepth 8192 in
mp program httpd (root : Root) init initR step stepR invariant RootInv

example : httpd.Safe := httpd.safe

#mp_emit httpd ".lake/httpd.mpu"

end Httpd
