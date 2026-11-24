module

public import Examples.Httpd.Server
public import Millipede.Meta.Emit
public import Millipede.Meta.Report
meta import Examples.Httpd.Server
meta import Millipede.Meta.Emit
meta import Millipede.Meta.Report

@[expose] public section

/-!
# The server's unit file

Building this module writes the unit file `.lake/httpd.mpu` of the program `httpd`, which
`lake exe mpc` compiles for either target, and `scripts/httpd-check.sh` runs the images. The
unit file exists only because `httpd.safe` does: `#mp_emit` refuses a program whose obligations
are not all proved.
-/

namespace Httpd

open Millipede

example : httpd.Safe := httpd.safe

#mp_emit httpd ".lake/httpd.mpu"

end Httpd
