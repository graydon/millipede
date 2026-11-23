import Examples.Httpd.Server
import Millipede.Meta.Label

/-!
# Information flow in the server

The policy `httpdPol` labels the bytes that `read` delivers untrusted and everything else the
server receives trusted, and every extern is a trusted sink, so the bytes the server writes and
the status it exits with must be trusted.

`apply` checks with the input buffer `inb` untrusted and the decision `d`, the output buffer, the
log buffer, the flag and the counter trusted. So `apply` writes the response and the log line, and
counts the request, from the decision alone: no byte of the input reaches them except through
`classify`, which computes the decision from the input with the parsers.

The whole step does not check: `classify` computes the decision from the untrusted input, so the
response the step writes is untrusted too, and the policy can name as an endorser only a parser
that `mp format` generated, which an HTTP parser is not. The rejection is kept below as a test.
-/

namespace Httpd

open Millipede Millipede.Flow

/-- The integrity policy of the server. -/
def httpdPol : Policy Integ where
  ext s := match s with
    | "read" => ⟨.trusted, .trusted, .untrusted⟩
    | _ => ⟨.trusted, .trusted, .trusted⟩
  endorse := []

mp flow apply under httpdPol (d : .trusted)
  {r : inb := .untrusted, out := .trusted, log := .trusted, closing := .trusted, count := .trusted}

/-- error: the extern "write" receives data labelled Integ.untrusted at its sink, which is labelled Integ.trusted; the data comes from field `inb` of `r` -/
#guard_msgs in
set_option maxHeartbeats 4000000 in
mp flow stepR under httpdPol
  {r : inb := .untrusted, out := .trusted, log := .trusted, closing := .trusted, count := .trusted}

end Httpd
