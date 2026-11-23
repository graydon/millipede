import Examples.Httpd.Server
import Millipede.Meta.Label

/-!
# Information flow in the server

The policy `httpdPol` labels the bytes that `read` delivers untrusted and everything else the
server receives trusted, and every extern is a trusted sink, so the bytes the server writes and
the status it exits with must be trusted. It makes `classify` an endorser: `classify` computes the
decision `Dec` from the untrusted input, and the policy says why its decision may be trusted and
cites the contracts of the parsers that `classify` calls.

`apply` checks with the input buffer `inb` untrusted and the decision `d`, the output buffer, the
log buffer, the flag and the counter trusted. So `apply` writes the response and the log line, and
counts the request, from the decision alone.

The whole step does not check, although `classify`'s decision is trusted. The flag `eof` and the
length `len` of the input buffer are set only from the counts that `read` returns and the lengths
that `classify` decides, so they carry no byte of the input, but they are fields of the input
buffer, whose label is untrusted as a whole, since labels follow the fields of one structure type.
The step tests `eof` before it exits or reads, and `InBuf.fill` passes `read` a length computed
from `len`, and both are refused. The rejection is kept below as a test.
-/

namespace Httpd

open Millipede Millipede.Flow

/-- The labels of the server's externs: `read` returns a trusted count and untrusted bytes, and
every extern is a trusted sink. -/
def httpdExt : Policy Integ where
  ext s := match s with
    | "read" => ⟨.trusted, .trusted, .untrusted⟩
    | _ => ⟨.trusted, .trusted, .trusted⟩

/-- The integrity policy of the server. -/
mp policy httpdPol := httpdExt
  endorse classify from .untrusted to .trusted
    because "the decision answers the request at the front of the input: its request line and \
      headers are read by `parseReqLine` and `parseHeaders`, which are proved against the \
      specification's `reqLine` and `hdrs`, and an input they refuse gets a refusal; that the \
      whole decision agrees with the specification is not proved"
    by parseReqLine.spec, parseHeaders.spec

mp flow apply under httpdPol (d : .trusted)
  {r : inb := .untrusted, out := .trusted, log := .trusted, closing := .trusted, count := .trusted}

/-- error: the extern "exit" is called under a test of data labelled Integ.untrusted, above its sink, which is labelled Integ.trusted; the data comes from field `inb` of `r` -/
#guard_msgs in
mp flow stepR under httpdPol
  {r : inb := .untrusted, out := .trusted, log := .trusted, closing := .trusted, count := .trusted}

end Httpd
