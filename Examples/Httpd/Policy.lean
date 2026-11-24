module

public import Millipede.Meta.Label
meta import Millipede.Meta.Label

@[expose] public section

/-!
# The server's information-flow policy

`httpdPol` labels the bytes that `read` delivers untrusted and everything else the server receives
trusted, which includes the count that `read` returns, so the lengths the input buffer records
are trusted. Every extern is a trusted sink, so the bytes the server writes and the status it
exits with must be trusted. The modules of the server put the policy in force, and each function
is checked as it is defined.

`classify` is the one endorser. It computes the decision `Dec` from the untrusted input, and the
policy gives the reason why the decision may be trusted and cites the contracts of the two parsers
that `classify` calls. The policy names `classify` before it is defined, so the citations are
checked when it is.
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

end Httpd
