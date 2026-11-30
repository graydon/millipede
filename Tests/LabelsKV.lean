module

public import Tests.FormatKVSrv
public import Millipede.Meta.Label
meta import Tests.FormatKVSrv
meta import Millipede.Meta.Label
-- `mp flow` checks functions of this module through their bodies.
import all Tests.FormatKVSrv
import all Tests.FormatKV

@[expose] public section

/-!
# Information flow in the key-value server

The policy `kvPol` labels the bytes that `read` delivers untrusted and everything else the
server receives trusted: the count `read` returns, the result of `write`, and the program's own
constants. Every extern is a trusted sink, so the bytes the server writes and the codes it exits
with must be trusted. The one endorser is `KReq.parseAt`, the request parser that `mp format`
generated, whose contract `KReq.parseAt.spec`, which the policy cites, says that a request it
accepts is the one `Fmt.parse reqFmt` decodes.

`handle` checks with its input slice untrusted and its store, request, response and output
trusted, and the server's own step `srvStep` checks with the root's input buffer `inb` untrusted
and every other field trusted. `kvsrv.flow_sound` then says that two runs whose oracles agree on
everything but the bytes read, and whose parsers return the same requests, keep the same store and
make the same trusted events. Without the endorser the step is rejected. Tests/LabelsKVSec.lean
rejects variants of the step that store an input byte, write input bytes out, test an input byte
before writing the store, or call the parser only when an input byte says so.
-/

namespace Millipede.Tests.FormatKV

open Millipede Millipede.Flow

/-- The labels of the key-value server's externs, with no endorsement: `read` returns a trusted
count and untrusted bytes, and every extern is a trusted sink. -/
def rawPol : Policy Integ where
  ext s := match s with
    | "read" => ⟨.trusted, .trusted, .untrusted⟩
    | _ => ⟨.trusted, .trusted, .trusted⟩

/-- The integrity policy of the key-value server. -/
mp policy kvPol := rawPol
  endorse KReq.parseAt from .untrusted to .trusted
    because "it accepts the bytes only when `Fmt.parse reqFmt` decodes a request from them, and \
      then returns that request, so the bytes reach the server only as a well-formed request"
    by KReq.parseAt.spec

mp flow handle under kvPol (s : .untrusted) (pos : .trusted) (q : .trusted) (tab : .trusted)
  (resp : .trusted) (out : .trusted) returns .trusted

mp flow srvStep under kvPol {r : inb := .untrusted, inLen := .trusted, pos := .trusted,
  eof := .trusted, tab := .trusted, req := .trusted, resp := .trusted, out := .trusted}

mp flow program kvsrv under kvPol {root : inb := .untrusted, inLen := .trusted, pos := .trusted,
  eof := .trusted, tab := .trusted, req := .trusted, resp := .trusted, out := .trusted}

/-- The exit criterion of the server's information flow: for two oracles that agree on everything
a trusted observer sees, which is everything but the bytes `read` delivers, after any number of
steps either the parser returned different requests to the two runs, or the stores agree and the
traces contain the same events with their trusted parts. -/
example (oracle₁ oracle₂ : Oracle) (horacle : OAgree .trusted kvPol oracle₁ oracle₂) (n : Nat)
    (hlog : kvsrv.elog kvPol.endorsers oracle₁ n = kvsrv.elog kvPol.endorsers oracle₂ n) :
    (kvsrv.run oracle₁ n).root.tab = (kvsrv.run oracle₂ n).root.tab ∧
      (kvsrv.events oracle₁ n).filterMap (Event.view .trusted kvPol) =
        (kvsrv.events oracle₂ n).filterMap (Event.view .trusted kvPol) := by
  rcases kvsrv.flow_sound .trusted oracle₁ oracle₂ horacle n with hd | ⟨_, hr, hw⟩
  · exact absurd hlog hd.ne
  · exact ⟨hr.2.2.2.2.1 rfl, hw.2⟩

/-! ## Rejected flows -/

/-- error: the extern "exit" is called under a test of data labelled Integ.untrusted, above its sink, which is labelled Integ.trusted; the data comes from field `inb` of `r` -/
#guard_msgs in
mp flow srvStep under rawPol {r : inb := .untrusted, inLen := .trusted, pos := .trusted,
  eof := .trusted, tab := .trusted, req := .trusted, resp := .trusted, out := .trusted}

end Millipede.Tests.FormatKV
