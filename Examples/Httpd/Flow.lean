module

public import Examples.Httpd.Main
-- The check below reads the proofs of the derivations, which only an `import all` sees.
import all Examples.Httpd.InBuf
import all Examples.Httpd.Server
import all Examples.Httpd.Main

@[expose] public section

/-!
# Information flow in the server

The policy `httpdPol` of Examples/Httpd/Policy.lean is in force in the server's modules, so each
function is checked as it is defined, and a call cites its callee's derivation. The input buffer
`InBuf` declares its bytes untrusted, and its positions and end flag, which come from the counts
that `read` returns and the decisions of `classify`, are trusted; the root holds the buffer with its
labels, and its other fields are trusted. `classify` is the one endorser, and `mp program` checks
the program and proves `httpd.flow_sound`.

The theorem says that for two oracles that agree on everything a trusted observer sees, which is
everything but the bytes `read` delivers, after any number of steps either `classify` returned
different decisions to the two runs, or the trusted fields of the roots agree and the traces
contain the same events with their trusted parts. So the bytes a client sends reach the
responses, the log, the exit status, the counter and the buffer's positions only through the
decisions of `classify`.
-/

namespace Httpd

open Millipede Millipede.Flow

/-- The theorem of the server's flow check, stated for the response buffer and the trace: either
`classify` returned different decisions to the two runs, or the response buffers agree and the
traces contain the same trusted events. -/
example (oracle₁ oracle₂ : Oracle) (horacle : OAgree .trusted httpdPol oracle₁ oracle₂) (n : Nat)
    (hlog : httpd.elog ["Httpd.classify"] oracle₁ n = httpd.elog ["Httpd.classify"] oracle₂ n) :
    (httpd.run oracle₁ n).root.out = (httpd.run oracle₂ n).root.out ∧
      (httpd.events oracle₁ n).filterMap (Event.view .trusted httpdPol) =
        (httpd.events oracle₂ n).filterMap (Event.view .trusted httpdPol) := by
  rcases httpd.flow_sound .trusted oracle₁ oracle₂ horacle n with hd | ⟨_, hr, hw⟩
  · exact absurd hlog hd.ne
  · exact ⟨hr.2.1 rfl, hw.2⟩

-- The derivations cite those of their callees instead of checking their bodies again: the step
-- cites `serveNext`'s, which cites `classify`'s, `serveDec`'s and `readMore`'s, which cites
-- `InBuf.fill`'s, checked at `InBuf` for every capacity and cited at 1024.
open Lean in
run_cmd do
  let uses (n c : Name) : Elab.Command.CommandElabM Bool := do
    let some v := ((← getEnv).find? n).bind (·.value? (allowOpaque := true))
      | throwError "no {n}"
    return v.getUsedConstants.contains c
  for (n, c) in [(``stepR.flows, ``serveNext.flows), (``stepR.flows, ``writeOut.flows),
      (``serveNext.flows, ``serveDec.flows), (``serveDec.flows, ``apply.flows),
      (``serveNext.flows, ``classify.flows),
      (``serveNext.flows, ``readMore.flows),
      (``readMore.flows, ``InBuf.fill.flows), (``InBuf.fill.flows, ``InBuf.compact.flows),
      (``apply.flows, ``InBuf.consume.flows),
      (``httpd.flows_step, ``stepR.flows)] do
    unless ← uses n c do throwError "`{n}` does not cite `{c}`"

/-- info: policy `httpdPol`: 1 endorsement(s)
endorse Httpd.classify from Integ.untrusted to Integ.trusted
  because "the decision answers the request at the front of the input: its request line and headers are read by `parseReqLine` and `parseHeaders`, which are proved against the specification's `reqLine` and `hdrs`, and an input they refuse gets a refusal; that the whole decision agrees with the specification is not proved"
  by parseReqLine.spec, parseHeaders.spec
  declared in `Httpd.httpdPol` at Examples.Httpd.Policy:36
  used by the checks of `Httpd.serveNext`, `Httpd.stepR`, `Httpd.httpd` -/
#guard_msgs in
#mp_endorsements httpdPol

end Httpd
