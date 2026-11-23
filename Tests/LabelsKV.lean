import Tests.FormatKVSrv
import Millipede.Meta.Label

/-!
# Information flow in the key-value server

The policy `kvPol` labels the bytes that `read` delivers untrusted and everything else the
server receives trusted: the count `read` returns, the result of `write`, and the program's own
constants. Every extern is a trusted sink, so the bytes the server writes and the codes it exits
with must be trusted. The one endorser is `KReq.parseAt`, the request parser that `mp format`
generated, whose contract says that a request it accepts is the one `Fmt.parse reqFmt` decodes.

`handle` checks with its input slice untrusted and its store, request, response and output
trusted, and the server's own step `srvStep` checks with the root's input buffer `inb` untrusted
and every other field trusted. `kvsrv.flow_sound` then says that two runs whose oracles agree on
everything but the bytes read, and whose parsers return the same requests, keep the same store and
make the same trusted events. Without the endorser the step is rejected, and so are variants of it
that store an input byte, write input bytes out, test an input byte before writing the store, or
call the parser only when an input byte says so.
-/

namespace Millipede.Tests.FormatKV

open Millipede Millipede.Flow

/-- The integrity policy of the key-value server. -/
def kvPol : Policy Integ where
  ext s := match s with
    | "read" => ⟨.trusted, .trusted, .untrusted⟩
    | _ => ⟨.trusted, .trusted, .trusted⟩
  endorse := [("Millipede.Tests.FormatKV.KReq.parseAt", .trusted)]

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
example (ω₁ ω₂ : Oracle) (hω : OAgree .trusted kvPol ω₁ ω₂) (n : Nat)
    (hlog : kvsrv.elog kvPol.endorsers ω₁ n = kvsrv.elog kvPol.endorsers ω₂ n) :
    (kvsrv.run ω₁ n).1.tab = (kvsrv.run ω₂ n).1.tab ∧
      (kvsrv.events ω₁ n).filterMap (Event.view .trusted kvPol) =
        (kvsrv.events ω₂ n).filterMap (Event.view .trusted kvPol) := by
  rcases kvsrv.flow_sound .trusted ω₁ ω₂ hω n with hd | ⟨_, hr, hw⟩
  · exact absurd hlog hd.ne
  · exact ⟨hr 4 .trusted _ _ rfl rfl rfl, hw.2⟩

/-! ## Rejected flows -/

/-- The same policy without the endorser. -/
def rawPol : Policy Integ := { kvPol with endorse := [] }

/-- error: the extern "exit" is called under a test of data labelled Integ.untrusted, above its sink, which is labelled Integ.trusted; the data comes from field `inb` of `r` -/
#guard_msgs in
mp flow srvStep under rawPol {r : inb := .untrusted, inLen := .trusted, pos := .trusted,
  eof := .trusted, tab := .trusted, req := .trusted, resp := .trusted, out := .trusted}

/-- error: `Millipede.Tests.FormatKV.keyEq` is not a parser or validator that `mp format` generated, so it cannot endorse data -/
#guard_msgs in
mp flow srvStep under { kvPol with endorse := [("Millipede.Tests.FormatKV.keyEq", .trusted)] }
  {r : inb := .untrusted, inLen := .trusted, pos := .trusted, eof := .trusted, tab := .trusted,
    req := .trusted, resp := .trusted, out := .trusted}

set_option mp.autoSafe false in
/-- Stores a raw input byte in the store. -/
mp def badStore (r : &mut Srv) : Unit := do
  let mut e := r.tab[0]!
  e.used := r.inb[0]!.toUInt64
  r.tab[0]! := e

/-- error: field `tab` of the parameter `r` has label Integ.untrusted when the function returns, above its declared label Integ.trusted; the data comes from field `inb` of `r` -/
#guard_msgs in
mp flow badStore under kvPol {r : inb := .untrusted, inLen := .trusted, pos := .trusted,
  eof := .trusted, tab := .trusted, req := .trusted, resp := .trusted, out := .trusted}

set_option mp.autoSafe false in
/-- Writes the raw input out. -/
mp def badEcho (r : &mut Srv) : Unit := do
  let n := r.inLen
  let _ := kvWrite 1 (&r.inb[0..n])

/-- error: the extern "write" receives data labelled Integ.untrusted at its sink, which is labelled Integ.trusted; the data comes from field `inb` of `r` -/
#guard_msgs in
mp flow badEcho under kvPol {r : inb := .untrusted, inLen := .trusted, pos := .trusted,
  eof := .trusted, tab := .trusted, req := .trusted, resp := .trusted, out := .trusted}

set_option mp.autoSafe false in
/-- Writes the store only when a raw input byte is 1. -/
mp def badBranch (r : &mut Srv) : Unit := do
  if r.inb[0]! == 1 then
    let mut e := r.tab[0]!
    e.used := 1
    r.tab[0]! := e

/-- error: fields `inLen`, `pos`, `eof`, `tab`, `req`, `resp`, `out` of the parameter `r` have labels above their declared labels when the function returns; the first, `inLen`, has label Integ.untrusted and is declared Integ.trusted; the data comes from field `inb` of `r` -/
#guard_msgs in
mp flow badBranch under kvPol {r : inb := .untrusted, inLen := .trusted, pos := .trusted,
  eof := .trusted, tab := .trusted, req := .trusted, resp := .trusted, out := .trusted}

set_option mp.autoSafe false in
/-- Parses a request only when a raw input byte is 1. -/
mp def badGate (r : &mut Srv) : Unit := do
  if r.inb[0]! == 1 then
    let n := r.inLen
    let _ := handle (&r.inb[0..n]) (&mut r.pos) (&mut r.req) (&mut r.tab) (&mut r.resp)
      (&mut r.out[0..64])

/-- error: the endorser `KReq.parseAt` is called under a test of data labelled Integ.untrusted; the data comes from field `inb` of `r`; an endorser may be called only where every test before it is on data labelled Integ.trusted -/
#guard_msgs in
mp flow badGate under kvPol {r : inb := .untrusted, inLen := .trusted, pos := .trusted,
  eof := .trusted, tab := .trusted, req := .trusted, resp := .trusted, out := .trusted}

end Millipede.Tests.FormatKV
