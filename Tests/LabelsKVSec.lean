module

public import Tests.LabelsKV
meta import Tests.LabelsKV
-- `mp flow` and the analyser read the bodies of the functions of these modules.
import all Tests.FormatKV
import all Tests.FormatKVSrv

@[expose] public section

/-!
# The key-value server with labels in its types

This is the server of Tests/FormatKVSrv.lean with its information flow written in its types,
under the policy `kvPol` of Tests/LabelsKV.lean, which `mp policy` puts in force for the file.
The root `Srv` declares its input buffer `inb` untrusted, `handle` takes its input slice
untrusted, and every other parameter, field and result is trusted. Each function is checked as it
is defined, and a call cites the derivation of its callee. `mp program` checks the program with
its root labelled as `Srv` declares, which gives `kvsrv.flow_sound`.

The contracts and proofs of the original are left out, since the flows do not depend on them. The
rejected variants of Tests/LabelsKV.lean are written here as definitions: without the endorser the
step is rejected, and so are a step that stores an input byte, one that writes input bytes out,
one that tests an input byte before writing the store, and one that calls the parser only when an
input byte says so.
-/

namespace Millipede.Tests.FormatKVSec

open Millipede Millipede.Flow Millipede.Format
open Millipede.Tests.FormatKV (kvPol rawPol KReq KResp)
open Millipede.Format.Serve (srvRead srvWrite srvExit)

set_option mp.autoSafe false
set_option mp.autoSpec false

mp policy kvPol

/-- Whether two keys are equal. -/
mp def keyEq (a : &LBytes 16) (b : &LBytes 16) : Bool := do
  if a.len != b.len then return false
  let mut eq := true
  for i in 0...<16 do
    if i.toUInt64 < a.len && a.data[i] != b.data[i] then eq := false
  eq

/-- The index of the used entry with key `k`, or 4. -/
mp def find (t : &Arr FormatKV.Entry 4) (k : &LBytes 16) : UInt64 := do
  for i in 0...<4 do
    if t[i].used == 1 && keyEq (&t[i].key) (&k) then return i.toUInt64
  return 4

/-- The index of an unused entry, or 4. -/
mp def freeSlot (t : &Arr FormatKV.Entry 4) : UInt64 := do
  for i in 0...<4 do
    if t[i].used != 1 then return i.toUInt64
  return 4

/-- Answer the request `q` from the store `tab` into `resp`. -/
mp def serve (tab : &mut Arr FormatKV.Entry 4) (q : &KReq) (resp : &mut KResp) : Unit := do
  let op := q.op
  let i := find (&tab) (&q.key)
  resp.id := q.id
  resp.code := 0
  if op == 1 then
    if i < 4 then
      resp.status := 0
      resp.val := tab[i.toUsize].val
    else
      resp.status := 2
      resp.code := 2
  else if op == 2 then
    let j := if i < 4 then i else freeSlot (&tab)
    if j < 4 then
      tab[j.toUsize] := { used := 1, key := q.key, val := q.val }
      resp.status := 1
    else
      resp.status := 2
      resp.code := 1
  else if i < 4 then
    let mut e := tab[i.toUsize]
    e.used := 0
    tab[i.toUsize] := e
    resp.status := 1
  else
    resp.status := 2
    resp.code := 2

/-- Answer the request at `pos` in the untrusted input `s` from the store `tab`, and write the
response at the start of `out`; the result is the response's length, or 0 when no request
parses. -/
mp def handle (s : &Sec .untrusted [UInt8; 256]) (pos : &mut UInt64) (q : &mut KReq)
    (tab : &mut Arr FormatKV.Entry 4) (resp : &mut KResp) (out : &mut [UInt8; 64]) : UInt64 := do
  let ok := KReq.parseAt (&s) (&mut pos) (&mut q)
  if !ok then return 0
  serve (&mut tab) (&q) (&mut resp)
  let mut p : UInt64 := 0
  KResp.writeAt (&mut out) (&mut p) (&resp)
  p

/-- The server's root, whose input buffer holds bytes an adversary chooses. -/
structure Srv where
  inb : Sec .untrusted (Arr UInt8 256)
  inLen : UInt64
  pos : UInt64
  eof : UInt64
  tab : Arr FormatKV.Entry 4
  req : KReq
  resp : KResp
  out : Arr UInt8 64
deriving Data

/-- Read more input, until the end of the input or a full buffer. -/
mp def fill (inb : &mut Sec .untrusted (Arr UInt8 256)) (inLen : &mut UInt64) (eof : &mut UInt64) :
    Unit := do
  let n := inLen
  let k := srvRead 0 (&mut inb[n.toUsize...<256])
  let stop := k == 0 || k > 256 - n
  let m := if stop then n else n + k
  inLen := m
  eof := if stop || m == 256 then 1 else eof

/-- One step: read until the input ends, then answer one request; exit with 0 at the end of the
input and with 1 at a malformed request. -/
mp def srvStep (r : &mut Srv) : Unit := do
  if r.eof == 0 then fill (&mut r.inb) (&mut r.inLen) (&mut r.eof)
  else if r.pos == r.inLen then
    let _ := srvExit 0
  else
    let n := r.inLen
    let m := handle (&r.inb[0...<n.toUsize]) (&mut r.pos) (&mut r.req) (&mut r.tab) (&mut r.resp)
      (&mut r.out[0...<64])
    if m == 0 then
      r.pos := n
      let _ := srvExit 1
    else
      let _ := srvWrite 1 (&r.out[0...<m.toUsize])

/-- An empty byte string. -/
mp def LBytes.empty16 : LBytes 16 := { len := 0, data := Vector.replicate 16 0 }
/-- An empty byte string. -/
mp def LBytes.empty32 : LBytes 32 := { len := 0, data := Vector.replicate 32 0 }

/-- The initial root. -/
mp def srvInit : Srv :=
  { inb := Vector.replicate 256 0, inLen := 0, pos := 0, eof := 0,
    tab := Vector.replicate 4 { used := 0, key := LBytes.empty16, val := LBytes.empty32 },
    req := { id := 0, op := 0, key := LBytes.empty16, val := LBytes.empty32 },
    resp := { id := 0, status := 0, val := LBytes.empty32, code := 0 },
    out := Vector.replicate 64 0 }

mp program kvsrv (root : Srv) init srvInit step srvStep

/-- The exit criterion of the server's information flow, from the labels in its types: for two
oracles that agree on everything but the bytes `read` delivers, after any number of steps either
the parser returned different requests to the two runs, or the stores agree and the traces
contain the same events with their trusted parts. -/
example (oracle₁ oracle₂ : Oracle) (horacle : OAgree .trusted kvPol oracle₁ oracle₂) (n : Nat)
    (hlog : kvsrv.elog kvPol.endorsers oracle₁ n = kvsrv.elog kvPol.endorsers oracle₂ n) :
    (kvsrv.run oracle₁ n).root.tab = (kvsrv.run oracle₂ n).root.tab ∧
      (kvsrv.events oracle₁ n).filterMap (Event.view .trusted kvPol) =
        (kvsrv.events oracle₂ n).filterMap (Event.view .trusted kvPol) := by
  rcases kvsrv.flow_sound .trusted oracle₁ oracle₂ horacle n with hd | ⟨_, hr, hw⟩
  · exact absurd hlog hd.ne
  · exact ⟨hr.2.2.2.2.1 rfl, hw.2⟩

-- The step's derivation cites those of `fill` and `handle`, and `handle`'s cites `serve`'s,
-- instead of checking their bodies again.
open Lean in
run_cmd do
  let uses (n c : Name) : Elab.Command.CommandElabM Bool := do
    let some v := ((← getEnv).find? n).bind (·.value? (allowOpaque := true))
      | throwError "no {n}"
    return v.getUsedConstants.contains c
  for (n, c) in [(``srvStep.flows, ``fill.flows), (``srvStep.flows, ``handle.flows),
      (``handle.flows, ``serve.flows), (``serve.flows, ``find.flows),
      (``kvsrv.flows_step, ``srvStep.flows)] do
    unless ← uses n c do throwError "`{n}` does not cite `{c}`"

/-! ## Rejected flows -/

/-- error: field `tab` of the parameter `r` has label Integ.untrusted when the function returns, above its declared label Integ.trusted; the data comes from field `inb` of `r` -/
#guard_msgs in
/-- Stores a raw input byte in the store. -/
mp def badStore (r : &mut Srv) : Unit := do
  let mut e := r.tab[0]
  e.used := r.inb[0].toUInt64
  r.tab[0] := e

/-- error: the extern "write" receives data labelled Integ.untrusted at its sink, which is labelled Integ.trusted; the data comes from field `inb` of `r` -/
#guard_msgs in
/-- Writes the raw input out. -/
mp def badEcho (r : &mut Srv) : Unit := do
  let n := r.inLen
  let _ := srvWrite 1 (&r.inb[0...<n.toUsize])

/-- error: fields `inLen`, `pos`, `eof`, `tab`, `req`, `resp`, `out` of the parameter `r` have labels above their declared labels when the function returns; the first, `inLen`, has label Integ.untrusted and is declared Integ.trusted; the data comes from field `inb` of `r` -/
#guard_msgs in
/-- Writes the store only when a raw input byte is 1. -/
mp def badBranch (r : &mut Srv) : Unit := do
  if r.inb[0] == 1 then
    let mut e := r.tab[0]
    e.used := 1
    r.tab[0] := e

/-- error: the endorser `KReq.parseAt` is called under a test of data labelled Integ.untrusted; the data comes from field `inb` of `r`; an endorser may be called only where every test before it is on data labelled Integ.trusted -/
#guard_msgs in
/-- Parses a request only when a raw input byte is 1. -/
mp def badGate (r : &mut Srv) : Unit := do
  if r.inb[0] == 1 then
    let n := r.inLen
    let _ := handle (&r.inb[0...<n.toUsize]) (&mut r.pos) (&mut r.req) (&mut r.tab) (&mut r.resp)
      (&mut r.out[0...<64])

/-- error: the argument for parameter `inLen` of `fill` has label Integ.untrusted, above its declared label Integ.trusted; the data comes from field `inb` of `r` -/
#guard_msgs in
/-- Passes an input byte where `fill` declares a trusted length. -/
mp def badFill (r : &mut Srv) : Unit := do
  let mut k := r.inb[0].toUInt64
  fill (&mut r.inb) (&mut k) (&mut r.eof)

section
mp policy rawPol

/-- error: the extern "exit" is called under a test of data labelled Integ.untrusted, above its sink, which is labelled Integ.trusted; the data comes from field `inb` of `r` -/
#guard_msgs in
/-- The step under the policy without the endorser. -/
mp def rawStep (r : &mut Srv) : Unit := do
  if r.eof == 0 then fill (&mut r.inb) (&mut r.inLen) (&mut r.eof)
  else if r.pos == r.inLen then
    let _ := srvExit 0
  else
    let n := r.inLen
    let m := handle (&r.inb[0...<n.toUsize]) (&mut r.pos) (&mut r.req) (&mut r.tab) (&mut r.resp)
      (&mut r.out[0...<64])
    if m == 0 then
      r.pos := n
      let _ := srvExit 1
    else
      let _ := srvWrite 1 (&r.out[0...<m.toUsize])
end

end Millipede.Tests.FormatKVSec
