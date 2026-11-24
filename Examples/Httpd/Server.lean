import Examples.Httpd.InBuf
import Examples.Httpd.ReqLine
import Examples.Httpd.Headers
import Examples.Httpd.Response

/-!
# The server

`httpd` serves one connection on standard input and output, as a server run from inetd does. The
root holds the input buffer of 1024 bytes, the output buffer of 512 bytes for the response, the
log buffer of 128 bytes for the access-log line, whether the connection closes after the
response being written, and the number of requests answered.

Each step makes exactly one system call. While the response has bytes left to write, the step
writes them, and while the log line has, it writes them to descriptor 2. After a response that
closes the connection the step exits with 0. Otherwise `classify` reads the input: when it holds
a whole request, or one that must be refused, `apply` writes the response and the log line and
drops the request's bytes, and the step writes the first bytes of the response; when it does
not and the input has ended, the step exits with 0; and otherwise the step reads more input. A
failed write of the response exits with 1, and a failed write of the log line drops the rest of
the line.

`classify` is the only function that reads the input's bytes, and its result `Dec` is all that
`apply` learns of them. Its result is labelled untrusted, and the policy `httpdPol`, in force in
every module of the server, makes it the endorser whose decision is trusted; Examples/Httpd/Flow.lean
states what the program's check proves. A few of its tests can never fail,
since the positions they test come from searches that stay within their bounds; they stand in for
proofs of those bounds, which the automatic attempts did not find.
-/

namespace Httpd

open Millipede Millipede.Format Std.WP

mp policy httpdPol

set_option experimental.vcgen true

mp extern noreturn "exit" hExit (code : UInt64) : UInt64

/-- What `classify` decided: whether a request is there to answer (`kind` 1) or more input is
needed (0), and for an answer its status, the method's number (3 for none), the resource's
number (4 for none), whether it is a HEAD request, whether the connection closes after it, and
how many bytes of input it used. -/
structure Dec where
  kind : UInt64
  code : UInt64
  meth : UInt64
  res : UInt64
  head : Bool
  close : Bool
  used : UInt64
deriving Data

/-- More input is needed. -/
mp def Dec.more : Dec :=
  { kind := 0, code := 0, meth := 3, res := 4, head := false, close := false, used := 0 }

/-- Refuse the request with `code`, which closes the connection. -/
mp def Dec.refuse (code meth : UInt64) : Dec :=
  { kind := 1, code := code, meth := meth, res := 4, head := false, close := true, used := 0 }

set_option mp.autoSafe.maxHeartbeats 3000000 in
/-- What to do with the bytes at the front of the input buffer. -/
mp def classify (b : &InBuf 1024) requires InBuf.Inv b : Sec .untrusted Dec := do
  let n := b.len
  let e := findEnd (&b.bytes[0..n])
  if e >= n then
    if n == 1024 then return Dec.refuse 431 3
    return Dec.more
  if n - e < 4 then return Dec.more
  let hb := e + 4
  let le := scan (&b.bytes[0..n]) 0 hb 13 true
  let le1 := le + 1
  if le1 >= hb || le1 >= 1024 then return Dec.refuse 400 3
  if b.bytes[le1]! != 10 then return Dec.refuse 400 3
  if le > n || hb > n then return Dec.refuse 400 3
  let rl := parseReqLine (&b.bytes[0..n]) le
  if rl.status != 0 then return Dec.refuse rl.status 3
  if le1 + 1 > hb then return Dec.refuse 400 3
  let h := parseHeaders (&b.bytes[0..n]) (le1 + 1) hb
  if h.status != 0 then return Dec.refuse h.status rl.meth
  if rl.minor == 1 && !h.host then return Dec.refuse 400 rl.meth
  let cl := if h.hasCl then h.cl else 0
  if cl > 1024 - hb then return Dec.refuse 413 rl.meth
  let used := hb + cl
  if n < used then return Dec.more
  if rl.tlo > rl.thi || rl.thi > n then return Dec.refuse 400 3
  let res := routeAt (&b.bytes[0..n]) rl.tlo rl.thi
  let close := h.close || (rl.minor == 0 && !h.keep)
  let code := if res == 4 then 404 else if rl.meth == 2 then 405 else 200
  { kind := 1, code := code, meth := rl.meth, res := if code == 200 then res else 4,
    head := rl.meth == 1, close := close, used := used }

/-- The server's root. -/
structure Root where
  inb : InBuf 1024
  out : OutBuf 512
  log : OutBuf 128
  closing : Bool
  count : UInt64
deriving Data

/-- The root invariant: every buffer within its bounds. -/
def RootInv (r : Root) : Prop := InBuf.Inv r.inb ∧ OutBuf.Inv r.out ∧ OutBuf.Inv r.log

/-- The initial root. -/
mp def initR ensures RootInv result : Root :=
  { inb := InBuf.new, out := OutBuf.new, log := OutBuf.new, closing := false, count := 0 }

/-- Answer as `d` says: write the response and the log line, drop the request's bytes, and record
whether the connection closes. -/
mp def apply (r : &mut Root) (d : &Dec) requires RootInv r ensures RootInv r' : Unit := do
  r.count := r.count + 1
  respond (&mut r.out) d.code d.res d.head d.close r.count
  let blen := if d.head then 0 else bodyLen d.res r.count
  putLog (&mut r.log) r.count d.meth d.code blen
  let u := if d.used <= r.inb.len then d.used else 0
  InBuf.consume (&mut r.inb) u
  r.closing := d.close

/-- Write the response's next bytes, and exit with 1 when the write fails. -/
mp def writeOut (r : &mut Root) requires RootInv r ensures RootInv r' : Unit := do
  let ok := OutBuf.flush (&mut r.out) 1
  if !ok then
    let _ := hExit 1

/-- Write the log line's next bytes, and drop the rest of the line when the write fails. -/
mp def writeLog (r : &mut Root) requires RootInv r ensures RootInv r' : Unit := do
  let ok := OutBuf.flush (&mut r.log) 2
  if !ok then r.log.pos := r.log.len

set_option mp.autoSafe.maxHeartbeats 3000000 in
/-- Answer the request at the front of the input and write the response's first bytes, or exit
at the end of the input, or read more input. -/
mp def serveNext (r : &mut Root) requires RootInv r ensures RootInv r' : Unit := do
  let d := classify (&r.inb)
  if d.kind == 1 then
    apply (&mut r) (&d)
    writeOut (&mut r)
  else if r.inb.eof then
    let _ := hExit 0
  else
    InBuf.fill (&mut r.inb)

set_option mp.autoSafe.maxHeartbeats 3000000 in
/-- One step of the server, which makes exactly one system call. -/
mp def stepR (r : &mut Root) requires RootInv r ensures RootInv r' : Unit := do
  if r.out.pos < r.out.len then writeOut (&mut r)
  else if r.log.pos < r.log.len then writeLog (&mut r)
  else if r.closing then
    let _ := hExit 0
  else serveNext (&mut r)

set_option maxRecDepth 8192 in
mp program httpd (root : Root) init initR step stepR invariant RootInv

end Httpd
