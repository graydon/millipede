module

public import Examples.Httpd.InBuf
public import Examples.Httpd.ReqLine
public import Examples.Httpd.Headers
public import Examples.Httpd.Response

@[expose] public section

/-!
# The server

The server serves one connection on standard input and output, as a server run from inetd does. The
root holds the input buffer of 1024 bytes, the output buffer of 512 bytes for the response, the
log buffer of 128 bytes for the access-log line, whether the connection closes after the
response being written, and the number of requests answered.

Each step makes one system call, or two when a write of the response fails and the step then
exits. While the response has bytes left to write, the step
writes them, and while the log line has, it writes them to descriptor 2. After a response that
closes the connection the step exits with 0. Otherwise `classify` reads the input: when it holds
a whole request, or one that must be refused, `apply` writes the response and the log line and
drops the request's bytes, and the step writes the first bytes of the response; when it does
not and the input has ended, the step exits with 0; and otherwise the step reads more input. A
failed write of the response exits with 1, and a failed write of the log line drops the rest of
the line.

The root records where `classify` stopped when it needed more input, so that a peer who sends one
byte per `read` cannot make each step examine the whole buffer again. The next search for the
end of the header block starts three bytes before the end of the input already searched, and
once the header block is complete the root holds the length of the whole request, so the steps
that read the rest of its body do not call `classify` until that length has arrived.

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

/-- `inCap`, the size of the input buffer, as a word. -/
def inCapW : UInt64 := inCap.toUInt64

/-- What `classify` decided: whether a request is there to answer (`send`) or more input is
needed, and for an answer its status, the method, the resource, whether it is a HEAD request,
whether the connection closes after it, and how many bytes of input it used. When more input is
needed, `seen` is where the next search for the end of the header block starts, and `used` is the
length the request needs when its header block is complete, or 0. -/
structure Dec where
  send : Bool
  code : UInt64
  meth : Method
  res : Res
  head : Bool
  close : Bool
  used : UInt64
  seen : UInt64
deriving Data

/-- More input is needed: the next search starts at `seen`, and the request needs `need` bytes. -/
mp def Dec.more (seen need : UInt64) : Dec :=
  { send := false, code := 0, meth := .other, res := .missing, head := false, close := false,
    used := need, seen := seen }

/-- Refuse the request with `code`, which closes the connection. -/
mp def Dec.refuse (code : UInt64) (meth : Method) : Dec :=
  { send := true, code := code, meth := meth, res := .missing, head := false, close := true,
    used := 0, seen := 0 }

/-- What to do with the bytes at the front of the input buffer, of which those before `start`
hold no end of the header block. The search for that end starts at `start`, so a step that read a
few more bytes examines only those. The request's header block ends at `hdrEnd`, its request line
at `lineEnd` with the LF at `lf`. -/
mp def classify (b : &InBuf 1024) (start : UInt64)
    requires InBuf.Inv b
    : Sec .untrusted Dec := do
  let n := b.len
  let ns := n.toUsize
  let st := if start <= n then start else 0
  let blank := st +% findEnd (&b.bytes[st.toUsize...<ns])
  if blank >= n then
    if n == inCapW then return Dec.refuse 431 .other
    return Dec.more (if n >= 3 then n - 3 else 0) 0
  if n -% blank < 4 then return Dec.more st 0
  let hdrEnd := blank +% 4
  let lineEnd := scan (&b.bytes[0...<ns]) 0 hdrEnd (.byte '\r') true
  let lf := lineEnd +% 1
  if lf >= hdrEnd || lf >= inCapW then return Dec.refuse 400 .other
  if b.bytes[lf.toUsize] != '\n' then return Dec.refuse 400 .other
  if lineEnd > n || hdrEnd > n then return Dec.refuse 400 .other
  let rl := parseReqLine (&b.bytes[0...<ns]) lineEnd
  if rl.status != 0 then return Dec.refuse rl.status .other
  if lf +% 1 > hdrEnd then return Dec.refuse 400 .other
  let h := parseHeaders (&b.bytes[0...<ns]) (lf +% 1) hdrEnd
  if h.status != 0 then return Dec.refuse h.status rl.meth
  if rl.minor == 1 && !h.host then return Dec.refuse 400 rl.meth
  let cl := if h.hasCl then h.cl else 0
  if cl > inCapW -% hdrEnd then return Dec.refuse 413 rl.meth
  let used := hdrEnd +% cl
  if n < used then return Dec.more blank used
  if rl.tlo > rl.thi || rl.thi > n then return Dec.refuse 400 .other
  let res := routeAt (&b.bytes[0...<ns]) rl.tlo rl.thi
  let close := h.close || (rl.minor == 0 && !h.keep)
  let code := if res == .missing then 404 else if rl.meth == .post then 405 else 200
  let sent := if code == 200 then res else .missing
  { send := true, code := code, meth := rl.meth, res := sent, head := rl.meth == .head,
    close := close, used := used, seen := 0 }

/-- The server's root. `seen` and `need` are what `classify` last returned when it needed more
input. -/
structure Root where
  inb : InBuf 1024
  out : OutBuf 512
  log : OutBuf 128
  closing : Bool
  count : UInt64
  seen : UInt64
  need : UInt64
deriving Data

/-- The root invariant: every buffer within its bounds. -/
def RootInv (r : Root) : Prop := InBuf.Inv r.inb ∧ OutBuf.Inv r.out ∧ OutBuf.Inv r.log

/-- The initial root. -/
mp def initR ensures RootInv result : Root :=
  { inb := InBuf.new, out := OutBuf.new, log := OutBuf.new, closing := false, count := 0,
    seen := 0, need := 0 }

/-- Answer as `d` says: write the response and the log line, drop the request's bytes, and record
whether the connection closes. -/
mp def apply (r : &mut Root) (d : &Dec)
    requires RootInv r
    ensures RootInv r' : Unit := do
  r.count := r.count +% 1
  respond (&mut r.out) d.code d.res d.head d.close r.count
  let blen := if d.head then 0 else bodyLen d.res r.count
  putLog (&mut r.log) r.count d.meth d.code blen
  let u := if d.used <= r.inb.len then d.used else 0
  InBuf.consume (&mut r.inb) u
  r.closing := d.close

/-- Write the response's next bytes, and exit with 1 when the write fails. -/
mp def writeOut (r : &mut Root)
    requires RootInv r
    ensures RootInv r' : Unit := do
  let ok := OutBuf.flush (&mut r.out) 1
  if !ok then
    let _ := hExit 1

/-- Write the log line's next bytes, and drop the rest of the line when the write fails. -/
mp def writeLog (r : &mut Root)
    requires RootInv r
    ensures RootInv r' : Unit := do
  let ok := OutBuf.flush (&mut r.log) 2
  if !ok then r.log.pos := r.log.len

/-- Exit at the end of the input, or read more input. -/
mp def readMore (r : &mut Root)
    requires RootInv r
    ensures RootInv r' : Unit := do
  if r.inb.eof then
    let _ := hExit 0
  else
    InBuf.fill (&mut r.inb)

/-- Answer the request at the front of the input and write the response's first bytes, or exit
at the end of the input, or read more input. While the input is shorter than a request whose
header block is complete, the step reads without classifying again. -/
mp def serveNext (r : &mut Root)
    requires RootInv r
    ensures RootInv r' : Unit := do
  if r.inb.len < r.need then readMore (&mut r)
  else
    let d := classify (&r.inb) r.seen
    if d.send then
      r.seen := 0
      r.need := 0
      apply (&mut r) (&d)
      writeOut (&mut r)
    else
      r.seen := d.seen
      r.need := d.used
      readMore (&mut r)

/-- One step of the server, which makes one system call, or a failed write of the response and
`exit`. -/
mp def stepR (r : &mut Root)
    requires RootInv r
    ensures RootInv r' : Unit := do
  if r.out.pos < r.out.len then writeOut (&mut r)
  else if r.log.pos < r.log.len then writeLog (&mut r)
  else if r.closing then
    let _ := hExit 0
  else serveNext (&mut r)

end Httpd
