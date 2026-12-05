module

public import Examples.Httpd.Content
public import Examples.Httpd.Decimal
public import Examples.Httpd.ReqLine

@[expose] public section

/-!
# The response writer and the access log

`respond o code res head close n` writes a whole response into the output buffer `o`, which it
first empties: the status line of `code`, a `Content-Type` and the body of the resource `res`, the
`Content-Length`, an `Allow` header with 405, `Connection: close` when `close`, and the empty
line, with the body left out for HEAD. The body of the counter is the decimal number `n` and a
line end. `putLog` writes the access-log line of a request into the log buffer.

Each piece is appended with `emit`, which takes a constant text by value and appends it when it
fits. A response is at most 278 bytes and a log line at most 68, so with buffers of 512 and 128
bytes every piece fits, though no contract states it yet.
-/

namespace Httpd

open Millipede Millipede.Format Std.WP

mp policy httpdPol

set_option experimental.vcgen true

section
variable (cap : Nat) (hcap : cap < 2 ^ 32) (M : Nat) (hM : M < 2 ^ 32)
include hcap hM

/-- Append the text `a` when it fits. -/
mp def emit (o : &mut OutBuf cap) (a : Arr UInt8 M)
    requires o.Inv
    ensures o'.Inv ∧ o'.pos = o.pos : Unit :=
  OutBuf.putArr (&mut o) (&a)

end

/-- The status line of `code`. -/
mp def putStatus (o : &mut OutBuf 512) (code : UInt64)
    requires o.Inv
    ensures o'.Inv ∧ o'.pos = o.pos : Unit := do
  match code with
  | 200 => emit (&mut o) s200
  | 400 => emit (&mut o) s400
  | 404 => emit (&mut o) s404
  | 405 => emit (&mut o) s405
  | 413 => emit (&mut o) s413
  | 414 => emit (&mut o) s414
  | 431 => emit (&mut o) s431
  | 501 => emit (&mut o) s501
  | _ => emit (&mut o) s505

/-- The `Content-Type` line of the resource `res`, or nothing when there is none. -/
mp def putType (o : &mut OutBuf 512) (res : Res)
    requires o.Inv
    ensures o'.Inv ∧ o'.pos = o.pos : Unit := do
  if res != .missing then
    emit (&mut o) hType
    match res with
    | .index => emit (&mut o) cHtml
    | .style => emit (&mut o) cCss
    | _ => emit (&mut o) cPlain
    emit (&mut o) tCrlf

set_option mp.autoSpec false in
/-- The length of the body of the resource `res`, where the counter's body is `n` and a line end. -/
mp def inline bodyLen (res : Res) (n : UInt64) ensures result ≤ 200 : UInt64 :=
  match res with
  | .index => bIndexLen
  | .hello => bHelloLen
  | .style => bStyleLen
  | .count => decLen n +% 1
  | .missing => 0

mp prove bodyLen.spec := by
  mp_auto [bIndexLen, bHelloLen, bStyleLen]

/-- The body of the resource `res`. -/
mp def putBody (o : &mut OutBuf 512) (res : Res) (n : UInt64)
    requires o.Inv
    ensures o'.Inv ∧ o'.pos = o.pos : Unit := do
  match res with
  | .index => emit (&mut o) bIndex
  | .hello => emit (&mut o) bHello
  | .style => emit (&mut o) bStyle
  | .count =>
    OutBuf.putDec (&mut o) n
    OutBuf.put1 (&mut o) '\n'
  | .missing => ()

/-- A whole response, written into the emptied buffer `o`. -/
mp def respond (o : &mut OutBuf 512) (code : UInt64) (res : Res) (head close : Bool) (n : UInt64)
    requires o.Inv
    ensures o'.Inv ∧ o'.pos = 0 : Unit := do
  OutBuf.clear (&mut o)
  putStatus (&mut o) code
  putType (&mut o) res
  emit (&mut o) hLength
  OutBuf.putDec (&mut o) (bodyLen res n)
  emit (&mut o) tCrlf
  if code == 405 then emit (&mut o) hAllow
  if close then emit (&mut o) hClose
  emit (&mut o) tCrlf
  if !head then putBody (&mut o) res n

/-- The log line of the `k`-th request: its number, the method, the status and the length of the
body sent, written into the emptied log buffer `l`. A refused request line has no method. -/
mp def putLog (l : &mut OutBuf 128) (k : UInt64) (meth : Method) (code len : UInt64)
    requires l.Inv
    ensures l'.Inv ∧ l'.pos = 0 : Unit := do
  OutBuf.clear (&mut l)
  OutBuf.putDec (&mut l) k
  OutBuf.put1 (&mut l) ' '
  match meth with
  | .get => emit (&mut l) tGET
  | .head => emit (&mut l) tHEAD
  | .post => emit (&mut l) tPOST
  | .other => emit (&mut l) tDash
  OutBuf.put1 (&mut l) ' '
  OutBuf.putDec (&mut l) code
  OutBuf.put1 (&mut l) ' '
  OutBuf.putDec (&mut l) len
  OutBuf.put1 (&mut l) '\n'

end Httpd
