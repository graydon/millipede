import Examples.Httpd.Content
import Examples.Httpd.Decimal

/-!
# The response writer and the access log

`respond o code res head close n` writes a whole response into the output buffer `o`, which it
first empties: the status line of `code`, a `Content-Type` and the body of the resource `res`
(numbered as `routeAt` numbers them, 4 for none), the `Content-Length`, an `Allow` header with
405, `Connection: close` when `close`, and the empty line, with the body left out for HEAD. The
body of the counter is the decimal number `n` and a line end. `putLog` writes the access-log line
of a request into the log buffer.

Each piece is appended with `OutBuf.put`, which appends only what fits. A response is at most
278 bytes and a log line at most 68, so with buffers of 512 and 128 bytes every piece fits, though
no contract states it yet.
-/

namespace Httpd

open Millipede Millipede.Format Std.WP

mp policy httpdPol

set_option experimental.vcgen true

/-- The status line of `code`. -/
mp def putStatus (o : &mut OutBuf 512) (code : UInt64)
    requires OutBuf.Inv o
    ensures OutBuf.Inv o' ∧ o'.pos = o.pos : Unit := do
  if code == 200 then
    let t := s200
    OutBuf.putArr (&mut o) (&t)
  else if code == 400 then
    let t := s400
    OutBuf.putArr (&mut o) (&t)
  else if code == 404 then
    let t := s404
    OutBuf.putArr (&mut o) (&t)
  else if code == 405 then
    let t := s405
    OutBuf.putArr (&mut o) (&t)
  else if code == 413 then
    let t := s413
    OutBuf.putArr (&mut o) (&t)
  else if code == 414 then
    let t := s414
    OutBuf.putArr (&mut o) (&t)
  else if code == 431 then
    let t := s431
    OutBuf.putArr (&mut o) (&t)
  else if code == 501 then
    let t := s501
    OutBuf.putArr (&mut o) (&t)
  else
    let t := s505
    OutBuf.putArr (&mut o) (&t)

/-- The `Content-Type` line of the resource `res`, or nothing when it is 4. -/
mp def putType (o : &mut OutBuf 512) (res : UInt64)
    requires OutBuf.Inv o
    ensures OutBuf.Inv o' ∧ o'.pos = o.pos : Unit := do
  if res < 4 then
    let h := hType
    OutBuf.putArr (&mut o) (&h)
    if res == 0 then
      let t := cHtml
      OutBuf.putArr (&mut o) (&t)
    else if res == 2 then
      let t := cCss
      OutBuf.putArr (&mut o) (&t)
    else
      let t := cPlain
      OutBuf.putArr (&mut o) (&t)
    let c := tCrlf
    OutBuf.putArr (&mut o) (&c)

/-- The length of the body of the resource `res`, where the counter's body is `n` and a line end. -/
mp def bodyLen (res n : UInt64) : UInt64 :=
  if res == 0 then 129 else if res == 1 then 14 else if res == 2 then 34
  else if res == 3 then decLen n +% 1 else 0

/-- The body of the resource `res`. -/
mp def putBody (o : &mut OutBuf 512) (res n : UInt64)
    requires OutBuf.Inv o
    ensures OutBuf.Inv o' ∧ o'.pos = o.pos : Unit := do
  if res == 0 then
    let b := bIndex
    OutBuf.putArr (&mut o) (&b)
  else if res == 1 then
    let b := bHello
    OutBuf.putArr (&mut o) (&b)
  else if res == 2 then
    let b := bStyle
    OutBuf.putArr (&mut o) (&b)
  else if res == 3 then
    OutBuf.putDec (&mut o) n
    OutBuf.put1 (&mut o) 10

/-- A whole response, written into the emptied buffer `o`. -/
mp def respond (o : &mut OutBuf 512) (code res : UInt64) (head close : Bool) (n : UInt64)
    requires OutBuf.Inv o
    ensures OutBuf.Inv o' ∧ o'.pos = 0 : Unit := do
  OutBuf.clear (&mut o)
  putStatus (&mut o) code
  putType (&mut o) res
  let h := hLength
  OutBuf.putArr (&mut o) (&h)
  OutBuf.putDec (&mut o) (bodyLen res n)
  let c := tCrlf
  OutBuf.putArr (&mut o) (&c)
  if code == 405 then
    let a := hAllow
    OutBuf.putArr (&mut o) (&a)
  if close then
    let x := hClose
    OutBuf.putArr (&mut o) (&x)
  OutBuf.putArr (&mut o) (&c)
  if !head then putBody (&mut o) res n

/-- The log line of the `k`-th request: its number, the method (by its number, 3 for none), the
status and the length of the body sent, written into the emptied log buffer `l`. -/
mp def putLog (l : &mut OutBuf 128) (k meth code len : UInt64) requires OutBuf.Inv l
    ensures OutBuf.Inv l' ∧ l'.pos = 0 : Unit := do
  OutBuf.clear (&mut l)
  OutBuf.putDec (&mut l) k
  OutBuf.put1 (&mut l) 32
  if meth == 0 then
    let t := mGet
    OutBuf.putArr (&mut l) (&t)
  else if meth == 1 then
    let t := mHead
    OutBuf.putArr (&mut l) (&t)
  else if meth == 2 then
    let t := mPost
    OutBuf.putArr (&mut l) (&t)
  else
    let t := mNone
    OutBuf.putArr (&mut l) (&t)
  OutBuf.put1 (&mut l) 32
  OutBuf.putDec (&mut l) code
  OutBuf.put1 (&mut l) 32
  OutBuf.putDec (&mut l) len
  OutBuf.put1 (&mut l) 10

end Httpd
