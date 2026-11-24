module

public import Examples.Httpd.Bytes
meta import Examples.Httpd.Bytes

@[expose] public section

/-!
# What the server does, as Lean functions on byte lists

This module is the specification of the server. It mentions no Millipede code, and the parsers,
the router and the response writer are proved against it.

A request is a request line, header lines and an optional body. `reqLine` reads the request line,
which is a method, a space, a target, a space and a version, and `reqLine_ok_iff` restates what it
accepts as that grammar. `hdrLine` reads one header line, a name, a colon and a value, and keeps
the three headers the server uses, and `hdrs` reads the header lines up to the empty line. A
request that the server refuses gets an error status: 400 for a malformed request, 414 for a
target over 64 bytes, 505 for a version other than 1.0 and 1.1, 501 for a method other than GET,
HEAD and POST, 431 for a header block that does not fit the 1024 bytes of the input buffer, and
413 for a body that does not fit either.

`route` maps a target to one of the server's resources, `response` gives the bytes of a response
and `logLine` the line of the access log. `answer` puts them together: from the number of requests
answered before and the bytes the input buffer holds, it says whether more input is needed or
gives the response, the log line, the number of bytes the request used and whether the connection
closes after it.
-/

namespace Httpd

open Millipede

/-! ## Request line -/

/-- The methods the server tells apart. -/
inductive Method where
  | get
  | head
  | post
  | other
deriving DecidableEq, Repr, Data

/-- The method a token names. -/
def methodOf (m : List UInt8) : Method :=
  if m = bs "GET" then .get else if m = bs "HEAD" then .head else if m = bs "POST" then .post
  else .other

/-- A request line the server serves: its method, target and minor version (0 or 1). -/
structure ReqLine where
  method : Method
  target : List UInt8
  minor : Nat
deriving DecidableEq, Repr

/-- The longest target the server accepts. -/
def maxTarget : Nat := 64

/-- The version `HTTP/d.d`: the prefix, a digit, a dot and a digit. -/
def versionOk (v : List UInt8) : Bool :=
  v.length = 8 && v.take 5 = bs "HTTP/" && digit (v[5]?.getD 0) && v[6]?.getD 0 = 46 &&
    digit (v[7]?.getD 0)

/-- The request line `l`, without its line end. The method is the bytes before the first space
and must be a non-empty token; the target is the bytes up to the second space, a slash followed by
visible characters; the version follows the second space. A line of another shape is refused with
400, then a target over `maxTarget` bytes with 414, a version other than `HTTP/1.0` and `HTTP/1.1`
with 505, and a method other than GET, HEAD and POST with 501. -/
def reqLine (l : List UInt8) : Except Nat ReqLine :=
  let i := firstFrom l 0 (· == 32)
  let j := firstFrom l (i + 1) (· == 32)
  let m := l.take i
  let t := (l.take j).drop (i + 1)
  let v := l.drop (j + 1)
  if l.length ≤ j then .error 400
  else if m = [] ∨ !m.all tchar then .error 400
  else if t.head? ≠ some 47 ∨ !t.all vchar then .error 400
  else if !versionOk v then .error 400
  else if maxTarget < t.length then .error 414
  else if v[5]? ≠ some 49 ∨ (49 : UInt8) < v[7]?.getD 0 then .error 505
  else if methodOf m = .other then .error 501
  else .ok ⟨methodOf m, t, (v[7]?.getD 0).toNat - 48⟩

/-! ## Header lines -/

/-- What the header lines said: whether a `Host` header came, the `Content-Length`, and whether
`Connection` asked to close or to keep the connection. -/
structure Hdrs where
  host : Bool
  cl : Option Nat
  close : Bool
  keep : Bool
deriving DecidableEq, Repr

/-- No header yet. -/
def Hdrs.none : Hdrs := ⟨false, .none, false, false⟩

/-- The value of decimal digits. -/
def decVal (ds : List UInt8) : Nat := ds.foldl (fun n d => 10 * n + (d.toNat - 48)) 0

/-- `val` is the word `w`, in any case, followed by optional whitespace. -/
def isWord (val w : List UInt8) : Bool :=
  w.length ≤ val.length && (val.take w.length).map lower == w && (val.drop w.length).all ows

/-- The header line `l`, without its line end, read into what the lines before it said. The name
is the bytes before the first colon and must be a non-empty token, and the value, after optional
whitespace, holds no control character but the tab. The names `Host`, `Content-Length` and
`Connection` are compared without regard to case. A `Content-Length` is digits and optional
whitespace, comes at most once, and has at most nine digits, or the request is refused with 413.
A `Connection` value of `close` or `keep-alive` is recorded, and other headers are ignored. -/
def hdrLine (h : Hdrs) (l : List UInt8) : Except Nat Hdrs :=
  let c := firstFrom l 0 (· == 58)
  let name := (l.take c).map lower
  let v := firstFrom l (c + 1) (fun x => !ows x)
  let val := l.drop v
  if l.length ≤ c ∨ c = 0 then .error 400
  else if !(l.take c).all tchar then .error 400
  else if !(l.drop (c + 1)).all fchar then .error 400
  else if name = bs "host" then .ok { h with host := true }
  else if name = bs "content-length" then
    let d := firstFrom l v (fun x => !digit x)
    if d = v ∨ !(l.drop d).all ows ∨ h.cl.isSome then .error 400
    else if 9 < d - v then .error 413
    else .ok { h with cl := some (decVal ((l.take d).drop v)) }
  else if name = bs "connection" then
    if isWord val (bs "close") then .ok { h with close := true }
    else if isWord val (bs "keep-alive") then .ok { h with keep := true }
    else .ok h
  else .ok h

/-- The header lines at the front of `b`, each ended by CR LF, up to the empty line, read with at
most `n` lines. A CR that is not followed by LF, or input without the empty line, is refused with
400. -/
def hdrs : Nat → Hdrs → List UInt8 → Except Nat Hdrs
  | 0, _, _ => .error 400
  | n + 1, h, b =>
    let i := firstFrom b 0 (· == 13)
    if b.length ≤ i + 1 ∨ b[i + 1]? ≠ some 10 then .error 400
    else if i = 0 then .ok h
    else match hdrLine h (b.take i) with
      | .ok h' => hdrs n h' (b.drop (i + 2))
      | .error e => .error e

/-! ## Responses -/

/-- A line end. -/
def crlf : List UInt8 := [13, 10]

/-- The decimal digits of `n`, computed with at most `f` digits. -/
def decF : Nat → Nat → List UInt8
  | 0, _ => []
  | f + 1, n => (if n < 10 then [] else decF f (n / 10)) ++ [(48 + n % 10).toUInt8]

/-- The decimal digits of `n`. -/
def dec (n : Nat) : List UInt8 := decF 20 n

/-- The reason phrase of a status code. -/
def reason (code : Nat) : List UInt8 :=
  if code = 200 then bs "OK" else if code = 400 then bs "Bad Request"
  else if code = 404 then bs "Not Found" else if code = 405 then bs "Method Not Allowed"
  else if code = 413 then bs "Content Too Large" else if code = 414 then bs "URI Too Long"
  else if code = 431 then bs "Request Header Fields Too Large"
  else if code = 501 then bs "Not Implemented" else bs "HTTP Version Not Supported"

/-- The status line of a response. -/
def statusLine (code : Nat) : List UInt8 := bs "HTTP/1.1 " ++ dec code ++ bs " " ++ reason code ++ crlf

/-- A response: the status line, a `Content-Type` when there is a type, the `Content-Length` of
the body, an `Allow` header with 405, `Connection: close` when the connection closes, an empty
line, and the body unless the request was HEAD. -/
def response (code : Nat) (ctype body : List UInt8) (head close : Bool) : List UInt8 :=
  statusLine code ++ (if ctype = [] then [] else bs "Content-Type: " ++ ctype ++ crlf) ++
    bs "Content-Length: " ++ dec body.length ++ crlf ++
    (if code = 405 then bs "Allow: GET, HEAD" ++ crlf else []) ++
    (if close then bs "Connection: close" ++ crlf else []) ++ crlf ++ (if head then [] else body)

/-! ## Resources -/

/-- The body of the home page. -/
def indexBody : List UInt8 :=
  bs "<!doctype html>\n<html><head><title>millipede</title></head>\n<body><p>Hello from a server written in Millipede.</p></body></html>\n"

/-- The static resources: a path, a content type and a body each. -/
def resources : List (List UInt8 × List UInt8 × List UInt8) :=
  [(bs "/", bs "text/html", indexBody),
   (bs "/index.html", bs "text/html", indexBody),
   (bs "/hello.txt", bs "text/plain", bs "Hello, world!\n"),
   (bs "/style.css", bs "text/css", bs "body { font-family: sans-serif; }\n")]

/-- The path of a target: the bytes before the first `?`. -/
def path (t : List UInt8) : List UInt8 := t.take (firstFrom t 0 (· == 63))

/-- The status, content type and body of the answer to the request line `rl`, when `n` requests
were answered before it. `/count` is the one dynamic resource, whose body is the number of this
request. A resource answers GET and HEAD with 200 and POST with 405, and any other path is 404. -/
def serve (n : Nat) (rl : ReqLine) : Nat × List UInt8 × List UInt8 :=
  let p := path rl.target
  if p = bs "/count" then
    if rl.method = .post then (405, [], []) else (200, bs "text/plain", dec (n + 1) ++ [10])
  else match resources.find? (·.1 = p) with
    | some (_, ct, body) => if rl.method = .post then (405, [], []) else (200, ct, body)
    | none => (404, [], [])

/-! ## The access log -/

/-- The name of a method in the log, `-` when the request line was refused. -/
def methodName : Option Method → List UInt8
  | some .get => bs "GET"
  | some .head => bs "HEAD"
  | some .post => bs "POST"
  | _ => bs "-"

/-- The log line of the `k`-th request: its number, method, status and the length of the body
sent. -/
def logLine (k : Nat) (m : Option Method) (code len : Nat) : List UInt8 :=
  dec k ++ bs " " ++ methodName m ++ bs " " ++ dec code ++ bs " " ++ dec len ++ [10]

/-! ## A request in the input buffer -/

/-- The size of the input buffer, which bounds the header block and the body. -/
def inCap : Nat := 1024

/-- The first index at or after `lo` where the bytes `P` begin in `B`, or the length of `B`. -/
def firstSeq (B : List UInt8) (lo : Nat) (P : List UInt8) : Nat :=
  lo + (List.range (B.length - lo)).findIdx fun d => (B.drop (lo + d)).take P.length == P

/-- What the server does with the bytes `B` at the front of its input buffer, after answering `n`
requests. -/
inductive Answer where
  /-- No whole request is there yet. -/
  | more
  /-- Send the response `resp` and the log line `log`; the request used `used` bytes, and the
  connection closes after the response when `close`. -/
  | send (resp log : List UInt8) (used : Nat) (close : Bool)
deriving DecidableEq, Repr

/-- The answer to a refused request, which closes the connection. -/
def refuse (n : Nat) (m : Option Method) (code : Nat) : Answer :=
  .send (response code [] [] false true) (logLine (n + 1) m code 0) 0 true

/-- The answer to the bytes `B` after `n` requests. The header block ends at the first empty line,
and until it has come the server waits for more input, or refuses with 431 when the buffer is
full. The request line ends at the first CR, which must be followed by LF. A refused request line
or header line is answered with its status. An HTTP/1.1 request needs a `Host` header. The body has
the length `Content-Length` says, and the server waits for it, or refuses with 413 when it does not
fit the buffer. The connection closes after the response when `Connection: close` came, or when an
HTTP/1.0 request did not say `Connection: keep-alive`. -/
def answer (n : Nat) (B : List UInt8) : Answer :=
  let e := firstSeq B 0 [13, 10, 13, 10]
  if B.length ≤ e then (if inCap ≤ B.length then refuse n none 431 else .more)
  else
    let le := firstFrom B 0 (· == 13)
    match (if B[le + 1]? = some 10 then reqLine (B.take le) else .error 400) with
    | .error c => refuse n none c
    | .ok rl =>
      match hdrs inCap .none ((B.take (e + 4)).drop (le + 2)) with
      | .error c => refuse n (some rl.method) c
      | .ok h =>
        let used := e + 4 + h.cl.getD 0
        if rl.minor = 1 ∧ h.host = false then refuse n (some rl.method) 400
        else if inCap < used then refuse n (some rl.method) 413
        else if B.length < used then .more
        else
          let close := h.close || (rl.minor = 0 && !h.keep)
          let (code, ct, body) := serve n rl
          .send (response code ct body (rl.method = .head) close)
            (logLine (n + 1) (some rl.method) code (if rl.method = .head then 0 else body.length))
            used close

end Httpd

namespace Httpd
example : reqLine (bs "GET /a?b HTTP/1.1") = .ok ⟨.get, bs "/a?b", 1⟩ := rfl
example : reqLine (bs "GET /a HTTP/2.0") = .error 505 := rfl
example : reqLine (bs "BREW /a HTTP/1.0") = .error 501 := rfl
example : reqLine (bs "GET  /a HTTP/1.0") = .error 400 := rfl
example : answer 6 (bs "GET /count HTTP/1.1\r\nHost: a\r\n\r\nGET") =
  .send (bs "HTTP/1.1 200 OK\r\nContent-Type: text/plain\r\nContent-Length: 2\r\n\r\n7\n")
    (bs "7 GET 200 2\n") 32 false := rfl
example : answer 0 (bs "GET /x HTTP/1.0\r\n\r\n") =
  .send (bs "HTTP/1.1 404 Not Found\r\nContent-Length: 0\r\nConnection: close\r\n\r\n")
    (bs "1 GET 404 0\n") 19 true := rfl
example : hdrs 8 .none (bs "Host: x\r\nContent-Length: 12 \r\nconnection: Close\r\n\r\n") =
  .ok ⟨true, some 12, true, false⟩ := rfl
end Httpd
