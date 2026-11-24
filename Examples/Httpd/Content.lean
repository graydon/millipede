module

public import Examples.Httpd.Spec
public import Examples.Httpd.Text
meta import Examples.Httpd.Spec
meta import Examples.Httpd.Text

@[expose] public section

/-!
# The server's resources and constant text

The resources are compiled into the program: each path, content type and body is an `mp_text`
constant, which `n.bytes` ties to the specification's `resources`. `routeAt` maps the path of a
target, the bytes before the first `?`, to a resource `Res`: the home page, which has two paths,
`/hello.txt`, `/style.css`, the request counter `/count`, or `missing` when no resource has the
path.
-/

namespace Httpd

open Millipede Millipede.Format Std.WP

mp policy httpdPol

set_option experimental.vcgen true
set_option maxRecDepth 16384

/-! ## Status lines and headers -/

mp_text s200 := "HTTP/1.1 200 OK\r\n"
mp_text s400 := "HTTP/1.1 400 Bad Request\r\n"
mp_text s404 := "HTTP/1.1 404 Not Found\r\n"
mp_text s405 := "HTTP/1.1 405 Method Not Allowed\r\n"
mp_text s413 := "HTTP/1.1 413 Content Too Large\r\n"
mp_text s414 := "HTTP/1.1 414 URI Too Long\r\n"
mp_text s431 := "HTTP/1.1 431 Request Header Fields Too Large\r\n"
mp_text s501 := "HTTP/1.1 501 Not Implemented\r\n"
mp_text s505 := "HTTP/1.1 505 HTTP Version Not Supported\r\n"
mp_text hType := "Content-Type: "
mp_text hLength := "Content-Length: "
mp_text hAllow := "Allow: GET, HEAD\r\n"
mp_text hClose := "Connection: close\r\n"
mp_text tCrlf := "\r\n"

/-! ## Resources -/

mp_text pRoot := "/"
mp_text pIndex := "/index.html"
mp_text pHello := "/hello.txt"
mp_text pStyle := "/style.css"
mp_text pCount := "/count"
mp_text cHtml := "text/html"
mp_text cPlain := "text/plain"
mp_text cCss := "text/css"
mp_text bIndex := "<!doctype html>\n<html><head><title>millipede</title></head>\n<body><p>Hello from a server written in Millipede.</p></body></html>\n"
mp_text bHello := "Hello, world!\n"
mp_text bStyle := "body { font-family: sans-serif; }\n"

/-! ## The log, which writes `-` for the method of a refused request line -/

mp_text tDash := "-"

/-! ## Routing -/

/-- The server's resources. -/
inductive Res where
  | index
  | hello
  | style
  | count
  | missing
deriving Data

section
variable (N : Nat) (hN : N < 2 ^ 64)
include hN

/-- The resource that the path of the target in `[tlo, thi)` names. -/
mp def routeAt (s : &[UInt8; N]) (tlo thi : UInt64)
    requires tlo ≤ thi ∧ thi ≤ s.len
    : Res := do
  let q := scan (&s) tlo thi (.byte '?') true
  let n := q -% tlo
  if n == pRootLen && eqAt (&s) tlo (&pRoot) false then return .index
  if n == pIndexLen && eqAt (&s) tlo (&pIndex) false then return .index
  if n == pHelloLen && eqAt (&s) tlo (&pHello) false then return .hello
  if n == pStyleLen && eqAt (&s) tlo (&pStyle) false then return .style
  if n == pCountLen && eqAt (&s) tlo (&pCount) false then return .count
  .missing

end

end Httpd
