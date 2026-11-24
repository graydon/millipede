import Examples.Httpd.Spec
import Examples.Httpd.Text

/-!
# The server's resources and constant text

The resources are compiled into the program: each path, content type and body is an `mp_text`
constant, which `n.bytes` ties to the specification's `resources`. `routeAt` maps the path of a
target, the bytes before the first `?`, to the number of a resource: 0 for the home page, which
has two paths, 1 for `/hello.txt`, 2 for `/style.css`, 3 for the request counter `/count` and 4
when no resource has the path.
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

/-! ## The log -/

mp_text mGet := "GET"
mp_text mHead := "HEAD"
mp_text mPost := "POST"
mp_text mNone := "-"

section
variable (N : Nat) (hN : N < 2 ^ 64)
include hN

/-- The resource that the path of the target in `[tlo, thi)` names: 0 the home page, 1
`/hello.txt`, 2 `/style.css`, 3 the counter, 4 none. -/
mp def routeAt (s : &[UInt8; N]) (tlo thi : UInt64)
    requires tlo.toNat ≤ thi.toNat ∧ thi.toNat ≤ s.len.toNat : UInt64 := do
  let q := scan (&s) tlo thi 63 true
  let n := q -% tlo
  let a := pRoot
  let b := pIndex
  let c := pHello
  let d := pStyle
  let e := pCount
  if n == 1 && eqAt (&s) tlo (&a[0..1]) false then return 0
  if n == 11 && eqAt (&s) tlo (&b[0..11]) false then return 0
  if n == 10 && eqAt (&s) tlo (&c[0..10]) false then return 1
  if n == 10 && eqAt (&s) tlo (&d[0..10]) false then return 2
  if n == 6 && eqAt (&s) tlo (&e[0..6]) false then return 3
  4

end

end Httpd
