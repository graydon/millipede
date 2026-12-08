module

public import Millipede.Examples.Upper

/-!
# A minimal HTTP responder

`http` is a program that reads one HTTP request from standard input and answers it on standard
output. It parses the request line, which is a method, a space, a path, a space and the rest of
the line, and answers a `GET` of a path that starts with `/` with the status `200 OK` and a body
that repeats the path, and any other request with the status `400 Bad Request`. It exits with
status 0 after it answers, and with status 1 when the input ends before the request line does.

Each `step` reads one byte, so the parser is a machine whose state is the root: the part of the
request line being read, the bytes of the method and of the path so far, and whether either of
them was too long. The program uses the externs of `Millipede.Examples.Upper`. `writeOk` and
`writeBad` have normal forms, from their typed terms, and `mp def` proves their safety from their
specifications; it proves the safety of `respond` and `httpStep`, which take the root by
reference, by evaluating their Core terms against every oracle. `scripts/test-examples.sh` links the program with `mp build`, and with gcc, and compares
the executables' runs with those of `scripts/examples/reference.py` on the requests of
`scripts/examples/http`.
-/

set_option experimental.vcgen true

namespace Millipede.Examples

/-- The root of `http`: the state of the parser of the request line. This is data. -/
public structure HttpRoot where
  /-- the part of the request line being read: 0 the method, 1 the path, 2 the rest -/
  part : UInt64
  /-- the bytes of the method read so far -/
  method : Arr UInt8 8
  /-- the number of bytes of the method read so far -/
  methodLen : usize
  /-- the bytes of the path read so far -/
  path : Arr UInt8 64
  /-- the number of bytes of the path read so far -/
  pathLen : usize
  /-- whether the method or the path was longer than its buffer -/
  tooLong : Bool
  deriving Data

mp def writeOk (unused : UInt64) : Unit := do
  let text : Arr UInt8 19 :=
    #v['H', 'T', 'T', 'P', '/', '1', '.', '0', ' ', '2', '0', '0', ' ', 'O', 'K', '\r', '\n',
      '\r', '\n']
  for i in 0...<19 do
    let _ := writeByte 1 text[i].toUInt64

mp def writeBad (unused : UInt64) : Unit := do
  let text : Arr UInt8 28 :=
    #v['H', 'T', 'T', 'P', '/', '1', '.', '0', ' ', '4', '0', '0', ' ', 'B', 'a', 'd', ' ', 'R',
      'e', 'q', 'u', 'e', 's', 't', '\r', '\n', '\r', '\n']
  for i in 0...<28 do
    let _ := writeByte 1 text[i].toUInt64

mp def respond (r : &HttpRoot) : Unit := do
  let get := r.methodLen == 3 && r.method[0] == 'G' && r.method[1] == 'E' && r.method[2] == 'T'
  if !r.tooLong && get && r.pathLen > 0 && r.path[0] == '/' then
    let _ := writeOk 0
    for i in 0...<min r.pathLen 64 do
      let _ := writeByte 1 r.path[i].toUInt64
    let _ := writeByte 1 10
  else
    let _ := writeBad 0

mp def httpInit (r : &mut HttpRoot) : Unit := do
  r.part := 0
  r.methodLen := 0
  r.pathLen := 0
  r.tooLong := false

mp def httpStep (r : &mut HttpRoot) : Unit := do
  let c := readByte 0
  if c > 255 then
    let _ := writeBad 0
    let _ := exit 1
  else
    let b := c.toUInt8
    if r.part == 0 then
      if b == ' ' then
        r.part := 1
      else if r.methodLen < 8 then
        r.method[r.methodLen] := b
        r.methodLen := r.methodLen + 1
      else
        r.tooLong := true
    else if r.part == 1 then
      if b == ' ' then
        r.part := 2
      else if r.pathLen < 64 then
        r.path[r.pathLen] := b
        r.pathLen := r.pathLen + 1
      else
        r.tooLong := true
    else if b == '\n' then
      let _ := respond (&r)
      let _ := exit 0

mp program http (root : HttpRoot) init httpInit step httpStep invariant fun _ => True

end Millipede.Examples

mp unit
