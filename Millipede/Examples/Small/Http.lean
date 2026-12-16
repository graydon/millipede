module

public import Millipede.Examples.Small.Upper

/-!
# A minimal HTTP responder

`http` is a program that reads one HTTP request from standard input and answers it on standard
output. It parses the request line, which is a method, a space, a path, a space and the rest of
the line, and answers a `GET` of a path that starts with `/` with the status `200 OK` and a body
that repeats the path, and any other request with the status `400 Bad Request`. It exits with
status 0 after it answers, and with status 1 when the input ends before the request line does.

Each `step` reads one byte, so the parser is a machine whose state is the root: the part of the
request line being read, the bytes of the method and of the path so far, and whether either of
them was too long. The program uses the externs of `Millipede.Examples.Small.Upper`. Each function has
a normal form from its typed term, `respond` and `httpStep` with the root passed by reference, and
`mp def` proves its safety from its specification. `scripts/test-examples.sh` links the program
with `mp build`, and with gcc, and compares the executables' runs with those of
`scripts/examples/reference.py` on the requests of `scripts/examples/http`.
-/

set_option experimental.vcgen true

namespace Millipede.Examples

/-- The part of the request line that `http` is reading. This is data. -/
public inductive Part where
  /-- the method, up to the first space -/
  | method
  /-- the path, up to the second space -/
  | path
  /-- the rest of the line, up to the newline -/
  | rest
  deriving Data

/-- The longest method `http` holds, in bytes. -/
public abbrev methodMax : Nat := 8

/-- The longest path `http` holds, in bytes. -/
public abbrev pathMax : Nat := 64

/-- The root of `http`: the state of the parser of the request line. This is data. -/
public structure HttpRoot where
  /-- the part of the request line being read -/
  part : Part
  /-- the bytes of the method read so far -/
  method : Arr UInt8 methodMax
  /-- the number of bytes of the method read so far -/
  methodLen : usize
  /-- the bytes of the path read so far -/
  path : Arr UInt8 pathMax
  /-- the number of bytes of the path read so far -/
  pathLen : usize
  /-- whether the method or the path was longer than its buffer -/
  tooLong : Bool
  deriving Data

-- write the bytes of `text` to standard output
mp def writeText (text : &[UInt8]) : Unit := do
  for b in text do
    let _ := writeByte stdoutFd b.toUInt64

mp def respond (r : &HttpRoot) : Unit := do
  let get := r.methodLen == 3 && r.method[0] == 'G' && r.method[1] == 'E' && r.method[2] == 'T'
  if !r.tooLong && get && r.pathLen > 0 && r.path[0] == '/' then
    writeText (&"HTTP/1.0 200 OK\r\n\r\n")
    for i in 0...<min r.pathLen pathMax do
      let _ := writeByte stdoutFd r.path[i].toUInt64
    let _ := writeByte stdoutFd '\n'
  else
    writeText (&"HTTP/1.0 400 Bad Request\r\n\r\n")

public mp def httpInit (r : &mut HttpRoot) : Unit := do
  r.part := .method
  r.methodLen := 0
  r.pathLen := 0
  r.tooLong := false

public mp def httpStep (r : &mut HttpRoot) : Unit := do
  let c := readByte stdinFd
  if c ≥ endOfInput then
    writeText (&"HTTP/1.0 400 Bad Request\r\n\r\n")
    let _ := exit 1
  else
    let b := c.toUInt8
    match r.part with
    | .method =>
      if b == ' ' then
        r.part := .path
      else if r.methodLen < methodMax then
        r.method[r.methodLen] := b
        r.methodLen := r.methodLen + 1
      else
        r.tooLong := true
    | .path =>
      if b == ' ' then
        r.part := .rest
      else if r.pathLen < pathMax then
        r.path[r.pathLen] := b
        r.pathLen := r.pathLen + 1
      else
        r.tooLong := true
    | .rest =>
      if b == '\n' then
        respond (&r)
        let _ := exit 0

mp program http (root : HttpRoot) init httpInit step httpStep invariant fun _ => True

end Millipede.Examples

mp unit
