module

public import Examples.Httpd.Amplify
meta import Examples.Httpd.Amplify
import all Examples.Httpd.Server
import all Examples.Httpd.Main

@[expose] public section

/-!
# The server's work per byte

A peer that delivers one byte per `read` must not make each step of the server examine the whole
input buffer again. This suite runs the server under an oracle that delivers a request one byte per
`read` and accepts every `write` whole, and counts the steps that the source semantics takes under
`X64.costModel` until the server exits, plus the kernel's declared cost of the calls made. It does
so for a request of 1024 bytes without a body, for one whose body follows a header block of 1000
bytes, and for one whose header block is made of lines of 5 bytes. A fourth run delivers 37 short
requests in one `read`, so that every request after the first waits in the buffer while those before
it are answered. The suite checks that the steps stay within `A` steps per byte moved and `C` per
extern call for the constants of `Httpd.ampA` and `Httpd.ampC`, and that a server that searches the
input from its start in every step, as it would if `serveNext` dropped where `classify` stopped,
exceeds them.
-/

namespace Httpd.AmplifyTest

open Millipede

/-- A padding header line of `k + 12` bytes. -/
def pad (i k : Nat) : String :=
  "X-Pad-" ++ toString (10 + i) ++ ": " ++ String.ofList (List.replicate k 'a') ++ "\r\n"

/-- A request of exactly 1024 bytes: a request line, `Host`, eleven padding headers of 84 bytes
and one of 73 bytes, and the empty line. -/
def request : List UInt8 :=
  ("GET / HTTP/1.1\r\nHost: x\r\n" ++ String.join ((List.range 11).map (pad · 72)) ++ pad 11 61 ++
    "\r\n").toUTF8.toList

/-- A request of 1024 bytes whose header block of 1000 bytes announces a body of 24 bytes, so
that the server decides on the request when its header block is complete and answers it when the
body is. -/
def requestBody : List UInt8 :=
  ("GET / HTTP/1.1\r\nHost: x\r\nContent-Length: 24\r\n" ++
    String.join ((List.range 11).map (pad · 72)) ++ pad 11 17 ++ "\r\n" ++
    String.ofList (List.replicate 24 'b')).toUTF8.toList

/-- A request of 947 bytes whose header block of 946 bytes holds 180 header lines of 5 bytes and
announces a body of one byte, so that each byte of the block costs the parser the most. -/
def requestLines : List UInt8 :=
  ("GET / HTTP/1.1\r\nHost: x\r\nContent-Length: 1\r\n" ++
    String.join (List.replicate 180 "a:b\r\n") ++ "\r\nb").toUTF8.toList

/-- 37 requests of 27 bytes, the shortest that keep the connection open, one after another. -/
def pipeline : List UInt8 :=
  (List.replicate 37 "GET / HTTP/1.1\r\nHost: x\r\n\r\n".toUTF8.toList).flatten

#guard request.length == 1024 && requestBody.length == 1024 && requestLines.length == 947 &&
  pipeline.length == 999

/-- Delivers `input` one byte per `read`, then the end of the input, and accepts every `write`
whole. -/
def trickle (input : List UInt8) : Oracle where
  answer h c :=
    if c.sym = "read" then
      let k := (h.filter (·.sym = "read")).length
      match input[k]? with
      | some b => ⟨1, [[b]], 0⟩
      | none => ⟨0, [], 0⟩
    else ⟨(c.bytesIn.headD []).length.toUInt64, [], 0⟩

/-- Delivers `input` in reads as large as the free space of the buffer, then the end of the input,
and accepts every `write` whole. Every request after the first waits in the buffer while those
before it are answered. -/
def burst (input : List UInt8) : Oracle where
  answer h c :=
    if c.sym = "read" then
      let k := ((h.filter (·.sym = "read")).map (·.result.toNat)).sum
      let chunk := (input.drop k).take (c.outCaps.headD 0)
      if chunk.isEmpty then ⟨0, [], 0⟩ else ⟨chunk.length.toUInt64, [chunk], 0⟩
    else ⟨(c.bytesIn.headD []).length.toUInt64, [], 0⟩

/-- The root and world after `init` and `n` reactor steps, the steps of those begun before
`exit`, and whether after each of them the steps so far were within `A` per byte moved and `C`
per call. It runs the steps one after another, so it takes time linear in `n`, unlike
`Program.liveSteps`, which runs the program again for each step. -/
def drive (p : Program) (oracle : Oracle) (costModel : CostModel) (A C : Nat) :
    Nat → p.State.carrier × World × Nat × Bool
  | 0 => let r := p.init.denote oracle .nil .nil World.init; (r.1, r.2, 0, true)
  | n + 1 =>
    let (s, w, t, ok) := drive p oracle costModel A C n
    if w.halted then (s, w, t, ok)
    else
      let r := p.step.exec oracle .nil costModel .nil p.stepHb (.cons s .nil) w
      let t' := t + r.steps
      (r.val, r.world, t',
        ok && t' + costModel.sys.trace r.world.events ≤ A * bytesMoved r.world.events + C * r.world.events.length)

/-- Whether the steps stayed within `ampA` per byte moved and `ampC` per call after each of the
first `n` reactor steps. -/
def within (p : Program) (oracle : Oracle) (n : Nat) : Bool := (drive p oracle X64.costModel ampA ampC n).2.2.2

/-- The steps taken in the first `n` reactor steps, the bytes moved and the calls made. -/
def totals (p : Program) (oracle : Oracle) (n : Nat) : Nat × Nat × Nat :=
  let (_, w, t, _) := drive p oracle X64.costModel 0 0 n
  (t, bytesMoved w.events, w.events.length)

open Std.WP
set_option experimental.vcgen true
set_option mp.autoSafe false

/-- The seeded bug: `serveNext` searching the input from its start in every step. -/
mp def serveNextOld (r : &mut Root)
    requires RootInv r
    ensures RootInv r' : Unit := do
  let d := classify (&r.inb.bytes[r.inb.start.toUsize...<r.inb.len.toUsize]) 0
  if d.send then serveDec (&mut r) (&d)
  else readMore (&mut r)

/-- The step with the seeded bug. -/
mp def stepROld (r : &mut Root)
    requires RootInv r
    ensures RootInv r' : Unit := do
  if r.out.pos < r.out.len then writeOut (&mut r)
  else if r.log.pos < r.log.len then writeLog (&mut r)
  else if r.closing then
    let _ := hExit 0
  else serveNextOld (&mut r)

mp program httpdOld (root : Root) init initR step stepROld


-- `drive` counts what `Program.liveSteps` counts, on a short run.
#guard (drive httpd (trickle request) X64.costModel 0 0 12).2.2.1 == httpd.liveSteps (trickle request) X64.costModel 12

-- All 37 requests of the pipeline are answered.
#guard (((drive httpd (burst pipeline) X64.costModel 0 0 200).2.1.events.filter (·.sym = "write")).length ==
  2 * 37)

-- The step that answers the first request of the pipeline takes between 9,000 and `ampA` steps
-- for each of the request's 27 bytes, so the request's own bytes pay for it with little to spare.
#guard (fun d => 27 * 9000 < d && d < 27 * ampA)
  ((drive httpd (burst pipeline) X64.costModel 0 0 2).2.2.1 - (drive httpd (burst pipeline) X64.costModel 0 0 1).2.2.1)

-- Each request is answered with 200, after 1024 reads, two writes, the end of the input and `exit`.
#guard ((drive httpd (trickle request) X64.costModel 0 0 1100).2.1.events.map (·.sym)).length == 1028
#guard ((drive httpd (trickle request) X64.costModel 0 0 1100).2.1.events[1024]?.map
  (·.bytesIn.headD [] |>.take 12)) == some "HTTP/1.1 200".toUTF8.toList
#guard ((drive httpd (trickle requestBody) X64.costModel 0 0 1100).2.1.events[1024]?.map
  (·.bytesIn.headD [] |>.take 12)) == some "HTTP/1.1 200".toUTF8.toList

-- The server stays within the bound after every step, and the seeded bug exceeds it within 300
-- steps.
#guard within httpd (trickle request) 1100
#guard within httpd (trickle requestBody) 1100
#guard within httpd (trickle requestLines) 1000
#guard within httpd (burst pipeline) 200
#guard !within httpdOld (trickle request) 300

end Httpd.AmplifyTest
