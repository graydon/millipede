module

public import Millipede.Meta.Label
meta import Millipede.Meta.Label

@[expose] public section

/-!
# Tests of labels on the fields of nested structures

The input buffer `Buf cap` declares its bytes untrusted and leaves its length and its end flag
unlabelled, so they are trusted. The root `Root` holds a `Buf 64` beside a trusted counter, and the
labels of the buffer's fields hold inside the root. `Buf.fill` is generic over the capacity and is
checked at `Buf` as it is defined; `step` passes `&mut r.inb` to it and cites its derivation at the
capacity 64, and the program `nprog` cites `step`'s.

A root built around a buffer keeps the buffer's labels.

The tests reject a step that stores an input byte in the counter, one that writes an input byte
into the unlabelled length of the nested buffer, one that exits on an input byte, a function that
copies an input byte from a buffer parameter into the root, and a root built with an input byte
as its counter. With `mp.flow.seedBug 4` the
checker gives every field it reads the least label, and the kernel rejects the derivation.
-/

namespace Millipede.Tests.LabelsNested

open Millipede Millipede.Flow

set_option mp.autoSafe false
set_option mp.autoSpec false

mp extern "read" nRead (fd : UInt64) (buf : &mut [U8]) : UInt64
mp extern "write" nWrite (fd : UInt64) (buf : &[U8]) : UInt64
mp extern noreturn "exit" nExit (code : UInt64) : UInt64
mp extern c "c_split" nSplit (a : UInt64) (hi : &mut UInt64) : UInt64

/-- The policy: `read` returns a trusted count and untrusted bytes, the C function `c_split`
returns a trusted first word and an untrusted second word, and every extern is a trusted sink. -/
def npol : Policy Integ where
  ext s := match s with
    | "read" | "c_split" => ⟨.trusted, .trusted, .untrusted⟩
    | _ => ⟨.trusted, .trusted, .trusted⟩

mp policy npol

/-- An input buffer whose bytes a client chooses. Its length is the sum of the counts `read`
returned, and its end flag says that `read` returned 0. -/
structure Buf (cap : Nat) where
  bytes : Sec .untrusted (Arr UInt8 cap)
  len : UInt64
  eof : Bool
deriving Data

section
variable (cap : Nat) (hcap : cap < 2 ^ 32)
include hcap

/-- Read once into the free space, and record the end of the input at a count of 0. -/
mp def Buf.fill (b : &mut Buf cap) : Unit := do
  let n := b.len.toUsize
  let k0 := nRead 0 (&mut b.bytes[n...<cap])
  let k := k0.toUsize
  if k == 0 || k > cap - n then
    b.eof := true
  else
    b.len := (n + k).toUInt64

end

/-- The root: an input buffer and the number of reads. -/
structure Root where
  inb : Buf 64
  count : UInt64
deriving Data

/-- The initial root. -/
mp def rInit : Root := { inb := { bytes := Vector.replicate 64 0, len := 0, eof := false }, count := 0 }

/-- Read until the input ends, and then exit. -/
mp def step (r : &mut Root) : Unit := do
  if r.inb.eof then
    let _ := nExit 0
  else
    Buf.fill (&mut r.inb)
    r.count := r.count +% 1

mp program nprog (root : Root) init rInit step step

-- `step` cites the derivation of the generic `Buf.fill` at `Buf 64`, and the program cites `step`'s.
open Lean in
run_cmd do
  let uses (n c : Name) : Elab.Command.CommandElabM Bool := do
    let some v := ((← getEnv).find? n).bind (·.value? (allowOpaque := true))
      | throwError "no {n}"
    return v.getUsedConstants.contains c
  for (n, c) in [(``step.flows, ``Buf.fill.flows), (``nprog.flows_step, ``step.flows)] do
    unless ← uses n c do throwError "`{n}` does not cite `{c}`"

/-- The theorem of the program: two runs whose oracles agree on everything but the bytes `read`
delivers keep the same counter and the same length and end flag of the buffer. -/
example (oracle₁ oracle₂ : Oracle) (horacle : OAgree .trusted npol oracle₁ oracle₂) (n : Nat)
    (hlog : nprog.elog [] oracle₁ n = nprog.elog [] oracle₂ n) :
    (nprog.run oracle₁ n).root.count = (nprog.run oracle₂ n).root.count ∧
      (nprog.run oracle₁ n).root.inb.len = (nprog.run oracle₂ n).root.inb.len := by
  rcases nprog.flow_sound .trusted oracle₁ oracle₂ horacle n with hd | ⟨_, hr, _⟩
  · exact absurd hlog hd.ne
  · exact ⟨hr.2.1 rfl, hr.1.2.1 rfl⟩

/-! ## Rejected flows -/

/-- error: field `count` of the parameter `r` has label Integ.untrusted when the function returns, above its declared label Integ.trusted; the data comes from field `bytes` of field `inb` of `r` -/
#guard_msgs in
/-- Stores an input byte in the counter. -/
mp def leakByte (r : &mut Root) : Unit := do
  r.count := r.inb.bytes[0].toUInt64

/-- error: field `inb.len` of the parameter `r` has label Integ.untrusted when the function returns, above its declared label Integ.trusted; the data comes from field `bytes` of field `inb` of `r` -/
#guard_msgs in
/-- Writes an input byte into the buffer's length. -/
mp def taintLen (r : &mut Root) : Unit := do
  r.inb.len := r.inb.bytes[0].toUInt64

/-- error: the extern "exit" is called under a test of data labelled Integ.untrusted, above its sink, which is labelled Integ.trusted; the data comes from field `bytes` of field `inb` of `r` -/
#guard_msgs in
/-- Exits when the first input byte is 0. -/
mp def exitOn (r : &mut Root) : Unit := do
  if r.inb.bytes[0] == 0 then
    let _ := nExit 0

/-- error: field `count` of the parameter `r` has label Integ.untrusted when the function returns, above its declared label Integ.trusted; the data comes from field `bytes` of `b` -/
#guard_msgs in
/-- Copies an input byte from a buffer parameter into the root. -/
mp def copyIn (b : &Buf 64) (r : &mut Root) : Unit := do
  r.count := b.bytes[1].toUInt64

/-- error: field `count` of the parameter `r` has label Integ.untrusted when the function returns, above its declared label Integ.trusted; the data comes from the bytes that extern "c_split" writes -/
#guard_msgs in
/-- Stores the second result word of `c_split`, which is untrusted, in the counter. -/
mp def storeHi (r : &mut Root) : Unit := do
  let mut hi : UInt64 := 0
  let _ := nSplit 1 (&mut hi)
  r.count := hi

/-- Stores the first result word of `c_split`, which is trusted, in the counter. -/
mp def storeLo (r : &mut Root) : Unit := do
  let mut hi : UInt64 := 0
  let lo := nSplit 1 (&mut hi)
  r.count := lo +% 0

/-- Copies the length of a buffer parameter into the root, which is trusted. -/
mp def copyLen (b : &Buf 64) (r : &mut Root) : Unit := do
  r.count := b.len

/-- Builds a root around a buffer, which keeps the buffer's labels. -/
mp def wrap (b : Buf 64) : Root := { inb := b, count := b.len }

/-- error: field `count` of the result of `wrapByte` has label Integ.untrusted when the function returns, above its declared label Integ.trusted; the data comes from field `bytes` of `b` -/
#guard_msgs in
/-- Builds a root whose counter is an input byte. -/
mp def wrapByte (b : Buf 64) : Root := { inb := b, count := b.bytes[0].toUInt64 }

/-! ## The seeded hole -/

/-- error: the kernel rejects the flow derivation that the checker built for `leakSeeded` -/
#guard_msgs in
set_option mp.flow.seedBug 4 in
/-- Stores an input byte in the counter, under a checker that forgets the labels of fields. -/
mp def leakSeeded (r : &mut Root) : Unit := do
  r.count := r.inb.bytes[0].toUInt64

end Millipede.Tests.LabelsNested
