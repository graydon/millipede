module

public import Millipede.Examples.Features.WireA

/-!
# A serialiser of DNS-style responses across modules: the responses

The functions of this module write whole responses with the field serialisers of
`Millipede.Examples.Features.WireA`, which they see only through their declarations. A response is a
header, the length of its body as a 16-bit field, and the body.

- `putResponse` writes a response through a writer lent to it, and its contract is the
  concatenation of its fields' contracts.
- `answer` is the caller: it writes the response to a query into a buffer when the buffer has
  room for it, tested once, and gives the length written.
- `answerSticky` writes the same response through a sticky writer, with no test of room before
  the writes and one test of the writer's flag at the end, by `finish`.
-/

set_option experimental.vcgen true

namespace Millipede.Examples.Wire

open Millipede

/-- The encoding of a response: its header, the length of its body and the body. -/
public def encodeResponse (h : Header) (body : List Nat) : List Nat :=
  h.encode ++ be16 body.length ++ body

-- the proof of `putResponse` reads the encoding of a response as the encodings of its parts
attribute [local grind =] encodeResponse in
mp def putResponse (w : &mut Writer UInt8) (h : &Header) (body : &[UInt8])
    requires h.Fits ∧ body.len < 65536 ∧ w.pos + 14 + body.len ≤ w.end
    ensures w'.written = w.written ++ encodeResponse h (body.toList.map UInt8.toNat) : Unit := do
  putHeader (&mut w) (&h)
  putU16 (&mut w) body.len.toUInt64
  putBytes (&mut w) body

public mp def answer (out : &mut [UInt8]) (h : &Header) (body : &[UInt8]) requires h.Fits
    ensures ∀ n, result = ok n →
      written (out'.toList.map UInt8.toNat) n = encodeResponse h (body.toList.map UInt8.toNat) :
    Result Unit usize := do
  if body.len < 65536 && 14 + body.len ≤ out.len then
    let mut w := out.writer
    putResponse (&mut w) (&h) body
    return ok w.pos
  else
    return err ()

-- the proof of `answerSticky` reads the encoding of a header as the encodings of its fields
attribute [local grind =] Header.encode in
public mp def answerSticky (out : &mut [UInt8]) (h : &Header) requires h.Fits
    ensures ∀ n, result = ok n → written (out'.toList.map UInt8.toNat) n = h.encode :
    Result Unit usize := do
  let mut w := out.stickyWriter
  putU16Sticky (&mut w) h.id
  putU16Sticky (&mut w) h.control
  putU16Sticky (&mut w) h.questions
  putU16Sticky (&mut w) h.answers
  putU16Sticky (&mut w) h.authority
  putU16Sticky (&mut w) h.additional
  w.finish

end Millipede.Examples.Wire

mp unit
