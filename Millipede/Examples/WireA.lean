module

public import Millipede.Lib.Writer

/-!
# A serialiser of DNS-style responses across modules: the fields

The functions of this module each write one part of a response through a writer that a caller
lends as `&mut w`, and each contract says that the bytes written are those written before
followed by the encoding of the part, `w'.written = w.written ++ encode x`. A function that writes
several parts therefore states what it writes by list concatenation, and `mp def` proves it from
its callees' contracts. `Millipede.Examples.WireB` writes whole responses with them through their
declarations alone.

A response starts with a header of six big-endian 16-bit fields, the identifier, the control bits
and four counts, followed by a body, which is a 16-bit length and that many bytes.

- `putU16` writes a 16-bit field, most significant byte first, with `put`, which carries the
  obligation that the writer has room.
- `putBytes` copies a slice, as many bytes as it holds.
- `putHeader` writes the six fields of a header.
- `putU16Sticky` writes a 16-bit field through a sticky writer, which needs no room: a write past
  the end clears the writer's flag, and the contract holds when the flag does.
-/

set_option experimental.vcgen true

namespace Millipede.Examples.Wire

open Millipede

/-- The big-endian encoding of a 16-bit number, as a contract reads bytes. -/
@[expose] public def be16 (v : Nat) : List Nat := [v / 256, v % 256]

/-- A 16-bit field is two bytes, which tells a caller of `putU16` where the position ends. -/
@[grind =] public theorem length_be16 (v : Nat) : (be16 v).length = 2 := by simp [be16]

/-- The header of a response: an identifier, control bits and four counts, each below `2^16`.
This is data. -/
public structure Header where
  /-- the identifier of the query the response answers -/
  id : UInt64
  /-- the control bits, such as whether the message is a response and its result code -/
  control : UInt64
  /-- the number of questions -/
  questions : UInt64
  /-- the number of answers -/
  answers : UInt64
  /-- the number of authority records -/
  authority : UInt64
  /-- the number of additional records -/
  additional : UInt64
  deriving Data

/-- Each field of a header fits in 16 bits. -/
public abbrev Header.Fits (h : Header) : Prop :=
  h.id.toNat < 65536 ∧ h.control.toNat < 65536 ∧ h.questions.toNat < 65536 ∧
    h.answers.toNat < 65536 ∧ h.authority.toNat < 65536 ∧ h.additional.toNat < 65536

/-- The encoding of a header, twelve bytes. -/
@[expose] public def Header.encode (h : Header) : List Nat :=
  be16 h.id.toNat ++ be16 h.control.toNat ++ be16 h.questions.toNat ++ be16 h.answers.toNat ++
    be16 h.authority.toNat ++ be16 h.additional.toNat

/-- A header is twelve bytes, which tells a caller of `putHeader` where the position ends. -/
@[grind =] public theorem Header.length_encode (h : Header) : h.encode.length = 12 := by
  simp [Header.encode, be16]

section fields

-- the proofs of the fields read `be16` by its definition, and a byte cut from a word by its number;
-- the functions that write several fields read them only by their contracts
attribute [local grind =] be16 UInt64.toNat_toUInt8 UInt64.toNat_div UInt64.toNat_mod

mp def putU16 (w : &mut Writer UInt8) (v : UInt64) requires v < 65536 ∧ w.pos + 2 ≤ w.end
    ensures w'.written = w.written ++ be16 v : Unit := do
  w.put (v / 256).toUInt8
  w.put (v % 256).toUInt8

mp def putU16Sticky (w : &mut Sticky UInt8) (v : UInt64) requires v < 65536
    ensures w'.ok → w.ok ∧ w'.written = w.written ++ be16 v : Unit := do
  w.put (v / 256).toUInt8
  w.put (v % 256).toUInt8

end fields

mp def putBytes (w : &mut Writer UInt8) (src : &[UInt8]) requires w.pos + src.len ≤ w.end
    ensures w'.written = w.written ++ src.toList.map UInt8.toNat : Unit := do
  for b in src do
    w.put b

/-- A loop over the positions of a slice of `n` elements runs `n` times. -/
theorem range_length (n : Nat) : ({ lo := 0, hi := n } : Range usize).toList.length = n := by
  simp [Range.toList]

/-- An element of a slice read in the body is the element of its list. -/
theorem getElem_toVector (s : Slice UInt8) (i : Nat) (h : i < s.len) :
    s.toVector[i] = s.toList[i] := by
  simp [Slice.toVector]

mp prove putBytes by
  intro w_data w src
  vcgen [putBytes, putBytes.Pre, putBytes.Post] invariants
    · fun pref _ (s : Option Empty × Arr UInt8 w_data.len × Window w.lo w.hi) =>
        s.2.2.lo = w.lo + pref.length ∧ s.2.2.hi = w.hi ∧
        written (s.2.1.toList.map UInt8.toNat) s.2.2.lo =
          written (w_data.toList.map UInt8.toNat) w.lo ++ (src.toList.take pref.length).map UInt8.toNat
  -- the loop over the positions of `src` has written the bytes before the current one, and has
  -- room for the current one
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals try simp only [range_length, getElem_toVector] at *
  all_goals grind [putBytes.Pre, putBytes.Post, List.take_succ_eq_append_getElem]

-- the proof of `putHeader` reads the encoding of a header as the encodings of its fields
attribute [local grind =] Header.encode in
mp def putHeader (w : &mut Writer UInt8) (h : &Header) requires h.Fits ∧ w.pos + 12 ≤ w.end
    ensures w'.written = w.written ++ h.encode : Unit := do
  putU16 (&mut w) h.id
  putU16 (&mut w) h.control
  putU16 (&mut w) h.questions
  putU16 (&mut w) h.answers
  putU16 (&mut w) h.authority
  putU16 (&mut w) h.additional

end Millipede.Examples.Wire

mp unit
