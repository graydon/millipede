module

public import Tests.FormatKV
public import Tests.FormatGen
meta import Tests.FormatKV
meta import Tests.FormatGen

@[expose] public section

/-!
# Readers of one field

`mp format read T x` generates `T.read_x`, which reads the field `x` from the bytes of a message
of `T` without reading the rest, and proves its contract: whenever `Fmt.parse` accepts the bytes,
the field it read is the part of the parsed value at the field's path.

On the key-value request the reader of the key skips the two-byte id by a check of room, reads the
operation's tag and then the key, so the value of a put is never read. On the batch of
Tests/FormatGen.lean the reader of the note's text skips the magic and the header of fixed width by
checks of room, reads the nested note's length and calls the reader of the text inside the note's
bytes. The reader of an item's name skips the item's union by its tag and the arm the tag selects.
-/

namespace Millipede.Tests.FormatKV

open Millipede Millipede.Format Std.WP

mp format read KReq key

/-- The path of the reader's contract selects the key of every request: it is in each of the
three arms. -/
theorem KReq.key_path_get (q : KReq) (h : q.op.toNat = 1 ∨ q.op.toNat = 2 ∨ q.op.toNat = 3) :
    (Path.snd (.body (.arm 1 .here (.arm 2 (.fst .here) (.arm 3 .here .none))))).get q.toVal =
      some q.key.toVal := by
  rcases h with h | h | h <;> simp [Path.get, Path.getT, KReq.toVal, h]

/-- A request with another operation has no key. -/
example (q : KReq) (h : q.op.toNat = 4) :
    (Path.snd (.body (.arm 1 .here (.arm 2 (.fst .here) (.arm 3 .here .none))))).get q.toVal =
      none := by
  simp [Path.get, Path.getT, KReq.toVal, h]

/-- Reading the key of a request in the buffer `s` at `pos` gives the key of the request that
`Fmt.parse` decodes there. -/
theorem KReq.read_key_eq {N : Nat} (hN : N < 2 ^ 32) (s : Slots UInt8 N) (sl pos : UInt64)
    (out : LBytes 16) (hpre : pos.toNat ≤ sl.toNat ∧ sl.toNat ≤ N ∧ ∀ k < sl.toNat, s.isFull k = true)
    (q : KReq) (rest : List UInt8) (hq : q.op.toNat = 1 ∨ q.op.toNat = 2 ∨ q.op.toNat = 3)
    (hp : reqFmt.parse ((Slots.bytes s sl.toNat).drop pos.toNat) = some (q.toVal, rest)) :
    let r := (KReq.read_key N hN s sl pos out).run
    r.1 = true ∧ r.2.1.toVal = q.key.toVal := by
  have h := (KReq.read_key.post N hN s sl pos out hpre).parse_eq hp
  rw [KReq.key_path_get q hq] at h
  split at h
  · rename_i hr; exact ⟨hr, (Option.some.inj h).symm⟩
  · cases h

end Millipede.Tests.FormatKV

namespace Millipede.Tests.FormatGen

open Millipede Millipede.Format Std.WP

mp format read Batch note.text
mp format read Batch hdr.sender
mp format read Item name

/-- The reader of the text calls the reader of the nested note's text. -/
example := @Note.read_text.spec

/-- The paths select the fields of the abstraction. -/
example (b : Batch) : (Path.snd (.snd (.fst (.snd .here)))).get b.toVal = some b.note.text.toVal := by
  simp [Path.get, Path.getT, Batch.toVal, Note.toVal]
example (b : Batch) :
    (Path.snd (.fst (.snd (.snd .here)))).get b.toVal = some (.bytes (b.hdr.sender.toList.take 4)) := by
  simp [Path.get, Path.getT, Batch.toVal, Hdr.toVal]

/-! ## Rejections -/

/--
error: mp format read: `Millipede.Tests.FormatGen.Batch` has no field `items` that a reader can read; a field is read when it is an integer, a byte string or a structure, outside repetitions
-/
#guard_msgs in
mp format read Batch items

/--
error: mp format read: `Millipede.Tests.FormatGen.Item` has no field `nam` that a reader can read; a field is read when it is an integer, a byte string or a structure, outside repetitions
-/
#guard_msgs in
mp format read Item nam

end Millipede.Tests.FormatGen
