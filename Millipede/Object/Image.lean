module

public import Millipede.Object.Obj
public import Millipede.Object.Bytes

/-!
# Executable images

An image is what the linker gives and the executable writer turns into a file: segments of bytes
placed at addresses with the permissions of their kind, and the address where execution starts.
Every executable writer places the segments in its file the same way, each at a file offset
congruent to its address modulo the page size, so that the loader can map the file's pages, and
`segmentBodies_split` finds each segment's bytes at its offset.
-/

namespace Millipede.Obj

/-- A segment of an image: bytes at an address, with its kind's permissions. This is data. -/
public structure Segment where
  /-- the kind whose permissions the segment is mapped with -/
  kind : SectionKind
  /-- the address of the segment's first byte, relative to the image's load address when the
  image is position independent -/
  vaddr : Nat
  /-- the bytes the file holds for the segment -/
  bytes : List UInt8
  /-- the number of bytes the segment occupies in memory, at least `bytes.length` -/
  memSize : Nat
  deriving DecidableEq, Repr, Inhabited

/-- A function the image imports from a shared library, as the linker places it: a thunk in the
code, which jumps to the function, and the word the thunk reads the function's address from,
which the system's loader writes. This is data. -/
public structure ImageImport where
  /-- the library, such as `/usr/lib/libSystem.B.dylib` or `KERNEL32.dll` -/
  library : String
  /-- the function's symbol in the library -/
  symbol : String
  /-- the address of the thunk, which the program calls in place of the function -/
  thunk : Nat
  /-- the address of the 8-byte word that holds the function's address once loaded -/
  slot : Nat
  deriving DecidableEq, Repr, Inhabited

/-- A linked image. This is data. -/
public structure Image where
  /-- the segments, in increasing order of address -/
  segments : List Segment
  /-- the address where execution starts -/
  entry : Nat
  /-- whether the image may be loaded at any page-aligned address, which makes it an `ET_DYN`
  executable; otherwise it is loaded where its addresses say, as an `ET_EXEC` -/
  positionIndependent : Bool
  /-- the machine the code is for -/
  machine : Machine := .x86_64
  /-- the functions the image imports from shared libraries -/
  imports : List ImageImport := []
  deriving DecidableEq, Repr, Inhabited

/-! ## Segments placed in a file -/

open Millipede.Bytes

/-- A segment placed in the file: the segment and the file offset of its bytes. This is data. -/
public structure PlacedSegment where
  /-- the segment -/
  segment : Segment
  /-- the file offset of its bytes, congruent to its address modulo the page size -/
  offset : Nat

/-- The first file offset at or above `pos` that is congruent to `vaddr` modulo `page`. -/
@[expose] public def congruentOffset (page pos vaddr : Nat) : Nat :=
  let candidate : Nat := pos / page * page + vaddr % page
  if pos ≤ candidate then candidate else candidate + page

/-- Place segments one after another from `pos`, each at a file offset congruent to its address
modulo `page`. -/
@[expose] public def placeSegments (page pos : Nat) : List Segment → List PlacedSegment
  | [] => []
  | segment :: rest =>
    let offset : Nat := congruentOffset page pos segment.vaddr
    { segment := segment, offset := offset } ::
      placeSegments page (offset + segment.bytes.length) rest

/-- The bytes of placed segments from `pos`, with the padding before each. -/
@[expose] public def segmentBodies (pos : Nat) : List PlacedSegment → List UInt8
  | [] => []
  | placed :: rest =>
    zeros (placed.offset - pos) ++ placed.segment.bytes ++
      segmentBodies (placed.offset + placed.segment.bytes.length) rest

/-- A segment is placed at or after where the previous one ends. -/
public theorem congruentOffset_ge {page : Nat} (positive : 0 < page) (pos vaddr : Nat) :
    pos ≤ congruentOffset page pos vaddr := by
  simp only [congruentOffset]
  have := Nat.div_add_mod pos page
  have := Nat.mod_lt pos positive
  split <;> grind

/-- A segment is placed less than a page after where the previous one ends. -/
public theorem congruentOffset_le {page : Nat} (positive : 0 < page) (pos vaddr : Nat) :
    congruentOffset page pos vaddr ≤ pos + page := by
  simp only [congruentOffset]
  have := Nat.div_add_mod pos page
  have := Nat.mod_lt vaddr positive
  split <;> grind

/-- Placing segments keeps them in order. -/
public theorem placeSegments_segments (page pos : Nat) (segments : List Segment) :
    (placeSegments page pos segments).map PlacedSegment.segment = segments := by
  induction segments generalizing pos <;> simp_all [placeSegments]

/-- Placing segments keeps their number. -/
public theorem placeSegments_length (page pos : Nat) (segments : List Segment) :
    (placeSegments page pos segments).length = segments.length := by
  induction segments generalizing pos <;> simp_all [placeSegments]

/-- The bytes of each placed segment lie in the segments' part of the file at its offset. -/
public theorem segmentBodies_split {page pos : Nat} (positive : 0 < page) {segments : List Segment}
    {placed : PlacedSegment} (mem : placed ∈ placeSegments page pos segments) :
    ∃ before tail : List UInt8,
      segmentBodies pos (placeSegments page pos segments) = before ++ placed.segment.bytes ++ tail ∧
        pos + before.length = placed.offset := by
  induction segments generalizing pos with
  | nil => simp [placeSegments] at mem
  | cons segment rest
    ih =>
    have above := congruentOffset_ge positive pos segment.vaddr
    simp only [placeSegments, List.mem_cons] at mem
    rcases mem with rfl | mem
    · exact
        ⟨zeros (congruentOffset page pos segment.vaddr - pos),
          segmentBodies (congruentOffset page pos segment.vaddr + segment.bytes.length)
            (placeSegments page (congruentOffset page pos segment.vaddr + segment.bytes.length)
              rest),
          by simp only [placeSegments, segmentBodies], by
            simp [zeros]
            omega⟩
    · obtain ⟨before, tail, hSplit⟩ := ih mem
      refine
        ⟨zeros (congruentOffset page pos segment.vaddr - pos) ++ segment.bytes ++ before, tail, by
          simp only [placeSegments, segmentBodies, hSplit.1, List.append_assoc], ?_⟩
      have length := hSplit.2
      simp [zeros]
      omega

/-- The segments' part of the file is at most a page longer per segment than their bytes. -/
public theorem segmentBodies_length_le {bound page : Nat} (positive : 0 < page) (pos : Nat)
    (segments : List Segment) (short : ∀ segment ∈ segments, segment.bytes.length ≤ bound) :
    (segmentBodies pos (placeSegments page pos segments)).length ≤
      segments.length * (bound + page) := by
  induction segments generalizing pos with
  | nil => simp [placeSegments, segmentBodies]
  | cons segment rest ih =>
    have := congruentOffset_le positive pos segment.vaddr
    have :=
      ih (congruentOffset page pos segment.vaddr + segment.bytes.length)
        (fun other mem => short other (List.mem_cons_of_mem _ mem))
    have := short segment List.mem_cons_self
    simp [placeSegments, segmentBodies, zeros, Nat.succ_mul]
    omega

end Millipede.Obj
