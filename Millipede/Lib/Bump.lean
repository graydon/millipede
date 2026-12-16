module

public import Millipede.Meta

/-!
# The bump arena

A bump arena hands out its cells in order and takes none back until `reset` empties the whole
arena. `Bump8` is a bump arena of eight words, which holds the cells and the number of cells
handed out, `used`, which the ghost field `bounded` keeps at most eight, so no operation states it
as a precondition. An index into the arena is an ordinary copyable size.

- `alloc` stores a word in the next free cell and returns `ok` with the cell's index, or `err`
  when the arena is full, so exhaustion is handled by the caller.
- `allocFresh` carries the obligation that the arena is not full and makes no test, so
  exhaustion is proved impossible by the caller.
- `get` reads a cell and carries the obligation that its index is below `used`, and `getChecked`
  tests the index when the program runs and returns a `Result`.
- `reset` hands every cell back, after which no index meets `get`'s obligation.
-/

set_option experimental.vcgen true

namespace Millipede.Lib

/-- A bump arena of eight words: the cells, and the number of them handed out, which is data, and
its invariant, which is ghost data. -/
public structure Bump8 where
  /-- the cells, of which the first `used` are handed out -/
  cells : Arr UInt64 8
  /-- the number of cells handed out -/
  used : usize
  /-- at most eight cells are handed out -/
  bounded : used ≤ 8
  deriving Data

namespace Bump8

public mp def alloc (b : &mut Bump8) (v : UInt64)
    ensures (b.used < 8 → result = ok b.used ∧ b'.used = b.used + 1 ∧
        (b'.cells[b.used]?).map (·.toNat) = some v) ∧
      (b.used = 8 → result = err () ∧ b' = b) :
    Result Unit usize := do
  if b.used < 8 then
    let i := b.used
    b.cells[i] := v
    b.used := i + 1
    return ok i
  else
    return err ()

mp def allocFresh (b : &mut Bump8) (v : UInt64) requires b.used < 8
    ensures result = b.used ∧ b'.used = b.used + 1 ∧ (b'.cells[b.used]?).map (·.toNat) = some v : usize := do
  let i := b.used
  b.cells[i] := v
  b.used := i + 1
  i

mp def get (b : &Bump8) (i : usize) requires i < b.used
    ensures (b.cells[i]?).map (·.toNat) = some result : UInt64 :=
  b.cells[i]

public mp def getChecked (b : &Bump8) (i : usize)
    ensures (i < b.used → (b.cells[i]?).map ok = some result) ∧ (b.used ≤ i → result = err ()) :
    Result Unit UInt64 := do
  if i < b.used then
    return ok b.cells[i]
  else
    return err ()

public mp def reset (b : &mut Bump8) ensures b'.used = 0 ∧ b'.cells = b.cells : Unit := do
  b.used := 0

end Bump8

end Millipede.Lib

mp unit
