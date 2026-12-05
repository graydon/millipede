module

public import Millipede.Meta.MpDef
public import Millipede.Meta.EmitMod
public import Millipede.Top.BuildOne
public import Millipede.Top.Compile
meta import Millipede.Meta.MpDef
meta import Millipede.Meta.EmitMod
meta import Millipede.Top.BuildOne
meta import Millipede.Top.Compile

@[expose] public section

/-!
# Two references to two elements of one array

`let (x, y) := &mut (a[i], a[j])` binds two references, one to each of two elements of one array
or slice, for the rest of the block, with the obligation that `i` and `j` are in range and differ.
Each reference is used like any `&mut`: it is read, assigned and passed to a callee, and when the
block ends the two final values are written back to `a[i]` and `a[j]`. The shared form
`let (x, y) := &(a[i], a[j])` is two nested shared borrows, so it needs no obligation that the
indices differ.

This suite swaps two elements through two references, discharges the disjointness obligation from
`requires` and from an `if i != j` guard, updates two cells of a table of structs, passes the two
references to a callee, reads a shared pair, and swaps two elements of a reactor's root. It also
checks that a borrow of one element twice and the old whole-pair reference are refused, and that
the functions and the reactor compile.
-/

namespace Millipede.Tests.PairRef

open Millipede

def oracle0 : Oracle := ⟨fun _ _ => ⟨0, [], 0⟩⟩

/-- Swaps two elements of an array through two references. -/
mp def swapAt (a0 : Arr UInt64 4) (i j : UInt64)
    requires i < 4 ∧ j < 4 ∧ i ≠ j : Arr UInt64 4 := do
  let mut a := a0
  let _ := (do
    let (x, y) := &mut (a[i.toUsize], a[j.toUsize])
    let t := x
    x := y
    y := t
    ())
  a

example : (swapAt #v[1, 2, 3, 4] 0 3).run.1 = #v[4, 2, 3, 1] := by decide
example : (swapAt #v[1, 2, 3, 4] 2 1).run.1 = #v[1, 3, 2, 4] := by decide

/-- Adds one element to another when their indices differ. The guard `i != j` discharges the
obligation that the two references are disjoint. -/
mp def addInto (a0 : Arr UInt64 8) (i j : UInt64) requires i < 8 ∧ j < 8 : Arr UInt64 8 := do
  let mut a := a0
  if i != j then
    let _ := (do
      let (x, y) := &mut (a[i.toUsize], a[j.toUsize])
      x := x +% y
      ())
  a

example : (addInto #v[1, 2, 3, 4, 5, 6, 7, 8] 1 6).run.1 = #v[1, 9, 3, 4, 5, 6, 7, 8] := by decide
example : (addInto #v[1, 2, 3, 4, 5, 6, 7, 8] 5 5).run.1 = #v[1, 2, 3, 4, 5, 6, 7, 8] := by decide

/-- A callee with two `&mut` parameters, given the two references. -/
mp def swap (a : &mut UInt64) (b : &mut UInt64) : Unit := do
  let t := a
  a := b
  b := t
  ()

mp def swapVia (a0 : Arr UInt64 4) (i j : UInt64)
    requires i < 4 ∧ j < 4 ∧ i ≠ j : Arr UInt64 4 := do
  let mut a := a0
  let _ := (do
    let (x, y) := &mut (a[i.toUsize], a[j.toUsize])
    swap (&mut x) (&mut y))
  a

example : (swapVia #v[1, 2, 3, 4] 1 3).run.1 = #v[1, 4, 3, 2] := by decide

structure Cell where
  v : UInt64
  n : UInt64
deriving Data, DecidableEq, Repr, Inhabited

/-- Updates two cells of a table at once, reading and writing fields through both references. -/
mp def bumpBoth (t0 : Arr Cell 3) (i j : UInt64) (d : UInt64)
    requires i < 3 ∧ j < 3 ∧ i ≠ j : Arr Cell 3 := do
  let mut t := t0
  let _ := (do
    let (x, y) := &mut (t[i.toUsize], t[j.toUsize])
    x.v := x.v +% d
    y.n := y.n +% 1
    x.n := y.v
    ())
  t

example : (bumpBoth #v[⟨1, 2⟩, ⟨3, 4⟩, ⟨5, 6⟩] 2 0 10).run.1 =
    #v[⟨1, 3⟩, ⟨3, 4⟩, ⟨15, 1⟩] := by decide

/-- A shared pair, two nested shared borrows, which may be of one element twice. -/
mp def readPair (a : Arr UInt64 4) (i : UInt64) requires i < 4 : UInt64 :=
  let s := (let (x, y) := &(a[i.toUsize], a[3]); x *% 10 +% y)
  let u := (let (x, y) := &(a[i.toUsize], a[i.toUsize]); x +% y)
  s +% u

example : (readPair #v[1, 2, 3, 4] 1).run.1 = 24 + 4 := by decide
example : (readPair #v[1, 2, 3, 4] 3).run.1 = 44 + 8 := by decide

/-! ## A reactor swapping two elements of its root -/

mp def rootInit : Arr UInt64 4 := #v[1, 2, 3, 4]

mp def rootStep (r : &mut Arr UInt64 4) : Unit :=
  let _ := (let (x, y) := &mut (r[0], r[3]); swap (&mut x) (&mut y))
  let _ := (let (x, y) := &mut (r[1], r[2]); swap (&mut x) (&mut y))
  ()

mp program swapProg (root : Arr UInt64 4) init rootInit step rootStep

#guard (swapProg.run oracle0 1).root.toList == [4, 3, 2, 1]
#guard (swapProg.run oracle0 2).root.toList == [1, 2, 3, 4]
example : swapProg.Safe := swapProg.safe

/-! ## What is refused -/

-- One element borrowed twice leaves the obligation that the indices differ as `False`, which
-- `mp def` reports with a hint.
/--
info: the obligations of `overlap` were not discharged automatically; prove them with `mp prove overlap.safe := …` (the goal is `overlap.SafeGoal`); left:
⊢ False
hint: the borrow `(a[0], a[0])` takes two cells of one array, so its obligations include that the two indices differ; a goal `False` here usually means that they may be equal. State it in `requires` (as `i ≠ j`) or test it before the borrow
-/
#guard_msgs in
mp def overlap (a0 : Arr UInt64 4) : Arr UInt64 4 := do
  let mut a := a0
  let _ := (do let (x, y) := &mut (a[0], a[0]); x := y; ())
  a

-- Two elements are not borrowed as one reference.
/--
error: two elements are borrowed as two references, `let (r₁, r₂) := &mut (a[0], a[1])`
-/
#guard_msgs in
mp def whole (a0 : Arr UInt64 4) : Arr UInt64 4 := do
  let mut a := a0
  let _ := (do let r := &mut (a[0], a[1]); ())
  a

/-! ## Lowering -/

#guard (Mod.buildSrc {} (mp_lib_src% swapProg)).toBool
example : swapAt.exp.memOk = true := by decide
example : addInto.exp.memOk = true := by decide
example : bumpBoth.exp.memOk = true := by decide

end Millipede.Tests.PairRef
