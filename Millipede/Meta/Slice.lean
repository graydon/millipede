module

public import Millipede.Meta.Ir
public import Millipede.Meta.SliceOps
public meta import Millipede.Meta.Ir

/-!
# Slices and cursors in the elaborator

A slice is written `&a[lo...<hi]` or `&mut a[lo...<hi]` of an array or slice `a`, and has the type
`&[T]` or `&mut [T]`. Its length is `s.len`, its elements are `s[i]`, and a loop `for x in s`
binds each element in turn. An array or a whole slice passed where a slice is expected is the
slice of all of it. A shared slice may be bound by `let`, and an exclusive one is only passed to a
call, so the normal form writes the callee's final value of it back into the array it was cut
from, as the Core term's call does.

A cursor is a slice that a parser consumes from the front and the back. `let mut c := s.cursor`
binds the slice to `c_data` and the cursor `c` to its window, two sizes `lo ≤ hi` into it. `c.len`
and `c[i]` read the window, `c.rest` is its slice, `c.advance n` and `c.dropBack n` narrow it, and
`let x := c.take n` binds the slice of its first `n` elements and advances past them. Each of these
reads or writes only the window, a structure of two sizes, and each slice of the window is a slice
of `c_data`, which is already borrowed, so a cursor needs no reference that the borrow checker does
not already know, and no assignment of a reference. A parameter `(c : &mut Cursor T)` is the two
parameters `(c_data : &[T])` and `(c : &mut Window)`, and a call `f (&mut c)` passes both, so the
calling convention is a slice and a pointer. The final value of the window has the type
`Window c.lo c.hi` in the normal form, so the declaration of a function that takes a cursor says
that the window after a call lies inside the window before it.

The checks of a body call these functions with a `SliceChecker`, the part of the checker they
need, since the checker comes after them.
-/

@[expose] public meta section

namespace Millipede.Meta

open Lean Elab Term Meta

/-- The checker's monad, which `Check.lean` names `CheckM`: a counter for unique ids over Lean's
term elaborator. -/
abbrev SliceM := StateRefT Nat TermElabM

/-- A variable in scope, as the checks of slices and cursors see it. This is data. -/
structure SliceVar where
  /-- the variable's unique id -/
  id : Nat
  /-- its type -/
  ty : MTy
  /-- whether it may be assigned -/
  mutable : Bool

/-- The part of the checker of a body that the checks of slices and cursors call back. This is
data, three functions. -/
structure SliceChecker where
  /-- check an expression against an optional expected type -/
  expr : Term → Option MTy → SliceM Ex
  /-- check a place -/
  place : Term → SliceM Pl
  /-- the variable in scope with this name -/
  var? : Name → Option SliceVar

instance : Nonempty SliceChecker :=
  ⟨{ expr := fun _ _ => throwError "", place := fun _ => throwError "", var? := fun _ => none }⟩

/-- The places of a cursor, which is data: its window and the slice it reads. -/
structure CursorPlaces where
  /-- the window, a variable or the target of a window parameter -/
  window : Pl
  /-- the slice variable `c_data` -/
  data : Pl

/-- The name of the slice that the cursor `c` reads, `c_data`. -/
def cursorData (c : Name) : Name := .mkSimple s!"{c}_data"

/-- The parameters whose final values a function gives back, each with the type of its final
value: the target of an exclusive reference, an exclusive slice's array of the same length, and a
cursor's window inside the window it was given. -/
def finalsOf (params : List (Name × MTy)) : List (Name × MTy) :=
  params.filterMap fun
    | (x, ty@(.ref true (.window _))) | (x, ty@(.slice true _)) => some (x, .final x ty)
    | (x, .ref true t) => some (x, t)
    | _ => none

/-- The statement of a normal form that makes the mutable copy of a parameter whose final value it
gives back. -/
def finalCopy (x : Ident) (ty : MTy) : MetaM (TSyntax `doElem) :=
  match ty with
  | .final _ (.slice ..) => `(doElem| let mut $x:ident := Millipede.Slice.toVector $x)
  | .final _ (.ref _ (.window _)) => `(doElem| let mut $x:ident := Millipede.Window.start $x)
  | _ => `(doElem| let mut $x:ident := $x:ident)

/-! ## Normal forms -/

/-- The normal form of `&b[lo...<hi]`, where `b` has type `ty`: a slice of a shared slice, or of an
array, which an exclusive slice parameter is in the body. -/
def nfSlice (ty : MTy) (b lo hi : Term) : MetaM Term :=
  match ty with
  | .slice false _ => `((← Millipede.Op.slice $b $lo $hi))
  | _ => `((← Millipede.Op.sliceArr $b $lo $hi))

/-- The normal form of the length of `b`, a slice of type `ty`. -/
def nfLen (ty : MTy) (b : Term) : MetaM Term :=
  match ty with
  | .slice false _ => `((Millipede.Slice.len $b))
  | _ => `((Vector.size $b))

/-- The checked operation that reads an element of a value of type `ty`. -/
def nfIndexOp (ty : MTy) : Ident :=
  mkCIdent (if ty matches .slice false _ then ``Millipede.Op.sidx else ``Millipede.Op.idx)

/-- The normal form of the window `⟨lo, hi⟩`, at the type the context gives it. -/
def nfWindow (lo hi : Term) : MetaM Term := `((← Millipede.Window.mk? $lo $hi))

/-- The lemmas that put lists of slices' elements in one form, in the facts of a normal form and in
the agreement of a call alike. -/
def listLemmas : Array Name :=
  #[``List.take_length, ``List.drop_length, ``List.append_nil, ``Vector.toList_mk,
    ``List.toList_toArray, ``Vector.length_toList, ``List.length_map,
    ``Millipede.take_length_map, ``Millipede.drop_length_map]

/-- The lemmas that take the slice and cursor operations of a normal form apart into facts, which
the proof of `f.denote_eq` uses with those of the other operations. -/
def sliceNfLemmas : Array Name :=
  #[``Millipede.Op.slice_eq_some, ``Millipede.Op.sliceArr_eq_some, ``Millipede.Op.sidx_eq_some,
    ``Millipede.Op.splice_eq_some, ``Nat.add_zero,
    ``List.getElem?_take, ``List.getElem?_drop, ``Millipede.Slice.len, ``Vector.size,
    ``Nat.sub_zero, ``List.drop_zero, ``List.take_zero, ``List.nil_append,
    ``Millipede.Slice.toList_toVector, ``Millipede.Window.start_lo,
    ``Millipede.Window.start_hi] ++ listLemmas

/-- The lemmas that encode slices and windows as Core values, in the form the evaluation of a Core
term gives them, which the agreement of a call is read with. -/
def sliceValLemmas : Array Name :=
  #[``Millipede.Data.toVal_slice, ``Millipede.Data.toVal_window, ``List.map_take, ``List.map_drop,
    ``Millipede.Data.toVal, ``Millipede.Core.Val.u64, ``Millipede.Core.Val.u8,
    ``UInt64.toNat_ofNat, ``UInt8.toNat_ofNat, ``Nat.reduceMod, ``Nat.reducePow] ++ listLemmas

/-! ## Checks -/

/-- The type `&[T]` or `&mut [T]` of a slice, when `stx` is one. -/
def sliceType? (stx : Term) (elem : Term → SliceM MTy) : SliceM (Option MTy) := do
  match stx with
  | `(&[$t]) => return some (.slice false (← elem t))
  | `(&mut [$t]) => return some (.slice true (← elem t))
  | _ => return none

/-- The parameters that a parameter `(c : &mut Cursor T)` stands for: the slice `c_data` it reads
and its window `c`. -/
def cursorParams? (c : Name) (stx : Term) (elem : Term → SliceM MTy) :
    SliceM (Option (List (Name × MTy))) := do
  let `(&mut $f $t) := stx | return none
  unless f.raw.isIdent && f.raw.getId == `Cursor do return none
  let data := cursorData c
  return some [(data, .slice false (← elem t)), (c, .ref true (.window data))]

/-- A size literal. -/
def sizeLit (n : Nat) : Ex := .lit .usize n

/-- The slice of all of the array or slice place `p`, shared or exclusive. -/
def wholeSlice (exclusive : Bool) (p : Pl) : Option Ex :=
  match p.ty with
  | .arr _ n => some (.slice exclusive p (sizeLit 0) (sizeLit n))
  | .slice _ _ => some (.slice exclusive p (sizeLit 0) (.len p))
  | _ => none

/-- An argument for a parameter of type `expected` that is accepted as it is or as the slice of all
of it: an array or a slice lent where a slice is expected, and a cursor's window lent where a
cursor's window is expected. -/
def coerceSlice (expected : MTy) (e : Ex) : Option Ex :=
  match expected, e with
  | .slice x elem, .borrow y p => if p.ty.elemTy == elem && (y || !x) then wholeSlice x p else none
  | .slice x elem, .var id n ty@(.slice true elem') =>
    if elem == elem' then wholeSlice x (.var id n ty) else none
  | .ref true (.window _), .borrow true p => if p.ty matches .window _ then some e else none
  | _, _ => none

/-- The places of the cursor that the variable `c` holds. -/
def cursorOf? (k : SliceChecker) (c : Name) : Option CursorPlaces := do
  let v ← k.var? c
  let (window, data) ← match v.ty with
    | .window d => some (Pl.var v.id c v.ty, d)
    | .ref _ w@(.window d) => some (Pl.deref (.var v.id c v.ty) w, d)
    | _ => none
  let d ← k.var? data
  return { window, data := .var d.id data d.ty }

/-- The bound `lo` or `hi` of a cursor's window. -/
def windowBound (window : Pl) (hi : Bool) : Ex :=
  .read (.field window (if hi then 1 else 0) (if hi then `hi else `lo) .usize)

/-- The slice of a cursor's window. -/
def windowSlice (window data : Pl) : Ex :=
  .slice false data (windowBound window false) (windowBound window true)

/-- Read the member `f` of the cursor `c`: `c.len`, `c.rest` or `c.peek`. -/
def cursorMember? (k : SliceChecker) (stx : Syntax) (c f : Name) : SliceM (Option Ex) := do
  let some cur := cursorOf? k c | return none
  let lo := windowBound cur.window false
  let hi := windowBound cur.window true
  match f with
  | `len => return some (.bin .sub .usize hi lo)
  | `rest => return some (windowSlice cur.window cur.data)
  | `peek => return some (.elem (windowSlice cur.window cur.data) (sizeLit 0) cur.data.ty.elemTy)
  | _ => throwErrorAt stx "a cursor has `len`, `rest`, `peek`, `c[i]`, `advance`, `dropBack` and `take`"

/-- The variable and member of a name `c.f` whose prefix names a variable. -/
def splitMember? (k : SliceChecker) (n : Name) : Option (Name × Name) :=
  match n with
  | .str base f => if (k.var? base).isSome then some (base, .mkSimple f) else none
  | _ => none

/-- Check an expression of slices or cursors: `&a[lo...<hi]`, `&mut a[lo...<hi]`, and the members
and elements of a cursor. -/
def sliceExpr? (k : SliceChecker) (stx : Term) : SliceM (Option Ex) := do
  match stx with
  | `(&mut $a[$lo...<$hi]) => some <$> sliceOf true a lo hi
  | `(&$a[$lo...<$hi]) => some <$> sliceOf false a lo hi
  | `($c:ident[$i]) =>
    let some cur := cursorOf? k c.getId | return none
    return some (.elem (windowSlice cur.window cur.data) (← k.expr i (some .usize))
      cur.data.ty.elemTy)
  | `($c:ident) =>
    let some (c, f) := splitMember? k c.getId | return none
    cursorMember? k stx c f
  | _ => return none
where
  /-- The slice `lo...<hi` of an array or slice place. -/
  sliceOf (exclusive : Bool) (a lo hi : Term) : SliceM Ex := do
    let base ← k.place a
    unless base.ty matches .arr .. | .slice .. do
      throwErrorAt a "only an array or a slice is sliced, but this has type {base.ty.display}"
    if exclusive then
      if base.ty matches .slice false _ then
        throwErrorAt a "an exclusive slice is cut only from an array or an exclusive slice"
      let root := placeRoot base
      unless (k.var? root).any (·.mutable) do
        throwErrorAt a "`{root}` is not mutable; declare it with `let mut`"
    return .slice exclusive base (← k.expr lo (some .usize)) (← k.expr hi (some .usize))
  /-- The name of the root variable of a place. -/
  placeRoot : Pl → Name
    | .var _ name _ => name
    | .field base .. | .index base .. | .deref base _ => placeRoot base

/-- The window `lo...<hi` assigned to the cursor whose window is `window`. -/
def narrow (window : Pl) (lo hi : Ex) : St :=
  .assign window (.mk window.ty [lo, hi])

/-- Check a statement about slices or cursors, which may stand for several: `let mut c := s.cursor`,
`let x := c.take n`, `c.advance n` and `c.dropBack n`. A slice or a window is never assigned. -/
def sliceStmts? (k : SliceChecker) (stx : Syntax) : SliceM (Option (List St)) := do
  match stx with
  | `(doElem| let mut $c:ident := $e:term) => cursorLet c.getId e true
  | `(doElem| let $c:ident := $e:term) => cursorLet c.getId e false
  | `(doElem| $f:ident $n:term) =>
    let some (c, op) := splitMember? k f.getId | return none
    let some cur := cursorOf? k c | return none
    let n ← k.expr n (some .usize)
    let (lo, hi) := (windowBound cur.window false, windowBound cur.window true)
    match op with
    | `advance => return some [narrow cur.window (.bin .add .usize lo n) hi]
    | `dropBack => return some [narrow cur.window lo (.bin .sub .usize hi n)]
    | _ => return none
  | `(doElem| $s:ident[$_] := $_) =>
    if (k.var? s.getId).any (·.ty matches .slice false _) then
      throwErrorAt stx "`{s.getId}` is a shared slice, through which nothing is written; take \
        `&mut [T]` to write it"
    return none
  | `(doElem| $x:ident := $_) =>
    let some v := k.var? x.getId | return none
    if v.ty matches .slice .. then
      throwErrorAt stx "a slice is not assigned; bind a new one with `let`"
    if v.ty matches .window _ | .ref _ (.window _) then
      throwErrorAt stx "a cursor only narrows, with `advance`, `dropBack` and `take`"
    return none
  | _ => return none
where
  /-- `let c := e` when `e` makes a cursor or takes from one. -/
  cursorLet (x : Name) (e : Term) (mutable : Bool) : SliceM (Option (List St)) := do
    match e with
    | `($f:ident $n:term) =>
      let some (c, `take) := splitMember? k f.getId | return none
      let some cur := cursorOf? k c | return none
      let n ← k.expr n (some .usize)
      let (lo, hi) := (windowBound cur.window false, windowBound cur.window true)
      let next := Ex.bin .add .usize lo n
      let id ← modifyGet fun n => (n, n + 1)
      return some [.letDecl id x (.slice false cur.data.ty.elemTy) mutable
        (.slice false cur.data lo next), narrow cur.window next hi]
    | _ =>
      let source? : Option Term := match e with
        | `($s:ident) => match s.getId with
          | .str base "cursor" => some (mkIdent base)
          | _ => none
        | `($s.$f:ident) => if f.getId == `cursor then some s else none
        | _ => none
      let some source := source? | return none
      unless mutable do throwErrorAt e "a cursor narrows, so it is bound by `let mut`"
      let base ← k.place source
      let some whole := wholeSlice false base
        | throwErrorAt source "a cursor reads an array or a slice, but this has type {base.ty.display}"
      let data := cursorData x
      let (did, cid) := (← modifyGet fun n => (n, n + 1), ← modifyGet fun n => (n, n + 1))
      let dataTy : MTy := .slice false base.ty.elemTy
      let window : MTy := .window data
      return some [.letDecl did data dataTy false whole,
        .letDecl cid x window true (.mk window [sizeLit 0, .len (.var did data dataTy)])]

/-- The arguments of a call as the callee's parameters take them: an argument `&mut c` for a
cursor parameter stands for the cursor's slice and then its window. -/
def cursorArgs (k : SliceChecker) (params : List (Name × MTy)) (args : Array Term) :
    SliceM (Array Term) := do
  let rec go : List (Name × MTy) → List Term → SliceM (List Term)
    | (d, .slice false _) :: w@(_, .ref true (.window d')) :: ps, a :: as => do
      unless d == d' do return a :: (← go (w :: ps) as)
      let a' : Term := match a with
        | `(($t)) => t
        | t => t
      let `(&mut $c:ident) := a'
        | throwErrorAt a "a cursor parameter takes `&mut c` of a cursor `c`"
      let some { data := .var _ dataName _, .. } := cursorOf? k c.getId
        | throwErrorAt a "`{c.getId}` is not a cursor"
      return mkIdent dataName :: a :: (← go ps as)
    | _ :: ps, a :: as => return a :: (← go ps as)
    | _, as => return as
  return (← go params args.toList).toArray

/-- What a loop over the elements of an array or slice runs over. This is data. -/
structure ElemBounds where
  /-- the type of the elements -/
  elem : MTy
  /-- the loop's bound, the length -/
  hi : Ex
  /-- the static bound on the number of iterations -/
  limit : Nat

/-- The bounds of a loop over the elements of the array or slice place `p`: an array's length, or a
slice's run-time length with `sizeMax`, the most elements a slice holds, as the static bound. -/
def elemBounds? (p : Pl) : Option ElemBounds :=
  match p.ty with
  | .arr elem n => some ⟨elem, sizeLit n, n⟩
  | .slice _ elem => some ⟨elem, .len p, 4294967295⟩
  | _ => none

end Millipede.Meta
