module

public import Millipede.Meta.Ir
public import Millipede.Meta.SliceOps
public meta import Millipede.Meta.Ir

/-!
# Slices and readers in the elaborator

A slice is written `&a[lo...<hi]` or `&mut a[lo...<hi]` of an array or slice `a`, and has the type
`&[T]` or `&mut [T]`. Its length is `s.len`, its elements are `s[i]`, and a loop `for x in s`
binds each element in turn. An array or a whole slice passed where a slice is expected is the
slice of all of it. A shared slice may be bound by `let`, and an exclusive one is only passed to a
call, so the normal form writes the callee's final value of it back into the array it was cut
from, as the Core term's call does.

A reader is a slice that a parser consumes from the front and the back. `let mut r := s.reader`
binds the slice to `r_data` and the reader `r` to its window, two sizes `lo ≤ hi` into it. `r.len`
and `r[i]` read the window, `r.restSlice` is its slice, `r.advance n` and `r.dropBack n` narrow
it, `let x := r.takeSlice n` binds the slice of its first `n` elements and advances past them,
and `let mut sub := r.takeReader n` binds a child reader over them and advances past them. Each of
these
reads or writes only the window, a structure of two sizes, and each slice of the window is a slice
of `r_data`, which is already borrowed, so a reader needs no reference that the borrow checker does
not already know, and no assignment of a reference. A parameter `(r : &mut Reader T)` is the two
parameters `(r_data : &[T])` and `(r : &mut Window)`, and a call `f (&mut r)` passes both, so the
calling convention is a slice and a pointer. The final value of the window has the type
`Window r.lo r.hi` in the normal form, so the declaration of a function that takes a reader says
that the window after a call lies inside the window before it.

The checks of a body call these functions with a `SliceChecker`, the part of the checker they
need, since the checker comes after them.
-/

@[expose] public meta section

namespace Millipede.Meta

open Lean Elab Term Meta

/-- The checker's monad, which `Check.lean` names `CheckM`: a counter for unique ids over Lean's
term elaborator. -/
abbrev SliceM :=
  StateRefT Nat TermElabM

/-- Scratch extension carrying the target place of each local writer whose source is a field
chain rather than a variable, drained per statement in `Check`. -/
initialize writerTargetExt : EnvExtension (List (Nat × Pl)) ←
  registerEnvExtension (pure [])

/-- A variable in scope, as the checks of slices and readers see it. This is data. -/
structure SliceVar where
  /-- the variable's unique id -/
  id : Nat
  /-- its type -/
  ty : MTy
  /-- whether it may be assigned -/
  mutable : Bool
  /-- the target place written by this variable when it is a local writer over a subplace -/
  target? : Option Pl := none

/-- The part of the checker of a body that the checks of slices and readers call back. This is
data, four functions. -/
structure SliceChecker where
  /-- check an expression against an optional expected type -/
  expr : Term → Option MTy → SliceM Ex
  /-- check a place -/
  place : Term → SliceM Pl
  /-- the variable in scope with this name -/
  var? : Name → Option SliceVar
  /-- refuse a read-only reference alias when a mutable place is required -/
  refuse : Term → SliceM Unit := fun _ => pure ()

/-- The term for a static place `p` (a variable or struct field chain without indexing), or `none`
when `p` passes through an array element or indirect field. -/
partial def placeTerm? : Pl → SliceM (Option Term)
  | .var _ n _ | .deref (.var _ n _) _ => return some (mkIdent n)
  | .field base _ f _ => do
    let some b ← placeTerm? base | return none
    return some (← `(($b).$(mkIdent f):ident))
  | _ => return none

instance : Nonempty SliceChecker :=
  ⟨{ expr := fun _ _ => throwError "", place := fun _ => throwError "", var? := fun _ => none }⟩

/-- What a reader or writer does with its slice: a reader narrows over a shared slice, a writer
writes an exclusive one from the front, and a sticky writer writes it too and keeps a flag that a
write past the end clears. This is data. -/
inductive ReaderKind where
  /-- a reader, `Reader T` -/
  | read
  /-- a writer, `Writer T` -/
  | write
  /-- a writer with sticky failure, `StickyWriter T` -/
  | sticky
  deriving BEq

/-- The places of a reader or writer, which is data: its window, the slice or array it reads or
writes, and a sticky writer's flag. -/
structure ReaderPlaces where
  /-- the window, a variable or the target of a window parameter -/
  window : Pl
  /-- the slice variable `r_data` of a reader or a writer parameter, or the array a local writer
  writes -/
  data : Pl
  /-- the flag `w_ok` of a sticky writer, a variable or the target of a reference parameter -/
  ok? : Option Pl := none

/-- What the reader or writer whose places are `cur` does: a writer's slice or array is exclusive or
mutable, and a sticky writer has a flag. -/
def ReaderPlaces.kind (cur : ReaderPlaces) : ReaderKind :=
  if cur.ok?.isSome then .sticky else if cur.data.ty matches .slice false _ then .read else .write

/-- The name of the slice that the reader `r` reads, `r_data`. -/
def readerData (r : Name) : Name :=
  .mkSimple s!"{r}_data"

/-- The parameters whose final values a function gives back, each with the type of its final
value: the target of an exclusive reference, an exclusive slice's array of the same length, and a
reader's window inside the window it was given. -/
def finalsOf (params : List (Name × MTy)) : List (Name × MTy) :=
  params.filterMap fun
    | (x, ty@(.ref true (.window _))) | (x, ty@(.slice true _)) => some (x, .final x ty)
    | (x, .ref true t) => some (x, t)
    | _ => none

/-! ## Checks -/

/-- The type `&[T]` or `&mut [T]` of a slice, when `stx` is one. -/
partial def sliceType? (stx : Term) (elem : Term → SliceM MTy) : SliceM (Option MTy) := do
  match stx with
  | `(($t)) =>
    sliceType? t elem
  | `(&[$t]) =>
    return some (.slice false (← elem t))
  | `(&mut [$t]) =>
    return some (.slice true (← elem t))
  | _ =>
    return none

/-- The target of the reference type or term `stx`, `&mut T` or `&T`, with whether the reference
is exclusive, when `stx` is one and not a slice. A reference, a slice and a reader are read from
their syntax, because they have no Lean type that keeps their mutability: the normal form passes a
reference's target by value, and `&` has no elaborator. The parser reads `&Cap c` as `&Cap` applied
to `c`, since `&` takes one argument, so the target of such an application is rebuilt as `Cap c`,
at the position of `stx`. -/
partial def refType? {m : Type → Type} [Monad m] [MonadQuotation m] (stx : Term) :
    m (Option (Bool × Term)) :=
  withRef stx do
    match stx with
    | `(($t)) =>
      refType? t
    | `(&[$_]) | `(&mut [$_]) =>
      return none
    | `(&mut $t $args*) =>
      return some (true, ← `($t $args*))
    | `(&$t $args*) =>
      return some (false, ← `($t $args*))
    | `(&mut $t) =>
      return some (true, t)
    | `(&$t) =>
      return some (false, t)
    | _ =>
      return none

/-- Elaborate the type `stx` with Lean, failing at its first error. -/
def elabTypeAt (stx : Term) : TermElabM Expr :=
  withRef stx <|
    withoutErrToSorry do
      let e ← elabType stx
      synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e

/-- The Lean type of a Millipede type, elaborated in the current local context. -/
def MTy.leanExpr (ty : MTy) : TermElabM Expr := do
  elabTypeAt (← ty.lean)

/-- The name of the flag of the sticky writer `w`, `w_ok`. -/
def readerOk (c : Name) : Name :=
  .mkSimple s!"{c}_ok"

/-- The parameters that a parameter `(r : &mut Reader T)`, `(w : &mut Writer T)` or
`(w : &mut StickyWriter T)` stands for: the slice `r_data` it reads or writes, its window `r`, and
a sticky writer's flag `w_ok`. `stx` is the parameter's type, and its target is a reader when Lean
elaborates it to one of those types, under any name or alias. `elem` reads the element type `T`. -/
def readerParams? (c : Name) (stx : Term) (elem : Expr → MetaM MTy) :
    SliceM (Option (List (Name × MTy))) := do
  let some (true, target) ← refType? stx | return none
  if (← refType? target).isSome || target matches `(&[$_]) | `(&mut [$_]) then
    return none
  let ty ← whnfR (← elabTypeAt target)
  let kinds :=
    [(``Millipede.Reader, ReaderKind.read), (``Millipede.Writer, .write),
      (``Millipede.StickyWriter, .sticky)]
  let some (_, kind) := kinds.find? fun (n, _) => ty.isAppOfArity n 1 | return none
  let data := readerData c
  let elemTy ← withRef target (elem ty.appArg!)
  let flag := if kind == .sticky then [(readerOk c, MTy.ref true .bool)] else []
  return some ([(data, .slice (kind != .read) elemTy), (c, .ref true (.window data))] ++ flag)

/-- The names a contract reads readers and writers by, besides the values `vars`, with their values
over the locals `xs` of `vars`: for a reader `r` and its final value `r'`, `r.bytes` and `r'.bytes`
are `Window.rest r_data r` and `Window.rest r_data r'`; for a writer `w` and its final value `w'`,
`w.bytes` and `w'.bytes` are the elements before its position at element type, `w.written` and
`w'.written` read bytes and words as natural numbers, and `w.ok` and `w'.ok` are a sticky writer's
flag. -/
def writerViews (vars : List (Name × MTy)) (xs : Array Expr) : MetaM (List (Name × Expr)) := do
  let value? (x : Name) : Option (MTy × Expr) := do
    let i ← vars.findIdx? (·.1 == x)
    return (vars[i]!.2, ← xs[i]?)
  let views ←
    vars.filterMapM fun (x, ty) => do
        -- a final value is named with a prime, and so are a writer's slice and its flag
        let (base, prime, d) ←
          match ty with
          | .ref true (.window d) =>
            pure (x, "", d)
          | .final base (.ref true (.window d)) =>
            pure (base, "'", d)
          | _ =>
            return none
        let some (_, window) := value? x | return none
        let winName := base.appendAfter prime
        let some (dataTy, data) :=
          value? (d.appendAfter prime) <|> (if prime == "'" then value? d else none)
          | return none
        if dataTy matches .slice false _ then
          let bytes ← mkAppM ``Millipede.Window.rest #[data, window]
          return some [(winName.str "bytes", bytes)]
        let (rawElems, elem) ←
          match dataTy with
          | .slice true elem =>
            pure (← mkAppM ``Millipede.Slice.toList #[data], elem)
          | .final _ (.slice true elem) =>
            pure (← mkAppM ``Vector.toList #[data], elem)
          | _ =>
            return none
        let lo ← mkAppM ``Millipede.Window.lo #[window]
        let bytes ← mkAppM ``Millipede.written #[rawElems, lo]
        -- each byte or word reads as its natural number, as the contract reads a value, and any other
        -- element as itself
        let natElems ←
          match elem with
          | .scalar .u8 =>
            mkAppM ``List.map #[Lean.mkConst ``UInt8.toNat, rawElems]
          | .scalar .u64 =>
            mkAppM ``List.map #[Lean.mkConst ``UInt64.toNat, rawElems]
          | _ =>
            pure rawElems
        let written ← mkAppM ``Millipede.written #[natElems, lo]
        let ok :=
          (value? ((readerOk base).appendAfter prime)).map fun (_, v) => (winName.str "ok", v)
        return some ([(winName.str "bytes", bytes), (winName.str "written", written)] ++ ok.toList)
  return views.flatten

/-- Whether the parameter `x` of a function with the parameters `params` is the window of a writer
without sticky failure, whose end the function's postcondition then says stays where it was. -/
def isWriter (params : List (Name × MTy)) (x : Name) : Bool :=
  match params.lookup x with
  | some (.ref true (.window d)) =>
    (params.lookup d matches some (.slice true _)) && (params.lookup (readerOk x)).isNone
  | _ => false

/-- What every postcondition says of a writer without sticky failure besides what the user writes:
for a writer parameter `w`, `w'.end = w.end`, over the locals `xs` of `vars`. A writer's window
narrows only from the front, which its type does not say, and a caller needs it to show that
there is room for what it writes after a call. -/
def writerFacts (vars : List (Name × MTy)) (xs : Array Expr) : MetaM (List Expr) := do
  let value? (x : Name) : Option Expr := do
    xs[← vars.findIdx? (·.1 == x)]?
  vars.filterMapM fun (x', ty) => do
      let .final x (.ref true (.window _)) := ty | return none
      unless isWriter vars x do
        return none
      let (some w, some w') := (value? x, value? x') | return none
      return some
          (← mkEq (← mkAppM ``Millipede.Window.hi #[w']) (← mkAppM ``Millipede.Window.hi #[w]))

/-- A size literal. -/
def sizeLit (n : Nat) : Ex :=
  .lit .usize n

/-- The slice of all of the array or slice place `p`, shared or exclusive. -/
def wholeSlice (exclusive : Bool) (p : Pl) : Option Ex :=
  match p.ty with
  | .arr _ n => some (.slice exclusive p (sizeLit 0) (sizeLit n))
  | .slice _ _ => some (.slice exclusive p (sizeLit 0) (.len p))
  | _ => none

/-- An argument for a parameter of type `expected` that is accepted as it is or as the slice of all
of it: an array or a slice lent where a slice is expected, and a reader's window lent where a
reader's window is expected. -/
def coerceSlice (expected : MTy) (e : Ex) : Option Ex :=
  match expected, e with
  | .slice x elem, .borrow y p => if p.ty.elemTy == elem && (y || !x) then wholeSlice x p else none
  | .slice x elem, .var id n ty@(.slice true elem') =>
    if elem == elem' then wholeSlice x (.var id n ty) else none
  | .ref true (.window _), .borrow true p => if p.ty matches .window _ then some e else none
  | _, _ => none

/-- The place a variable names, through the reference it holds when it is a reference
parameter. -/
def varPlace (x : Name) (v : SliceVar) : Pl :=
  match v.ty with
  | .ref _ t => .deref (.var v.id x v.ty) t
  | _ => .var v.id x v.ty

/-- The places of the reader or writer that the variable `c` holds. A writer's flag is `c_ok`, a
`Bool` variable or reference parameter, when the slice or array is not shared. -/
def readerOf? (k : SliceChecker) (c : Name) : Option ReaderPlaces := do
  let v ← k.var? c
  let (window, data) ←
    match v.ty with
    | .window d =>
      some (Pl.var v.id c v.ty, d)
    | .ref _ w@(.window d) =>
      some (Pl.deref (.var v.id c v.ty) w, d)
    | _ =>
      none
  let data ←
    match v.target? with
    | some p =>
      some p
    | none =>
      varPlace data <$> k.var? data
  let ok? :=
    if data.ty matches .slice false _ then none
    else
      (k.var? (readerOk c)).filter (·.ty matches .scalar .bool | .ref true (.scalar .bool)) |>.map
        (varPlace (readerOk c))
  return { window, data, ok? }

/-- The bound `lo` or `hi` of a reader's window. -/
def windowBound (window : Pl) (hi : Bool) : Ex :=
  .read (.field window (if hi then 1 else 0) (if hi then `hi else `lo) .usize)

/-- The slice of a reader's window. -/
def windowSlice (window data : Pl) : Ex :=
  .slice false data (windowBound window false) (windowBound window true)

/-- What a reader or writer of each kind offers, for a message. -/
def ReaderKind.members : ReaderKind → String
  | .read =>
    "a reader has `len`, `restSlice`, `peek`, `r[i]`, `advance`, `dropBack`, \
      `takeSlice` and `takeReader`"
  | .write => "a writer has `len`, `pos`, `end` and `put`"
  | .sticky => "a sticky writer has `len`, `pos`, `end`, `ok`, `put` and `finish`"

/-- `w.finish` of a sticky writer: `ok w.pos` when its flag holds, and `err ()` otherwise, a
`Result Unit usize` that the caller must use. -/
def finishEx (cur : ReaderPlaces) (flag : Pl) : Ex :=
  let ty : MTy := .result .unit .usize
  .ite (.read flag) (.ctor ty 0 ``Millipede.Result.ok (windowBound cur.window false))
    (.ctor ty 1 ``Millipede.Result.err .unit) ty

/-- Read the member `f` of the reader or writer `c`: `c.len` of any reader or writer, `c.restSlice`
or `c.peek` of a reader, `c.pos` or `c.end` of a writer, and `c.ok` or `c.finish` of a sticky
writer. -/
def readerMember? (k : SliceChecker) (stx : Syntax) (c f : Name) : SliceM (Option Ex) := do
  let some cur := readerOf? k c | return none
  let lo := windowBound cur.window false
  let hi := windowBound cur.window true
  match f, cur.kind, cur.ok? with
  | `len, _, _ => return some (.bin .sub .usize hi lo)
  | `restSlice, .read, _ => return some (windowSlice cur.window cur.data)
  | `peek, .read, _ => return some (.elem (windowSlice cur.window cur.data) (sizeLit 0) cur.data.ty.elemTy)
  | `pos, .write, _ | `pos, .sticky, _ => return some lo
  | `end, .write, _ | `end, .sticky, _ => return some hi
  | `ok, .sticky, some flag => return some (.read flag)
  | `finish, .sticky, some flag => return some (finishEx cur flag)
  | _, kind, _ => throwErrorAt stx kind.members

/-- The variable and member of a name `c.f` whose prefix names a variable. -/
def splitMember? (k : SliceChecker) (n : Name) : Option (Name × Name) :=
  match n with
  | .str base f => if (k.var? base).isSome then some (base, .mkSimple f) else none
  | _ => none

/-- Check an expression of slices or readers: `&a[lo...<hi]`, `&mut a[lo...<hi]`, and the members
and elements of a reader. -/
def sliceExpr? (k : SliceChecker) (stx : Term) : SliceM (Option Ex) := do
  match stx with
  | `(&mut $a[$lo...<$hi]) => some <$> sliceOf true a lo hi
  | `(&$a[$lo...<$hi]) => some <$> sliceOf false a lo hi
  | `($c:ident[$i]) =>
    let some cur := readerOf? k c.getId | return none
    unless cur.kind == .read do throwErrorAt stx cur.kind.members
    return some (.elem (windowSlice cur.window cur.data) (← k.expr i (some .usize))
      cur.data.ty.elemTy)
  | `($c:ident) =>
    let some (c, f) := splitMember? k c.getId | return none
    readerMember? k stx c f
  | _ => return none
where
  /-- The slice `lo...<hi` of an array or slice place. -/
  sliceOf (exclusive : Bool) (a lo hi : Term) : SliceM Ex := do
    let base ← k.place a
    unless base.ty matches .arr .. | .slice .. do
      throwErrorAt a "only an array or a slice is sliced, but this has type {base.ty.display}"
    if exclusive then
      k.refuse a
      if base.ty matches .slice false _ then
        throwErrorAt a "an exclusive slice is cut only from an array or an exclusive slice"
      let root := base.root.1
      unless (k.var? root).any (·.mutable) do
        throwErrorAt a "`{root}` is not mutable; declare it with `let mut`"
    return .slice exclusive base (← k.expr lo (some .usize)) (← k.expr hi (some .usize))

/-- The window `lo...<hi` assigned to the reader or writer whose window is `window`. -/
def narrow (window : Pl) (lo hi : Ex) : St :=
  .assign window (.mk window.ty [lo, hi])

/-- `w.put b` of a writer: element `w.pos` of its slice or array becomes `b`, and the position
advances by one, with the obligation `w.pos < w.end`. A value that is not an atom is bound first,
so the position is read after it is computed. -/
def putStmts (cur : ReaderPlaces) (b : Ex) (id : Nat) : List St :=
  let (lo, hi) := (windowBound cur.window false, windowBound cur.window true)
  let elem := cur.data.ty.elemTy
  let (bind, b) : List St × Ex :=
    match b with
    | .var .. | .lit .. => ([], b)
    | _ => ([.letDecl id `__mp_put elem false b], .var id `__mp_put elem)
  bind ++
    [.assign (.index cur.data lo elem) b, narrow cur.window (.bin .add .usize lo (sizeLit 1)) hi]

/-- The function that `w.put b` of a sticky writer calls, which writes when there is room and
clears the flag otherwise. A call is read through its contract, which a run of writes composes,
where the branch of each write written in place would be a join for the proof to take apart. -/
def stickyPutFn : Name :=
  `Millipede.Lib.Writer.stickyPut

/-- Check a statement about slices, readers or writers, which may stand for several:
`let mut r := s.reader`, `let mut sub := r.takeReader n`, `let mut w := s.writer`,
`let mut w := s.stickyWriter`, `let x := r.takeSlice n`, `r.advance n`, `r.dropBack n` and
`w.put b`. A slice or a window is never assigned, and a sticky writer's flag is written only by
`put`. -/
def sliceStmts? (k : SliceChecker) (stx : Syntax) : SliceM (Option (List St)) := do
  match stx with
  | `(doElem| let mut $c:ident := $e:term) => readerLet c.getId e true
  | `(doElem| let $c:ident := $e:term) => readerLet c.getId e false
  | `(doElem| $f:ident $n:term) =>
    let some (c, op) := splitMember? k f.getId | return none
    let some cur := readerOf? k c | return none
    let (lo, hi) := (windowBound cur.window false, windowBound cur.window true)
    match op, cur.kind with
    | `advance, .read => return some [narrow cur.window (.bin .add .usize lo (← k.expr n (some .usize))) hi]
    | `dropBack, .read => return some [narrow cur.window lo (.bin .sub .usize hi (← k.expr n (some .usize)))]
    | `put, .write =>
      let b ← k.expr n (some cur.data.ty.elemTy)
      return some (putStmts cur b (← modifyGet fun n => (n, n + 1)))
    | `put, .sticky =>
      unless (← getEnv).contains stickyPutFn do
        throwErrorAt stx "a sticky writer's `put` calls `{stickyPutFn}`; import `Millipede.Lib.Writer`"
      let call ← `($(mkCIdent stickyPutFn) (&mut $(mkIdent c)) (&mut $(mkIdent (readerOk c))) $n)
      return some [.expr (← withRef stx (k.expr call (some .unit)))]
    | _, kind => throwErrorAt stx kind.members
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
      if (readerOf? k x.getId).any (·.kind != .read) then
        throwErrorAt stx "a writer only advances, with `put`"
      throwErrorAt stx "a reader only narrows, with `advance`, `dropBack`, `takeSlice` and \
        `takeReader`"
    if let .str .anonymous s := x.getId then
      let c : Name := .mkSimple (String.ofList (s.toList.take (s.length - 3)))
      if readerOk c == x.getId && ((readerOf? k c).bind (·.ok?)).isSome then
        throwErrorAt stx "the flag of a sticky writer is cleared only by `put`"
    return none
  | _ => return none
where
  /-- `let r := e` when `e` makes a reader or a writer, or takes a slice or reader from a
  reader. -/
  readerLet (x : Name) (e : Term) (mutable : Bool) : SliceM (Option (List St)) := do
    match e with
    | `($f:ident $n:term) =>
      let some (c, op) := splitMember? k f.getId | return none
      unless op == `takeSlice || op == `takeReader do return none
      let some cur := readerOf? k c | return none
      unless cur.kind == .read do throwErrorAt e cur.kind.members
      if op == `takeReader && !mutable then
        throwErrorAt e "a reader narrows, so it is bound by `let mut`"
      let n ← k.expr n (some .usize)
      let (lo, hi) := (windowBound cur.window false, windowBound cur.window true)
      let next := Ex.bin .add .usize lo n
      if op == `takeSlice then
        let id ← modifyGet fun n => (n, n + 1)
        return some [.letDecl id x (.slice false cur.data.ty.elemTy) mutable
          (.slice false cur.data lo next), narrow cur.window next hi]
      let fid ← modifyGet fun n => (n, n + 1)
      let nextVar := Ex.var fid `__mp_frame .usize
      let data := readerData x
      let (did, cid) := (← modifyGet fun n => (n, n + 1), ← modifyGet fun n => (n, n + 1))
      let dataTy : MTy := .slice false cur.data.ty.elemTy
      let window : MTy := .window data
      return some [
        .letDecl fid `__mp_frame .usize false next,
        .letDecl did data dataTy false (.slice false cur.data lo nextVar),
        .letDecl cid x window true (.mk window [sizeLit 0, .len (.var did data dataTy)]),
        narrow cur.window nextVar hi]
    | _ =>
      let made? : Option (Term × Name) ← match e with
        | `($s:ident) => pure <| match s.getId with
          | .str base f => some (mkIdent base, .mkSimple f)
          | _ => none
        | `($s.$f:ident) => match f.getId with
          | .str .anonymous kind => pure (some (s, .mkSimple kind))
          | .str pre kind => do
            let s' ← pre.components.foldlM (init := s) fun acc c =>
              `((($acc)).$(mkIdent c):ident)
            pure (some (s', .mkSimple kind))
          | _ => pure none
        | _ => pure none
      let some (source, kind) := made? | return none
      match kind with
      | `reader => some <$> readerMade x e mutable source
      | `writer => some <$> writerMade x e mutable source false
      | `stickyWriter => some <$> writerMade x e mutable source true
      | _ => return none
  /-- `let mut r := source.reader`, which binds the slice of all of `source` to `r_data`. -/
  readerMade (x : Name) (e : Term) (mutable : Bool) (source : Term) : SliceM (List St) := do
    unless mutable do throwErrorAt e "a reader narrows, so it is bound by `let mut`"
    let base ← k.place source
    let some whole := wholeSlice false base
      | throwErrorAt source "a reader reads an array or a slice, but this has type \
          {base.ty.display}"
    let data := readerData x
    let (did, cid) := (← modifyGet fun n => (n, n + 1), ← modifyGet fun n => (n, n + 1))
    let dataTy : MTy := .slice false base.ty.elemTy
    let window : MTy := .window data
    return [.letDecl did data dataTy false whole,
      .letDecl cid x window true (.mk window [sizeLit 0, .len (.var did data dataTy)])]
  /-- `let mut w := source.writer` or `source.stickyWriter`, a window over all of `source`, which
  is an exclusive slice parameter, a mutable array variable or the array of a `&mut` parameter, and
  for a sticky writer the flag `w_ok`, which starts true. -/
  writerMade (x : Name) (e : Term) (mutable : Bool) (source : Term) (sticky : Bool) :
      SliceM (List St) := do
    unless mutable do throwErrorAt e "a writer advances, so it is bound by `let mut`"
    k.refuse source
    let base ← k.place source
    let (root, hi, target?) ← match base with
      | .var _ n (.slice true _) => pure (n, Ex.len base, none)
      | .var _ n (.arr _ len) | .deref (.var _ n _) (.arr _ len) =>
        pure (n, sizeLit len, none)
      | _ =>
        match base.ty with
        | .arr _ len =>
          if (← placeTerm? base).isSome then pure (base.root.1, sizeLit len, some base)
          else throwErrorAt source "a writer writes an exclusive slice parameter or an array \
              variable, but this is not one"
        | _ => throwErrorAt source "a writer writes an exclusive slice parameter or an array \
            variable, but this is not one"
    unless (k.var? root).any (·.mutable) do
      throwErrorAt source "`{root}` is not mutable; declare it with `let mut`"
    let window : MTy := .window root
    let cid ← modifyGet fun n => (n, n + 1)
    if let some target := target? then
      modifyEnv fun env => writerTargetExt.setState env ((cid, target) :: writerTargetExt.getState env)
    let flag ← if sticky then do
        let fid ← modifyGet fun n => (n, n + 1)
        pure [St.letDecl fid (readerOk x) .bool true (.lit .bool 1)]
      else pure []
    return flag ++ [.letDecl cid x window true (.mk window [sizeLit 0, hi])]

/-- The term that lends the slice or array a reader or writer reads or writes, or a sticky
writer's flag, as an argument: a slice variable as it is, and anything else as `&mut p`. -/
def lendTerm (p : Pl) : SliceM Term :=
  match p with
  | .var _ n (.slice ..) => pure (mkIdent n)
  | _ => do
    let some t ← placeTerm? p | throwError "a reader of no variable"
    `(&mut $t)

/-- The arguments of a call as the callee's parameters take them: an argument `&mut r` for a
reader parameter stands for the reader's slice and then its window, and for a sticky writer
parameter, for those and then the writer's flag. A sticky writer is lent to a writer parameter
without its flag, and a writer to a reader parameter not at all. -/
def readerArgs (k : SliceChecker) (params : List (Name × MTy)) (args : Array Term) :
    SliceM (Array Term) := do
  let rec go : List (Name × MTy) → List Term → SliceM (List Term)
    | (d, .slice exclusive _) :: w@(wn, .ref true (.window d')) :: ps, a :: as => do
      unless d == d' do
        return a :: (← go (w :: ps) as)
      let (kind, ps) :=
        match exclusive, ps with
        | false, _ => (ReaderKind.read, ps)
        | true, (f, .ref true (.scalar .bool)) :: rest =>
          if f == readerOk wn then (.sticky, rest) else (.write, ps)
        | true, _ => (.write, ps)
      let a' : Term :=
        match a with
        | `(($t)) => t
        | t => t
      let `(&mut $c:ident) := a'
        | throwErrorAt a "a reader parameter takes `&mut r` of a reader `r`"
      let some cur := readerOf? k c.getId | throwErrorAt a "`{c.getId}` is not a reader"
      let fits :=
        match kind, cur.kind with
        | .read, .read | .write, .write | .write, .sticky | .sticky, .sticky => true
        | _, _ => false
      unless fits do
        throwErrorAt a "this parameter takes {kindName kind}, and `{c.getId}` is {kindName cur.kind}"
      let flag ←
        match kind, cur.ok? with
        | .sticky, some flag =>
          pure [← lendTerm flag]
        | _, _ =>
          pure []
      return (← lendTerm cur.data) :: a :: flag ++ (← go ps as)
    | _ :: ps, a :: as => return a :: (← go ps as)
    | _, as => return as
  return (← go params args.toList).toArray
where
  /-- A kind of reader or writer as a message names it. -/
  kindName : ReaderKind → String
    | .read => "a reader"
    | .write => "a writer"
    | .sticky => "a sticky writer"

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
