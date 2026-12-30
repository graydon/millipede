module

public import Millipede.Compile.LowerCorrect
public import Millipede.Compile.BorrowSound

/-!
# The simulation relation of lower

The proof of `Lower.Statement` follows one call of a lowered function through its body, term by
term, keeping the relation `Inv` between the Core state and the Flat state. `ExpSim` says that a
term's lowered code keeps it: when `Inv` holds before the term and the Core term finishes, the
Flat code finishes the same way, with `Inv` after it and the term's value at its destination.

Every cell of the Core store has a home in the Flat state, a `Cell`: a slot, two slots or bytes of
the data block for a variable, and the address the caller passed for a parameter's target. A
reference is a path into the store, held as the address of the path's bytes that `pathHome`
finds, and a value in memory is its encoding with references as addresses, `Ty.encodeIn`.
`Inv` also keeps what a call must leave of the caller's memory, and that every reference points
at an older cell, so the end of a scope leaves no reference to it. Only `Allocated` depends on
the allocation state, and `Inv.realloc` moves `Inv` to a later one.

`Inv.cost` bounds the cost Flat has charged by `work + 1` units for each step Core has counted,
where `work`, the function's, bounds the iterations of the word loops of any one node's code: a
node's tick and its own word loops are paid for by its step.
-/

namespace Millipede.Lower.Sim

open Millipede.Core

/-! ## Cells and addresses -/

/-- Where one cell of the Core store lives in the Flat state. This is data. -/
public inductive Place where
  /-- nowhere, for a value of `Unit` -/
  | none
  /-- one frame slot, for a scalar or a reference -/
  | slot (n : Nat)
  /-- slots `n` and `n + 1`, for a slice's address and length -/
  | pair (n : Nat)
  /-- the bytes from an address -/
  | mem (addr : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- One cell of the Core store as the Flat state holds it: its type, where it lives, and whether
the lowered code may write it. This is data. -/
public structure Cell where
  /-- the type of the cell's value -/
  ty : Ty
  /-- where the value lives -/
  place : Place
  /-- whether the code may write the cell -/
  writable : Bool
  deriving DecidableEq, Repr, Inhabited

/-- The cell of a variable of a frame whose data block is at `dataAddr`. -/
@[expose]
public def varCell (width : Width) (dataAddr : Nat) (v : Var) : Cell :=
  match v.home with
  | .none => ⟨v.ty, .none, v.writable⟩
  | .slot n =>
    if Ty.isWide width v.ty then ⟨v.ty, .pair n, v.writable⟩
    else
      match v.ty with
      | .slice _ _ => ⟨v.ty, .pair n, v.writable⟩
      | _ => ⟨v.ty, .slot n, v.writable⟩
  | .frame off => ⟨v.ty, .mem (dataAddr + off), v.writable⟩

/-- The slots a cell occupies. -/
@[expose]
public def Cell.slots (cell : Cell) : List Nat :=
  match cell.place with
  | .slot n => [n]
  | .pair n => [n, n + 1]
  | _ => []

/-- Whether a cell holds a reference, which no lowered code writes once the cell is bound,
because the checks refuse an assignment of a reference. -/
@[expose]
public def Cell.isRef (cell : Cell) : Bool :=
  match cell.ty with
  | .ref _ _ => true
  | _ => false

/-- The address of the part of a value of type `ty` at address `addr` that a list of field and
element numbers selects, and the part's type, or `none` when a field does not exist or an index
is out of range, so that a value of the type has a part at every list it accepts. -/
@[expose]
public def selAddr (width : Width) : Ty → Nat → List Nat → Option (Nat × Ty)
  | ty, addr, [] => some (addr, ty)
  | .struct fields _, addr, k :: rest =>
    match fields.get? k, (fields.fieldOffsets width)[k]? with
    | some fty, some off => selAddr width fty (addr + off) rest
    | _, _ => none
  | .arr elem len, addr, i :: rest =>
    if i < len then selAddr width elem (addr + i * elem.size width) rest else none
  | _, _, _ :: _ => none

/-- The cell at a level of the store, counted from the oldest, given the cells innermost
first. -/
@[expose]
public def cellAt (cells : List Cell) (level : Nat) : Option Cell :=
  if level < cells.length then cells[cells.length - 1 - level]? else none

/-- Where the place at a path lives when its cell lives in memory: its address, its type, and
whether its cell may be written. This is data. -/
public structure PathHome where
  /-- the address of the place's bytes -/
  addr : Nat
  /-- the place's type -/
  ty : Ty
  /-- whether the place's cell may be written -/
  writable : Bool
  deriving DecidableEq, Repr

/-- Where a path's place lives, when its cell lives in memory. -/
@[expose]
public def pathHome (width : Width) (cells : List Cell) (path : Path) : Option PathHome :=
  match cellAt cells path.root with
  | some ⟨ty, .mem addr, writable⟩ =>
    (selAddr width ty addr path.sel).map fun found => ⟨found.1, found.2, writable⟩
  | _ => none

/-- The word of a reference of type `.ref exclusive target` to a path: the address of the path's
place, when the place has the type `target` and, for an exclusive reference, may be written. -/
@[expose]
public def refAddr (homeOf : Path → Option PathHome) (exclusive : Bool) (target : Ty)
    (path : Path) : Option Nat :=
  match homeOf path with
  | some home =>
    if home.ty = target ∧ (!exclusive || home.writable) = true then some home.addr else none
  | none => none

/-! ## Values in memory -/

mutual
/-- The bytes of a value of a type with padding zero, where a reference is the address
`refAddr` gives its path, or `none` when the value is not of the type. It is `Ty.encode` on every
type that holds no reference. A slice has no bytes, because it lives only in slots. -/
@[expose]
public def Ty.encodeIn (width : Width) (homeOf : Path → Option PathHome) :
    Ty → Val → Option (List UInt8)
  | .unit, v =>
    match v with
    | .unit => some []
    | _ => none
  | .scalar s, v => Ty.encode width (.scalar s) v
  | .arr elem len, v =>
    match v with
    | .agg elems =>
      if elems.length = len then (elems.mapM (Ty.encodeIn width homeOf elem)).map List.flatten
      else none
    | _ => none
  | .struct fields _, v =>
    match v with
    | .agg elems =>
      (TyList.encodeFieldsIn width homeOf fields elems 0).map fun bytes =>
        bytes ++ Layout.zeros ((Layout.structShape (fields.shapes width)).size - bytes.length)
    | _ => none
  | .enum payloads _, v =>
    match v with
    | .enum tag payload =>
      if tag < 2 ^ width.bits then
        (TyList.encodeAtIn width homeOf payloads tag payload).map
          (Layout.enumBytes width (payloads.shapes width) tag)
      else none
    | _ => none
  | .ref exclusive target, v =>
    match v with
    | .ref path =>
      (refAddr homeOf exclusive target path).map fun addr => Memory.natBytes addr width.bytes
    | _ => none
  | .slice _ _, _ => none
  | .slots elem len, v => Ty.encode width (.slots elem len) v
/-- The bytes of a structure's fields from `offset`, as `TyList.encodeFields` gives them, with
references as their addresses. -/
@[expose]
public def TyList.encodeFieldsIn (width : Width) (homeOf : Path → Option PathHome) :
    TyList → List Val → Nat → Option (List UInt8)
  | .nil, vs, _ =>
    match vs with
    | [] => some []
    | _ :: _ => none
  | .cons t ts, vs, offset =>
    match vs with
    | v :: rest =>
      let start := Layout.roundUp offset (t.align width)
      match Ty.encodeIn width homeOf t v,
        TyList.encodeFieldsIn width homeOf ts rest (start + t.size width) with
      | some here, some later => some (Layout.zeros (start - offset) ++ here ++ later)
      | _, _ => none
    | [] => none
/-- The bytes of the payload of constructor `tag`, with references as their addresses. -/
@[expose]
public def TyList.encodeAtIn (width : Width) (homeOf : Path → Option PathHome) :
    TyList → Nat → Val → Option (List UInt8)
  | .nil, _, _ => none
  | .cons t ts, tag, v =>
    match tag with
    | 0 => Ty.encodeIn width homeOf t v
    | k + 1 => TyList.encodeAtIn width homeOf ts k v
end

/-- The word that holds a scalar or a reference of a type: a scalar's word is `Scalar.word` of
its number, which sign-extends an `Int32`. -/
@[expose]
public def wordOf (width : Width) (homeOf : Path → Option PathHome) : Ty → Val → Option Nat
  | .scalar _, .scalar s n => if s.bytes width ≤ width.bytes then some (s.word width n) else none
  | .ref exclusive target, .ref path => refAddr homeOf exclusive target path
  | _, _ => none

/-- Whether slots `n` and `n + 1` hold a slice of type `.slice exclusive elem`: the address of
its first element and its length, where the slice's array is a place of an array type with at
least `start + len` elements of type `elem`, writable when the slice is exclusive. -/
@[expose]
public def SliceHolds (width : Width) (homeOf : Path → Option PathHome)
    (fst : Flat.State width.bits) (n : Nat) (exclusive : Bool) (elem : Ty) (array : Path)
    (start len : Nat) : Prop :=
  ∃ home count,
    homeOf array = some home ∧
      home.ty = .arr elem count ∧
      start + len ≤ count ∧
      (!exclusive || home.writable) = true ∧
      len < 2 ^ width.bits ∧
      fst.frame.slots n = BitVec.ofNat width.bits (home.addr + start * elem.size width) ∧
      fst.frame.slots (n + 1) = BitVec.ofNat width.bits len

/-- Whether the Flat state `fst` holds the value `v` of a cell: `()` in a cell of type `Unit`,
which lives nowhere, a word in its slot, a slice's address and length in its two slots, or the
value's bytes in memory. -/
@[expose]
public def Holds (width : Width) (homeOf : Path → Option PathHome) (fst : Flat.State width.bits)
    (cell : Cell) (v : Val) : Prop :=
  match cell.place with
  | .none => cell.ty = .unit ∧ v = .unit
  | .slot n =>
    cell.ty.admits width v = true ∧
      ∃ w, wordOf width homeOf cell.ty v = some w ∧ fst.frame.slots n = BitVec.ofNat width.bits w
  | .pair n =>
    match cell.ty, v with
    | .slice exclusive elem, .slice array start len =>
      SliceHolds width homeOf fst n exclusive elem array start len
    | .scalar s, .scalar s' val =>
      s = s' ∧
        width.bytes < s.bytes width ∧
        cell.ty.admits width v = true ∧
        fst.frame.slots n = BitVec.ofNat width.bits (val % 2 ^ width.bits) ∧
        fst.frame.slots (n + 1) = BitVec.ofNat width.bits (val / 2 ^ width.bits)
    | _, _ => False
  | .mem addr =>
    ∃ bytes,
      Ty.encodeIn width homeOf cell.ty v = some bytes ∧ fst.mem.readBytes addr bytes.length = bytes

/-! ## One run of a lowered function -/

/-- What is fixed for one run of a lowered function: the contexts, where its data block lies, the
free stack, the caller's memory and the spans it passed, the cells of the targets of its
reference and slice parameters, the address of the hidden result buffer, and the function's
`work`. This is data. -/
public structure Run (width : Width) where
  /-- the Core context -/
  core : Core.Ctx
  /-- the Flat context -/
  flat : Flat.Ctx width.bits
  /-- the address of the data block -/
  dataAddr : Nat
  /-- the size of the data block -/
  dataBytes : Nat
  /-- the free stack of the call -/
  free : Nat → Bool
  /-- the caller's memory at the call -/
  entry : Memory
  /-- the spans the caller passed -/
  spans : List Span
  /-- the cells of the parameters' targets, innermost first, below the variables -/
  targets : List Cell
  /-- the address of the hidden result buffer, or 0 when there is none -/
  hidden : Nat
  /-- the function's `work`, which bounds the cost of one node's own word loops -/
  work : Nat

/-- The cells of the store, innermost first: the variables in scope, then the parameters'
targets. -/
@[expose]
public def cellsOf {width : Width} (run : Run width) (scope : Scope) : List Cell :=
  scope.vars.map (varCell width run.dataAddr) ++ run.targets

/-- Where a path's place lives in a run with these variables in scope. -/
@[expose]
public def homeIn {width : Width} (run : Run width) (scope : Scope) (path : Path) :
    Option PathHome :=
  pathHome width (cellsOf run scope) path

/-- The bytes `[addr, addr + len)` of a cell that lives in memory. -/
@[expose]
public def Cell.span (width : Width) (cell : Cell) : Option Span :=
  match cell.place with
  | .mem addr => some ⟨addr, cell.ty.size width, cell.writable⟩
  | _ => none

/-- Two cells in memory share no byte when either may be written. -/
@[expose]
public def CellsApart (width : Width) (cells : List Cell) : Prop :=
  ∀ i j : Nat,
    i ≠ j →
      ∀ s t : Span,
        (cells[i]?.bind (Cell.span width)) = some s →
          (cells[j]?.bind (Cell.span width)) = some t →
          (s.exclusive || t.exclusive) = true → s.disjoint t = true

/-- The slot of the hidden result pointer, when the function returns its result through one. -/
@[expose]
public def hiddenSlots (scope : Scope) : List Nat :=
  match scope.result with
  | .hidden _ => [scope.hiddenSlot]
  | _ => []

/-- Whether a byte may be changed by the run: it is in the free stack or in an exclusive span
the caller passed. -/
@[expose]
public def Run.mayWrite {width : Width} (run : Run width) (a : Nat) : Prop :=
  run.free a = true ∨ ∃ span ∈ run.spans, span.exclusive = true ∧ span.contains a = true

/-- What holds of a run whatever the point of its body: the widths agree, the free stack is
covered by no region of the caller's memory and holds the data block, which ends below
`2 ^ bits`, and the targets' cells lie outside the free stack. This is proof-only evidence. -/
public structure RunOk {width : Width} (run : Run width) : Prop where
  /-- Core evaluates with the target's width -/
  coreWidth : run.core.width = width
  /-- no region of the caller's memory covers the free stack -/
  free : ∀ a, run.free a = true → (run.entry.regions.any fun region => region.contains a) = false
  /-- the data block lies in the free stack -/
  block : ∀ a, run.dataAddr ≤ a → a < run.dataAddr + run.dataBytes → run.free a = true
  /-- the data block ends below `2 ^ bits` -/
  blockEnd : run.dataAddr + run.dataBytes ≤ 2 ^ width.bits
  /-- the targets' cells lie outside the free stack -/
  targets :
    ∀ c ∈ run.targets, ∀ s, c.span width = some s → ∀ a, s.contains a = true → run.free a = false

/-- Where a scope's cells lie in a Flat state's memory: each cell's span ends below `2 ^ bits`
and is readable, and a cell the code may write is writable and lies where the run may write.
This is proof-only evidence. -/
@[expose]
public def SpansOk {width : Width} (run : Run width) (scope : Scope) (mem : Memory) : Prop :=
  ∀ c ∈ cellsOf run scope,
    ∀ s,
      c.span width = some s →
        s.addr + s.len ≤ 2 ^ width.bits ∧
          mem.readable s.addr s.len = true ∧
          (c.writable = true →
            mem.writable s.addr s.len = true ∧ ∀ a, s.contains a = true → run.mayWrite a)

/-- The hidden result buffer of a function that returns `bytes` bytes through one: it ends below
`2 ^ bits`, is writable, lies in exclusive spans outside the free stack, and shares no byte with
a cell. This is proof-only evidence. -/
@[expose]
public def HiddenOk {width : Width} (run : Run width) (scope : Scope) (mem : Memory) : Prop :=
  ∀ bytes,
    scope.result = .hidden bytes →
      run.hidden + bytes ≤ 2 ^ width.bits ∧
        mem.writable run.hidden bytes = true ∧
        (∀ a,
          run.hidden ≤ a →
            a < run.hidden + bytes →
            run.free a = false ∧
              ∃ span ∈ run.spans, span.exclusive = true ∧ span.contains a = true) ∧
        ∀ c ∈ cellsOf run scope,
          ∀ s, c.span width = some s → s.disjoint ⟨run.hidden, bytes, true⟩ = true

/-- The cells of a scope lie in storage allocated before the allocation state `alloc`: their
slots and the hidden pointer's are below its first free slot, and the variables' bytes are below
the top of its data block, which is at most the data block's size so far. This is proof-only
evidence. -/
public structure Allocated {width : Width} (run : Run width) (scope : Scope) (alloc : Alloc) :
    Prop where
  /-- the cells' slots are below the first free slot and not the hidden pointer's -/
  slots : ∀ n ∈ (cellsOf run scope).flatMap Cell.slots, n < alloc.nextSlot ∧ n ∉ hiddenSlots scope
  /-- the hidden pointer's slot is below the first free slot -/
  hidden : ∀ n ∈ hiddenSlots scope, n < alloc.nextSlot
  /-- the variables' bytes in the data block lie below its top -/
  data : ∀ v ∈ scope.vars, ∀ off, v.home = .frame off → off + v.ty.size width ≤ alloc.dataTop
  /-- the top of the data block is at most its size so far -/
  top : alloc.dataTop ≤ alloc.dataMax

/-- The relation between a Core state and a Flat state at a point of a lowered body whose
variables are `scope.vars`, lowered with allocation state `alloc`. This is proof-only
evidence. -/
public structure Inv {width : Width} (run : Run width) (scope : Scope) (alloc : Alloc)
    (st : Core.State) (fst : Flat.State width.bits) : Prop where
  /-- what holds of the run -/
  runOk : RunOk run
  /-- the scope has the target's width -/
  scopeWidth : scope.width = width
  /-- every cell holds its Core value -/
  cells :
    st.cells.length = (cellsOf run scope).length ∧
      ∀ (i : Nat) cell v,
        (cellsOf run scope)[i]? = some cell →
          st.cells[i]? = some v → Holds width (homeIn run scope) fst cell v
  /-- the cells' slots are distinct -/
  slots : ((cellsOf run scope).flatMap Cell.slots).Nodup
  /-- the cells lie in allocated storage -/
  allocated : Allocated run scope alloc
  /-- the cells that may be written share no byte with another cell -/
  apart : CellsApart width (cellsOf run scope)
  /-- the cells' spans are readable and, when they may be written, writable -/
  spans : SpansOk run scope fst.mem
  /-- the hidden result buffer is writable and apart from the cells -/
  hiddenBuf : HiddenOk run scope fst.mem
  /-- the frame's data block is the run's -/
  dataAddr : fst.frame.dataAddr = run.dataAddr
  /-- the regions are the caller's and the data block's -/
  regions : fst.mem.regions = frameRegion run.dataAddr run.dataBytes :: run.entry.regions
  /-- outside the free stack and the exclusive spans, memory is the caller's -/
  untouched :
    ∀ a,
      run.free a = false →
        (∀ span ∈ run.spans, span.exclusive → span.contains a = false) →
        fst.mem.bytes a = run.entry.bytes a
  /-- the events are Core's -/
  world : fst.world = st.world
  /-- the hidden pointer's slot holds the hidden buffer's address -/
  hidden : ∀ n ∈ hiddenSlots scope, fst.frame.slots n = BitVec.ofNat width.bits run.hidden
  /-- every reference in the store points at a cell older than its own, so dropping the newest
  cell leaves no reference to it -/
  refsDown : Borrow.NoAlias.pointsDown st = true
  /-- the cost Flat has charged is at most `work + 1` units for each step Core has counted -/
  cost : fst.cost ≤ (run.work + 1) * st.steps

/-! ## Destinations -/

/-- Where a destination's value lives, as a cell of type `ty` would, or `none` when the value is
discarded. -/
@[expose]
public def destCell {width : Nat} (fst : Flat.State width) (ty : Ty) : Dest → Option Cell
  | .none => none
  | .slot n => some ⟨ty, .slot n, true⟩
  | .pair n => some ⟨ty, .pair n, true⟩
  | .mem a o => some ⟨ty, .mem (effectiveAddr (fst.frame.slots a) o), true⟩
  | .wide _ _ => none

/-- The slots an operand reads. -/
@[expose]
public def operandSlots : Flat.Operand → List Nat
  | .slot n => [n]
  | .imm _ => []

/-- The slots a destination reads or writes. -/
@[expose]
public def destSlots : Dest → List Nat
  | .none => []
  | .slot n => [n]
  | .pair n => [n, n + 1]
  | .mem a _ => [a]
  | .wide lo hi => operandSlots lo ++ operandSlots hi

/-- Whether a destination's kind fits a value of type `ty`: one slot for a word, two slots for a
slice or wide scalar, memory for anything but a slice. -/
@[expose]
public def destFits (width : Width) (ty : Ty) : Dest → Bool
  | .none => true
  | .slot _ => Ty.isWord width ty
  | .pair _ =>
    match ty with
    | .slice _ _ => true
    | _ => Ty.isWide width ty
  | .mem _ _ =>
    match ty with
    | .slice _ _ => false
    | _ => true
  | .wide _ _ => Ty.isWide width ty

/-- Whether a destination may receive a value of type `ty`: its slots lie below the first free
slot, its kind fits the type, and it is storage that no cell occupies, inside the data block below
its top. This is proof-only evidence. -/
public structure DestOk {width : Width} (run : Run width) (scope : Scope) (alloc : Alloc)
    (fst : Flat.State width.bits) (ty : Ty) (dest : Dest) : Prop where
  /-- the destination's slots were allocated before the term -/
  below : ∀ n ∈ destSlots dest, n < alloc.nextSlot ∧ n ∉ hiddenSlots scope
  /-- the destination's kind fits the type -/
  fits : destFits width ty dest = true
  /-- the destination shares no slot or byte with a cell, and its bytes, if it has any, are in
  the data block -/
  fresh :
    (∀ n ∈ destSlots dest, (∀ cell ∈ cellsOf run scope, n ∉ cell.slots)) ∧
      (∀ cell,
        destCell fst ty dest = some cell →
          ∀ s,
            cell.span width = some s →
              0 < s.len →
              run.dataAddr ≤ s.addr ∧
                s.addr + s.len ≤ run.dataAddr + alloc.dataTop ∧
                ∀ c ∈ cellsOf run scope, ∀ t, c.span width = some t → s.disjoint t)
  /-- the address of bytes in memory is the slot's number plus the offset, with no wrap -/
  noWrap :
    ∀ a o, dest = .mem a o → 0 < ty.size width → (fst.frame.slots a).toNat + o < 2 ^ width.bits

/-! ## Finishing a term -/

/-- Whether result words and memory represent a value returned from the function, as
`resultRepresents` says for the function's result class. -/
@[expose]
public def Returns {width : Width} (run : Run width) (scope : Scope) (v : Val)
    (vals : List (Word width.bits)) (mem : Memory) : Prop :=
  resultRepresents width scope.result scope.resultTy v [run.hidden] (vals.map (·.toNat)) mem = true

/-- The slots a destination is written through. -/
@[expose]
public def destWrites : Dest → List Nat
  | .slot n => [n]
  | .pair n => [n, n + 1]
  | .wide lo hi => operandSlots lo ++ operandSlots hi
  | _ => []

/-- What the code of a term of type `ty` leaves alone, from `fst₀` before it to `fst` after it:
every slot allocated before it that is neither the destination's nor a writable cell's other than
a reference's, and every byte of the data block below its top that lies in no cell and not at the
destination. The term's own temporaries lie above both, so a term after it finds what it left
there. This is proof-only evidence. -/
public structure Keeps {width : Width} (run : Run width) (scope : Scope) (alloc : Alloc)
    (ty : Option Ty) (dest : Dest) (fst₀ fst : Flat.State width.bits) : Prop where
  /-- the slots of no writable cell but a reference's and not of the destination keep their
  words -/
  slots :
    ∀ n,
      n < alloc.nextSlot →
        (∀ c ∈ cellsOf run scope, n ∈ c.slots → c.isRef = true ∨ c.writable = false) →
        n ∉ destWrites dest → fst.frame.slots n = fst₀.frame.slots n
  /-- the bytes of the data block of no cell and not of the destination keep their values -/
  bytes :
    ∀ a,
      run.dataAddr ≤ a →
        a < run.dataAddr + alloc.dataTop →
        (∀ c ∈ cellsOf run scope, ∀ s, c.span width = some s → s.contains a = false) →
        (∀ t cell,
          ty = some t →
            destCell fst₀ t dest = some cell →
            ∀ s, cell.span width = some s → s.contains a = false) →
        fst.mem.bytes a = fst₀.mem.bytes a

/-- How the Flat code of a term of type `ty`, whose value goes to `dest`, run from `fst₀`,
finishes when the Core term finishes with `out`: normally with the value at the destination,
which only a term with a type does, and which is `()` when the type is `Unit`, by `br 2` for
`break` and `br 0` for `continue`, or by returning words that represent the returned value, with
`Inv` after it in every case. When the code does not return, it keeps what `Keeps` says. -/
@[expose]
public def Finish {width : Width} (run : Run width) (scope : Scope) (alloc : Alloc) (ty : Option Ty)
    (dest : Dest) (fst₀ : Flat.State width.bits) (out : Core.Outcome) :
    Flat.Outcome width.bits → Prop
  | .normal fst =>
    Keeps run scope alloc ty dest fst₀ fst ∧
      match out.signal with
      | .normal v =>
        (∃ t, ty = some t ∧ (t = .unit → v = .unit)) ∧
          Inv run scope alloc out.state fst ∧
          ∀ t cell,
            ty = some t →
              destCell fst t dest = some cell → Holds width (homeIn run scope) fst cell v
      | _ => False
  | .branch depth fst =>
    Keeps run scope alloc ty dest fst₀ fst ∧
      (out.signal = .brk ∧ depth = 2 ∨ out.signal = .cont ∧ depth = 0) ∧
      Inv run scope alloc out.state fst
  | .ret vals fst =>
    ∃ v, out.signal = .ret v ∧ Returns run scope v vals fst.mem ∧ Inv run scope alloc out.state fst
  | _ => False

/-! ## The simulation of one term -/

/-- The free stack of a callee of a run: the run's, without its data block. -/
@[expose]
public def calleeFree {width : Width} (run : Run width) (a : Nat) : Bool :=
  run.free a && !(run.dataAddr ≤ a && a < run.dataAddr + run.dataBytes)

/-- What a run's environment does for the calls of a term: its Millipede callees and C
functions realise their Core meanings, and the target's model of its system calls agrees with
Core's. This is proof-only evidence, the part of `Lower.Premises` about one term. -/
public structure Callees {width : Width} (run : Run width) (e : Exp) : Prop where
  /-- the Millipede callees realise their Core meanings -/
  fns : EnvRealises width (calleeFree run) (callSites e) run.core.env run.flat.env
  /-- the C functions realise Core's extern calls of them, up to the bytes above a narrow
  result -/
  externs :
    ∀ sym sig,
      (sym, sig) ∈ externSites e →
        RealisesC width (calleeFree run) sig
          (fun vals world => run.core.callExtern (.cfn sym) sig vals world)
          fun world words mem out =>
          run.flat.env sym world (words.map (BitVec.ofNat width.bits)) mem = some out
  /-- the target's model of each system call agrees with Core's -/
  syscalls :
    ∀ number sig, (number, sig) ∈ syscallSites e → SyscallAgrees width run.flat.syscalls number sig
  /-- the system calls are answered by Core's oracle -/
  oracle : run.flat.oracle = run.core.oracle

/-- One lowering of a term: the scope and destination it was lowered with, the allocation state
before and after, and the code. This is data. -/
public structure Lowered where
  /-- the scope the term was lowered in -/
  scope : Scope
  /-- where the term's value goes -/
  dest : Dest
  /-- the allocation state before the term -/
  before : Alloc
  /-- the allocation state after the term -/
  after : Alloc
  /-- the code -/
  code : Flat.Stmt

/-- How the checks saw a term: the checker's context, the term's type, which is `none` when it
never finishes normally, the live loans and the levels used after the term. This is data. -/
public structure Checked where
  /-- the type checker's context -/
  ctx : Check.Ctx
  /-- the term's type -/
  ty : Option Ty
  /-- the loans of the borrow checker -/
  loans : List Borrow.Loan
  /-- the levels of the variables used after the term -/
  liveAfter : List Nat

/-- The checker's context describes a scope: the same width, variable types, loop and result
type. This is proof-only evidence. -/
public structure Agrees (scope : Scope) (ctx : Check.Ctx) : Prop where
  /-- the width is the scope's -/
  width : ctx.width = scope.width
  /-- the variables have the scope's types -/
  vars : ctx.vars.map (·.ty) = scope.vars.map (·.ty)
  /-- the term is inside a loop exactly when the scope says so -/
  inLoop : ctx.inLoop = scope.inLoop
  /-- the result type is the scope's -/
  result : ctx.result = scope.resultTy
  /-- the scope's result class is the result type's -/
  resultClass : ResultClass.ofTy scope.width scope.resultTy = .ok scope.result
  /-- a variable may be written exactly when the checker bound it by `let` -/
  writable : ctx.vars.map (·.binder == .local) = scope.vars.map (·.writable)

/-- What the borrow checker guarantees at a visit of a run: the visit is `Visit.sound`, and the
value of a term that finishes points below the term's own cells. This is proof-only evidence. -/
@[expose]
public def VisitOk (width : Width) (ctx : Core.Ctx) (visit : Borrow.NoAlias.Visit) : Prop :=
  visit.sound width = true ∧ visit.valueBelow ctx

/-- Everything `ExpSim` assumes of one term before it runs: how it was lowered and checked,
what its callees do, and the relation of the states. This is proof-only evidence. -/
public structure Before {width : Width} (run : Run width) (low : Lowered) (chk : Checked) (e : Exp)
    (st : Core.State) (fst : Flat.State width.bits) : Prop where
  /-- the term was lowered to the code -/
  lowered : lowerExp low.scope e low.dest low.before = .ok (low.code, low.after)
  /-- the data block holds everything the term allocates -/
  fits : low.after.dataMax ≤ run.dataBytes
  /-- the function's `work` counts the word loops of the term -/
  workFits : low.after.work ≤ run.work
  /-- the term passed the type checker -/
  typed : Check.typeOf chk.ctx e = .ok chk.ty
  /-- the term passed the borrow checker -/
  borrowed : ∃ result, Borrow.borrowExp chk.ctx chk.loans chk.liveAfter e = .ok result
  /-- the checker's context describes the scope -/
  agrees : Agrees low.scope chk.ctx
  /-- the callees realise their meanings -/
  callees : Callees run e
  /-- the states are related -/
  inv : Inv run low.scope low.before st fst
  /-- the borrow checker's guarantee holds at every point of the term's run: each call is
  passed exclusive references that overlap no other argument, references point at older cells,
  and a term's value points below its cells -/
  sound : ∀ visit ∈ Borrow.NoAlias.visits run.core e st, VisitOk width run.core visit
  /-- the destination may receive the term's value -/
  dest : ∀ t, chk.ty = some t → DestOk run low.scope low.before fst t low.dest

/-- The lowered code of a term simulates it: from related states, when the Core term finishes,
some run of its Flat code finishes the same way, with the states related after it. -/
@[expose]
public def ExpSim (width : Width) (e : Exp) : Prop :=
  ∀ (run : Run width) (low : Lowered) (chk : Checked) (st : Core.State)
    (fst : Flat.State width.bits) (out : Core.Outcome),
    Before run low chk e st fst →
      e.eval run.core st = some out →
      ∃ fuel,
        Finish run low.scope low.before chk.ty low.dest fst out
          (Flat.exec run.flat fuel low.code fst)

/-- Every arm of a list simulates. -/
@[expose]
public def ArmsSim (width : Width) : ExpList → Prop
  | .nil => True
  | .cons arm rest => ExpSim width arm ∧ ArmsSim width rest

end Millipede.Lower.Sim
