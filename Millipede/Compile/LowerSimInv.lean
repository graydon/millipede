module

public import Millipede.Compile.LowerCorrect
public import Millipede.Compile.BorrowSound

/-!
# The simulation relation of lower

The proof of `Lower.Statement` follows one call of a lowered function through its body, term by
term, and this file defines the relation it keeps between the Core state and the Flat state. The
relation is `Inv`, and `ExpSim` says that the lowered code of one term keeps it: whenever `Inv`
holds before the term and the Core term finishes, the Flat code finishes the same way, with `Inv`
after it and the term's value at its destination.

Every cell of the Core store has a home in the Flat state, a `Cell`. A variable's home is the one
`lower` gave it, a slot, two slots or bytes of the data block, and the target of a reference or
slice parameter lives at the address the caller passed. A Core reference is a path into the
store, and its word is the address of the path's bytes, `pathAddr`, which adds the offsets of the
path's fields and elements to the address of its cell. A value in memory is its encoding with
references as their addresses, `Ty.encodeIn`, which is `Ty.encode` on a type that holds no
reference.

Besides the cells, `Inv` keeps what a call must leave of the caller's memory: the regions are the
caller's and the data block's, and outside the free stack and the exclusive spans the caller
passed, every byte is as it was at entry. What the borrow checker provides is not part of `Inv`:
`ExpSim` assumes that every point of the term's run is sound in the sense of
`Borrow.NoAlias.Statement`, which gives the disjointness of a call's arguments.

The per-construct statements that `ExpSim` is proved from are in the files
`Compile/LowerSim*.lean`, and `Compile/LowerSim.lean` composes them into `Lower.Statement`.
-/

@[expose] public section

namespace Millipede.Lower.Sim

open Millipede.Core

/-! ## Cells and addresses -/

/-- Where one cell of the Core store lives in the Flat state. This is data. -/
inductive Place where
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
structure Cell where
  /-- the type of the cell's value -/
  ty : Ty
  /-- where the value lives -/
  place : Place
  /-- whether the code may write the cell -/
  writable : Bool
  deriving DecidableEq, Repr, Inhabited

/-- The cell of a variable of a frame whose data block is at `dataAddr`. -/
def varCell (dataAddr : Nat) (v : Var) : Cell :=
  match v.home with
  | .none => ⟨v.ty, .none, true⟩
  | .slot n =>
    match v.ty with
    | .slice _ _ => ⟨v.ty, .pair n, true⟩
    | _ => ⟨v.ty, .slot n, true⟩
  | .frame off => ⟨v.ty, .mem (dataAddr + off), true⟩

/-- The slots a cell occupies. -/
def Cell.slots (cell : Cell) : List Nat :=
  match cell.place with
  | .slot n => [n]
  | .pair n => [n, n + 1]
  | _ => []

/-- The address of the part of a value of type `ty` at address `addr` that a list of field and
element numbers selects, and the part's type. -/
def selAddr (width : Width) : Ty → Nat → List Nat → Option (Nat × Ty)
  | ty, addr, [] => some (addr, ty)
  | .struct fields _, addr, k :: rest =>
    match fields.get? k, (fields.fieldOffsets width)[k]? with
    | some fty, some off => selAddr width fty (addr + off) rest
    | _, _ => none
  | .arr elem _, addr, i :: rest => selAddr width elem (addr + i * elem.size width) rest
  | _, _, _ :: _ => none

/-- The cell at a level of the store, counted from the oldest, given the cells innermost
first. -/
def cellAt (cells : List Cell) (level : Nat) : Option Cell :=
  if level < cells.length then cells[cells.length - 1 - level]? else none

/-- The address of a path, when its cell lives in memory. -/
def pathAddr (width : Width) (cells : List Cell) (path : Path) : Option Nat :=
  match cellAt cells path.root with
  | some ⟨ty, .mem addr, _⟩ => (selAddr width ty addr path.sel).map (·.1)
  | _ => none

/-! ## Values in memory -/

mutual
/-- The bytes of a value of a type with padding zero, where a reference is the address
`addrOf` gives its path, or `none` when the value is not of the type. It is `Ty.encode` on every
type that holds no reference. A slice has no bytes, because it lives only in slots. -/
def Ty.encodeIn (width : Width) (addrOf : Path → Option Nat) : Ty → Val → Option (List UInt8)
  | .unit, v =>
    match v with
    | .unit => some []
    | _ => none
  | .scalar s, v => Ty.encode width (.scalar s) v
  | .arr elem len, v =>
    match v with
    | .agg elems =>
      if elems.length = len then (elems.mapM (Ty.encodeIn width addrOf elem)).map List.flatten
      else none
    | _ => none
  | .struct fields _, v =>
    match v with
    | .agg elems =>
      (TyList.encodeFieldsIn width addrOf fields elems 0).map fun bytes =>
        bytes ++ Layout.zeros ((Layout.structShape (fields.shapes width)).size - bytes.length)
    | _ => none
  | .enum payloads _, v =>
    match v with
    | .enum tag payload =>
      if tag < 2 ^ width.bits then
        (TyList.encodeAtIn width addrOf payloads tag payload).map
          (Layout.enumBytes width (payloads.shapes width) tag)
      else none
    | _ => none
  | .ref _ _, v =>
    match v with
    | .ref path => (addrOf path).map fun addr => Memory.natBytes addr width.bytes
    | _ => none
  | .slice _ _, _ => none
  | .slots elem len, v => Ty.encode width (.slots elem len) v
/-- The bytes of a structure's fields from `offset`, as `TyList.encodeFields` gives them, with
references as their addresses. -/
def TyList.encodeFieldsIn (width : Width) (addrOf : Path → Option Nat) :
    TyList → List Val → Nat → Option (List UInt8)
  | .nil, vs, _ =>
    match vs with
    | [] => some []
    | _ :: _ => none
  | .cons t ts, vs, offset =>
    match vs with
    | v :: rest =>
      let start := Layout.roundUp offset (t.align width)
      match Ty.encodeIn width addrOf t v,
          TyList.encodeFieldsIn width addrOf ts rest (start + t.size width) with
      | some here, some later => some (Layout.zeros (start - offset) ++ here ++ later)
      | _, _ => none
    | [] => none
/-- The bytes of the payload of constructor `tag`, with references as their addresses. -/
def TyList.encodeAtIn (width : Width) (addrOf : Path → Option Nat) :
    TyList → Nat → Val → Option (List UInt8)
  | .nil, _, _ => none
  | .cons t ts, tag, v =>
    match tag with
    | 0 => Ty.encodeIn width addrOf t v
    | k + 1 => TyList.encodeAtIn width addrOf ts k v
end

/-- The word that holds a scalar or a reference. -/
def wordOf (addrOf : Path → Option Nat) : Val → Option Nat
  | .scalar _ n => some n
  | .ref path => addrOf path
  | _ => none

/-- Whether the Flat state `fst` holds the value `v` of a cell: a word in its slot, a slice's
address and length in its two slots, or the value's bytes in memory. -/
def Holds (width : Width) (addrOf : Path → Option Nat) (fst : Flat.State width.bits)
    (cell : Cell) (v : Val) : Prop :=
  match cell.place with
  | .none => v = .unit
  | .slot n =>
    cell.ty.admits width v = true ∧
      ∃ w, wordOf addrOf v = some w ∧ fst.frame.slots n = BitVec.ofNat width.bits w
  | .pair n =>
    match cell.ty, v with
    | .slice _ elem, .slice array start len =>
      ∃ addr, addrOf array = some addr ∧
        fst.frame.slots n = BitVec.ofNat width.bits (addr + start * elem.size width) ∧
        fst.frame.slots (n + 1) = BitVec.ofNat width.bits len
    | _, _ => False
  | .mem addr =>
    ∃ bytes, Ty.encodeIn width addrOf cell.ty v = some bytes ∧
      fst.mem.readBytes addr bytes.length = bytes

/-! ## One run of a lowered function -/

/-- What is fixed for one run of a lowered function: the contexts, where its data block lies, the
free stack, the caller's memory and the spans it passed, the cells of the targets of its
reference and slice parameters, and the address of the hidden result buffer. This is data. -/
structure Run (width : Width) where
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

/-- The cells of the store, innermost first: the variables in scope, then the parameters'
targets. -/
def cellsOf {width : Width} (run : Run width) (scope : Scope) : List Cell :=
  scope.vars.map (varCell run.dataAddr) ++ run.targets

/-- The address of a path in a run with these variables in scope. -/
def addrIn {width : Width} (run : Run width) (scope : Scope) (path : Path) : Option Nat :=
  pathAddr width (cellsOf run scope) path

/-- The bytes `[addr, addr + len)` of a cell that lives in memory. -/
def Cell.span (width : Width) (cell : Cell) : Option Span :=
  match cell.place with
  | .mem addr => some ⟨addr, cell.ty.size width, cell.writable⟩
  | _ => none

/-- Two cells in memory share no byte when either may be written. -/
def CellsApart (width : Width) (cells : List Cell) : Prop :=
  ∀ i j : Nat, i ≠ j → ∀ s t : Span, (cells[i]?.bind (Cell.span width)) = some s →
    (cells[j]?.bind (Cell.span width)) = some t → (s.exclusive || t.exclusive) = true →
    s.disjoint t = true

/-- The relation between a Core state and a Flat state at a point of a lowered body whose
variables are `scope.vars`, lowered with allocation state `alloc`. This is proof-only
evidence. -/
structure Inv {width : Width} (run : Run width) (scope : Scope) (alloc : Alloc)
    (st : Core.State) (fst : Flat.State width.bits) : Prop where
  /-- every cell holds its Core value -/
  cells : st.cells.length = (cellsOf run scope).length ∧
    ∀ (i : Nat) cell v, (cellsOf run scope)[i]? = some cell → st.cells[i]? = some v →
      Holds width (addrIn run scope) fst cell v
  /-- the cells' slots are distinct, below the first free slot, and not the hidden pointer's -/
  slots : ((cellsOf run scope).flatMap Cell.slots).Nodup ∧
    (∀ n ∈ (cellsOf run scope).flatMap Cell.slots, n < alloc.nextSlot ∧ n ≠ scope.hiddenSlot)
  /-- the variables' bytes in the data block lie below its top -/
  data : ∀ v ∈ scope.vars, ∀ off, v.home = .frame off → off + v.ty.size width ≤ alloc.dataTop
  /-- the cells that may be written share no byte with another cell -/
  apart : CellsApart width (cellsOf run scope)
  /-- the frame's data block is the run's -/
  dataAddr : fst.frame.dataAddr = run.dataAddr
  /-- the regions are the caller's and the data block's -/
  regions : fst.mem.regions = frameRegion run.dataAddr run.dataBytes :: run.entry.regions
  /-- outside the free stack and the exclusive spans, memory is the caller's -/
  untouched : ∀ a, run.free a = false →
    (∀ span ∈ run.spans, span.exclusive → span.contains a = false) →
    fst.mem.bytes a = run.entry.bytes a
  /-- the events are Core's -/
  world : fst.world = st.world
  /-- the hidden pointer's slot holds the hidden buffer's address -/
  hidden : fst.frame.slots scope.hiddenSlot = BitVec.ofNat width.bits run.hidden

/-! ## Destinations -/

/-- What a destination stands for: storage of no cell, or the home of a Core place, which an
assignment lowers its right side into. This is data. -/
inductive Target where
  /-- storage that no cell occupies -/
  | fresh
  /-- the home of the place at a path -/
  | place (path : Path)
  deriving DecidableEq, Repr, Inhabited

/-- Where a destination's value lives, as a cell of type `ty` would, or `none` when the value is
discarded. -/
def destCell {width : Nat} (fst : Flat.State width) (ty : Ty) : Dest → Option Cell
  | .none => none
  | .slot n => some ⟨ty, .slot n, true⟩
  | .pair n => some ⟨ty, .pair n, true⟩
  | .mem a o => some ⟨ty, .mem (effectiveAddr (fst.frame.slots a) o), true⟩

/-- The slots a destination reads or writes. -/
def destSlots : Dest → List Nat
  | .none => []
  | .slot n => [n]
  | .pair n => [n, n + 1]
  | .mem a _ => [a]

/-- Whether a destination may receive a value of type `ty`: its slots lie below the first free
slot, and it is either storage that no cell occupies, inside the data block, or the home of the
place `target` names. This is proof-only evidence. -/
structure DestOk {width : Width} (run : Run width) (scope : Scope) (alloc : Alloc)
    (fst : Flat.State width.bits) (ty : Ty) (dest : Dest) (target : Target) : Prop where
  /-- the destination's slots were allocated before the term -/
  below : ∀ n ∈ destSlots dest, n < alloc.nextSlot ∧ n ≠ scope.hiddenSlot
  /-- fresh storage shares no slot or byte with a cell, and its bytes are in the data block -/
  fresh : target = .fresh →
    (∀ n ∈ destSlots dest, (∀ cell ∈ cellsOf run scope, n ∉ cell.slots)) ∧
    (∀ cell, destCell fst ty dest = some cell → ∀ s, cell.span width = some s →
      run.dataAddr ≤ s.addr ∧ s.addr + s.len ≤ run.dataAddr + run.dataBytes ∧
      ∀ c ∈ cellsOf run scope, ∀ t, c.span width = some t → s.disjoint t)
  /-- a place's home is the destination -/
  place : ∀ path, target = .place path →
    match dest with
    | .slot n | .pair n =>
      path.sel = [] ∧ ∃ c, cellAt (cellsOf run scope) path.root = some c ∧ c.slots.head? = some n
    | .mem a o => addrIn run scope path = some (effectiveAddr (fst.frame.slots a) o)
    | .none => True

/-! ## Finishing a term -/

/-- Whether result words and memory represent a value returned from the function, as
`resultRepresents` says for the function's result class. -/
def Returns {width : Width} (run : Run width) (scope : Scope) (v : Val)
    (vals : List (Word width.bits)) (mem : Memory) : Prop :=
  resultRepresents width scope.result scope.resultTy v [run.hidden] (vals.map (·.toNat)) mem =
    true

/-- The slots a destination is written through. -/
def destWrites : Dest → List Nat
  | .slot n => [n]
  | .pair n => [n, n + 1]
  | _ => []

/-- What the code of a term of type `ty` leaves alone, from `fst₀` before it to `fst` after it:
every slot allocated before it that is neither a cell's nor the destination's, and every byte of
the data block below its top that lies in no cell and not at the destination. The term's own
temporaries lie above both, so a term after it finds what it left there. This is proof-only
evidence. -/
structure Keeps {width : Width} (run : Run width) (scope : Scope) (alloc : Alloc) (ty : Option Ty)
    (dest : Dest) (fst₀ fst : Flat.State width.bits) : Prop where
  /-- the slots of no cell and not of the destination keep their words -/
  slots : ∀ n, n < alloc.nextSlot → (∀ c ∈ cellsOf run scope, n ∉ c.slots) →
    n ∉ destWrites dest → fst.frame.slots n = fst₀.frame.slots n
  /-- the bytes of the data block of no cell and not of the destination keep their values -/
  bytes : ∀ a, run.dataAddr ≤ a → a < run.dataAddr + alloc.dataTop →
    (∀ c ∈ cellsOf run scope, ∀ s, c.span width = some s → s.contains a = false) →
    (∀ t cell, ty = some t → destCell fst₀ t dest = some cell →
      ∀ s, cell.span width = some s → s.contains a = false) →
    fst.mem.bytes a = fst₀.mem.bytes a

/-- How the Flat code of a term of type `ty`, whose value goes to `dest` standing for `target`,
run from `fst₀`, finishes when the Core term finishes with `out`: normally with the value in
place, by `br 2` for `break` and `br 0` for `continue`, or by returning words that represent the
returned value, with `Inv` after it in every case. A destination that is a place is written as
Core would write the place. When the code does not return, it keeps what `Keeps` says. -/
def Finish {width : Width} (run : Run width) (scope : Scope) (alloc : Alloc) (ty : Option Ty)
    (dest : Dest) (target : Target) (fst₀ : Flat.State width.bits) (out : Core.Outcome) :
    Flat.Outcome width.bits → Prop
  | .normal fst =>
    Keeps run scope alloc ty dest fst₀ fst ∧
    match out.signal with
    | .normal v =>
      match target with
      | .fresh =>
        Inv run scope alloc out.state fst ∧
          ∀ t cell, ty = some t → destCell fst t dest = some cell →
            Holds width (addrIn run scope) fst cell v
      | .place path =>
        ∃ st', out.state.set path v = some st' ∧ Inv run scope alloc st' fst
    | _ => False
  | .branch depth fst =>
    Keeps run scope alloc ty dest fst₀ fst ∧
      (out.signal = .brk ∧ depth = 2 ∨ out.signal = .cont ∧ depth = 0) ∧
      Inv run scope alloc out.state fst
  | .ret vals fst =>
    ∃ v, out.signal = .ret v ∧ Returns run scope v vals fst.mem ∧
      Inv run scope alloc out.state fst
  | _ => False

/-! ## The simulation of one term -/

/-- The free stack of a callee of a run: the run's, without its data block. -/
def calleeFree {width : Width} (run : Run width) (a : Nat) : Bool :=
  run.free a && !(run.dataAddr ≤ a && a < run.dataAddr + run.dataBytes)

/-- What a run's environment does for the calls of a term: its Millipede callees and C
functions realise their Core meanings, and the target's model of its system calls agrees with
Core's. This is proof-only evidence, the part of `Lower.Premises` about one term. -/
structure Callees {width : Width} (run : Run width) (e : Exp) : Prop where
  /-- the Millipede callees realise their Core meanings -/
  fns : EnvRealises width (calleeFree run) (callSites e) run.core.env run.flat.env
  /-- the C functions realise Core's extern calls of them -/
  externs : ∀ sym sig, (sym, sig) ∈ externSites e →
    Realises width (calleeFree run) sig
      (fun vals world => run.core.callExtern (.cfn sym) sig vals world)
      fun world words mem out =>
        run.flat.env sym world (words.map (BitVec.ofNat width.bits)) mem = some out
  /-- the target's model of each system call agrees with Core's -/
  syscalls : ∀ number sig, (number, sig) ∈ syscallSites e →
    SyscallAgrees width run.flat.syscalls number sig

/-- One lowering of a term: the scope and destination it was lowered with, the allocation state
before and after, and the code. This is data. -/
structure Lowered where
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
structure Checked where
  /-- the type checker's context -/
  ctx : Check.Ctx
  /-- the term's type -/
  ty : Option Ty
  /-- the loans of the borrow checker -/
  loans : List Borrow.Loan
  /-- the levels of the variables used after the term -/
  liveAfter : List Nat

/-- The checker's context describes a scope: the same width, variable types, loop and result
type. -/
structure Agrees (scope : Scope) (ctx : Check.Ctx) : Prop where
  /-- the width is the scope's -/
  width : ctx.width = scope.width
  /-- the variables have the scope's types -/
  vars : ctx.vars.map (·.ty) = scope.vars.map (·.ty)
  /-- the term is inside a loop exactly when the scope says so -/
  inLoop : ctx.inLoop = scope.inLoop
  /-- the result type is the scope's -/
  result : ctx.result = scope.resultTy

/-- Everything `ExpSim` assumes of one term before it runs: how it was lowered and checked,
what its callees do, and the relation of the states. This is proof-only evidence. -/
structure Before {width : Width} (run : Run width) (low : Lowered) (chk : Checked) (e : Exp)
    (target : Target) (st : Core.State) (fst : Flat.State width.bits) : Prop where
  /-- the term was lowered to the code -/
  lowered : lowerExp low.scope e low.dest low.before = .ok (low.code, low.after)
  /-- the data block holds everything the term allocates -/
  fits : low.after.dataMax ≤ run.dataBytes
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
  passed exclusive references that overlap no other argument, and references point at older
  cells -/
  sound : ∀ visit ∈ Borrow.NoAlias.visits run.core e st, visit.sound width
  /-- the destination may receive the term's value -/
  dest : ∀ t, chk.ty = some t → DestOk run low.scope low.before fst t low.dest target
  /-- a term lowered into the home of a place is the right side of an assignment, which assigns
  no variable bound outside it -/
  placeKept : ∀ path, target = .place path → Check.assignsOutside 0 e = false

/-- The lowered code of a term simulates it: from related states, when the Core term finishes,
some run of its Flat code finishes the same way, with the states related after it. -/
def ExpSim (width : Width) (e : Exp) : Prop :=
  ∀ (run : Run width) (low : Lowered) (chk : Checked) (target : Target) (st : Core.State)
    (fst : Flat.State width.bits) (out : Core.Outcome),
    Before run low chk e target st fst →
    e.eval run.core st = some out →
    ∃ fuel, Finish run low.scope low.before chk.ty low.dest target fst out
      (Flat.exec run.flat fuel low.code fst)

/-- Every arm of a list simulates. -/
def ArmsSim (width : Width) : ExpList → Prop
  | .nil => True
  | .cons arm rest => ExpSim width arm ∧ ArmsSim width rest

end Millipede.Lower.Sim
