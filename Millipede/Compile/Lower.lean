module

public import Millipede.Compile.Abi
public import Millipede.Compile.FlatSyntax

/-!
# Lowering Core to Flat

`lower` translates a Core module to a Flat module, one function at a time, or refuses it with a
message naming the construct it cannot compile. Each Core variable gets a home when it is bound.
A scalar or a reference that the function never borrows lives in one frame slot, a slice lives in
two slots holding its address and its length, and every other value lives in the frame's data
block at an offset, laid out by `Millipede.Core.Layout`. The data block is allocated like a
stack, so a variable's bytes are reused once its scope ends.

A place is resolved to a slot or to an address held in a slot plus a static offset. A field adds
its offset, an index adds the index times the element's size to the address, and a dereference
takes the address that the reference holds. A reference is the address of its place and a slice
is the address of its first element and its length.

A Core term is lowered into a destination, which is where its value goes: nowhere, a slot, two
slots, or memory at an address. A structure, array or enum is built in memory by first writing
zeros over all of its bytes, so its padding is zero, and then writing each part at its offset. A
`match` loads the tag and tests it, and binds a copy of the payload. A loop becomes a Flat `block`
around a `loop` around a second `block`, so `break` is `br 2` and `continue` is `br 0` from the
body's own level. Calls follow `Convention.ofSig`.

Every Core node first charges one unit of cost with `tick`, and each iteration of a loop that
copies or zeroes a run of bytes longer than `unrollLimit`, one 8-byte word at a time, charges one
more. The allocation state counts the iterations of all those loops, which `lowerFn` records as
the function's `work`. A node's own copies and zeroes run at most once each time the node does,
so a Flat run charges at most `work + 1` units for each Core node the source evaluates, and its
return at most `work` more.
-/

namespace Millipede.Lower

open Millipede.Core

/-- Where a variable lives. This is data. -/
public inductive Home where
  /-- nowhere, for a value of `Unit` -/
  | none
  /-- frame slot `n`, for a scalar or a reference; slots `n` and `n + 1` for a slice -/
  | slot (n : Nat)
  /-- the bytes from `offset` in the frame's data block -/
  | frame (offset : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- A variable in scope: its type and its home. This is data. -/
public structure Var where
  /-- the variable's type -/
  ty : Ty
  /-- where its value lives -/
  home : Home
  /-- whether a term may write it, which is false for a loop's counter, a parameter and the
  payload a `match` binds, because the checks never let a term assign them -/
  writable : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Where a value is put. This is data. -/
public inductive Dest where
  /-- nowhere, because the value is not used -/
  | none
  /-- frame slot `n`, for a word -/
  | slot (n : Nat)
  /-- frame slots `n` and `n + 1`, for a slice -/
  | pair (n : Nat)
  /-- two words of a wide scalar, low word first -/
  | wide (lo hi : Flat.Operand)
  /-- memory at the address in slot `addr` plus `offset` -/
  | mem (addr offset : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Where a value is found. This is data. -/
public inductive Src where
  /-- nowhere, for a value of `Unit` -/
  | none
  /-- a word, in a slot or as an immediate -/
  | word (op : Flat.Operand)
  /-- frame slots `n` and `n + 1`, for a slice -/
  | pair (n : Nat)
  /-- two words of a wide scalar, low word first -/
  | wide (lo hi : Flat.Operand)
  /-- memory at the address in slot `addr` plus `offset` -/
  | mem (addr offset : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- What lowering one function keeps track of as it goes: the next unused slot, the data block's
allocation and the iterations of the word loops emitted so far. This is data. -/
public structure Alloc where
  /-- the first slot not yet used -/
  nextSlot : Nat
  /-- the first byte of the data block not in use in the current scope -/
  dataTop : Nat := 0
  /-- the size the data block needs, the largest `dataTop` so far -/
  dataMax : Nat := 0
  /-- the alignment the data block needs -/
  dataAlign : Nat := 8
  /-- the iterations of the word loops emitted so far, each of which charges one unit of cost -/
  work : Nat := 0

/-- The lowering monad: allocation state, and refusal with a message. -/
public abbrev M :=
  StateT Alloc (Except String)

/-- What is fixed while one function is lowered: the target's word width, the variables in
scope, whether the code is inside a loop, and how the function returns. This is data. -/
public structure Scope where
  /-- the width of a word -/
  width : Width
  /-- the variables in scope, innermost first, matching the de Bruijn indices -/
  vars : List Var
  /-- whether the code is directly inside a loop body, where `break` is `br 2` and `continue`
  is `br 0` -/
  inLoop : Bool
  /-- the function's result type -/
  resultTy : Ty
  /-- how the function's result crosses the call -/
  result : ResultClass
  /-- the slot of the hidden result pointer, when the result is returned through one -/
  hiddenSlot : Nat

/-- The scope with one more innermost variable. -/
@[expose]
public def Scope.push (scope : Scope) (v : Var) : Scope :=
  { scope with vars := v :: scope.vars }

/-- Refuse with a message. -/
@[expose]
public def refuse {α : Type} (msg : String) : M α :=
  throw msg

/-- A fresh slot. -/
@[expose]
public def freshSlot : M Nat :=
  modifyGet fun a => (a.nextSlot, { a with nextSlot := a.nextSlot + 1 })

/-- Allocate the data-block bytes for a value of a type and give their offset. -/
@[expose]
public def allocData (width : Width) (ty : Ty) : M Nat :=
  modifyGet fun a =>
    let align := max 1 (ty.align width)
    let offset := Layout.roundUp a.dataTop align
    let top := offset + ty.size width
    (offset,
      { a with
        dataTop := top, dataMax := max a.dataMax top, dataAlign := max a.dataAlign align })

/-- Run a lowering step and then free the data-block bytes it allocated. -/
@[expose]
public def withinScope {α : Type} (m : M α) : M α := do
  let top := (← get).dataTop
  let r ← m
  modify fun a => { a with dataTop := top }
  return r

/-- Run a list of statements in order. -/
@[expose]
public def seqs : List Flat.Stmt → Flat.Stmt
  | [] => .skip
  | [s] => s
  | s :: ss => .seq s (seqs ss)

/-- The access width of a number of bytes. -/
@[expose]
public def accessOf : Nat → M Flat.Width
  | 1 => pure .w1
  | 2 => pure .w2
  | 4 => pure .w4
  | 8 => pure .w8
  | n => refuse s!"no memory access of {n} bytes"

/-- The pieces of a run of `size` bytes as accesses of at most `wordBytes` bytes: `wordBytes`-byte
pieces, then at most one each of 4 (when `wordBytes = 8`), 2 and 1 bytes. Each piece is its offset
from the run's start and its access width. -/
@[expose]
public def pieces (wordBytes size : Nat) : List (Nat × Flat.Width) :=
  let step := if wordBytes = 8 then 8 else 4
  let stepW := if wordBytes = 8 then Flat.Width.w8 else Flat.Width.w4
  let wide := (List.range (size / step)).map fun i => (step * i, stepW)
  let o4 := step * (size / step)
  let r := size % step
  let four := if step = 8 && 4 ≤ r then [(o4, Flat.Width.w4)] else []
  let o2 := o4 + (if step = 8 && 4 ≤ r then 4 else 0)
  let two := if 2 ≤ r % 4 then [(o2, Flat.Width.w2)] else []
  let o1 := o2 + (if 2 ≤ r % 4 then 2 else 0)
  let one := if r % 2 = 1 then [(o1, Flat.Width.w1)] else []
  wide ++ four ++ two ++ one

/-- The largest run of bytes copied or zeroed by straight-line code; a longer one uses a loop. -/
@[expose]
public def unrollLimit : Nat :=
  64

/-- Count `n` more iterations of word loops. -/
@[expose]
public def addWork (n : Nat) : M Unit :=
  modify fun a => { a with work := a.work + n }

/-- Code that runs `pieceCode` over the `wordBytes`-byte words of a run of `words` words with the
address slots `addrs` advanced by `wordBytes` after each, in a Flat loop. Each iteration charges
one unit of cost after the loop's test, so every cycle of the loop charges, and the allocation
state counts the `words` iterations. -/
@[expose]
public def wordLoop (wordBytes words : Nat) (addrs : List Nat) (pieceCode : Flat.Stmt) :
    M Flat.Stmt := do
  let counter ← freshSlot
  let test ← freshSlot
  addWork words
  let advance := addrs.map fun a => Flat.Stmt.bin a .add (.slot a) (.imm wordBytes)
  return seqs
      [.mov counter (.imm 0),
        .block
          (.loop
            (seqs
              ([.bin test .ult (.slot counter) (.imm words), .ite (.slot test) .skip (.br 1),
                  .tick 1, pieceCode] ++
                advance ++
                [.bin counter .add (.slot counter) (.imm 1), .br 0])))]

/-- Code that copies `size` bytes from the address in slot `src` plus `srcOff` to the address in
slot `dst` plus `dstOff`. -/
@[expose]
public def copyBytes (wordBytes size src srcOff dst dstOff : Nat) : M Flat.Stmt := do
  let t ← freshSlot
  let run (s d n : Nat) :=
    (pieces wordBytes n).flatMap fun (o, w) =>
      [Flat.Stmt.load t w (.slot s) (srcOff + o), .store w (.slot d) (dstOff + o) (.slot t)]
  if size ≤ unrollLimit then
    return seqs (run src dst size)
  let s ← freshSlot;
  let d ← freshSlot
  let w ← accessOf wordBytes
  let loop ←
    wordLoop wordBytes (size / wordBytes) [s, d]
        (seqs [.load t w (.slot s) srcOff, .store w (.slot d) dstOff (.slot t)])
  return seqs ([.mov s (.slot src), .mov d (.slot dst), loop] ++ run s d (size % wordBytes))

/-- Code that writes `size` zero bytes at the address in slot `dst` plus `offset`. -/
@[expose]
public def zeroBytes (wordBytes size dst offset : Nat) : M Flat.Stmt := do
  let run (d n : Nat) :=
    (pieces wordBytes n).map fun (o, w) => Flat.Stmt.store w (.slot d) (offset + o) (.imm 0)
  if size ≤ unrollLimit then
    return seqs (run dst size)
  let d ← freshSlot
  let w ← accessOf wordBytes
  let loop ← wordLoop wordBytes (size / wordBytes) [d] (.store w (.slot d) offset (.imm 0))
  return seqs ([.mov d (.slot dst), loop] ++ run d (size % wordBytes))

/-- Code that puts into slot `dst` the little-endian number held in `size` bytes, at most
`wordBytes`, at the address in slot `src` plus `offset`. -/
@[expose]
public def bytesToWord (wordBytes size src offset dst : Nat) : M Flat.Stmt := do
  let t ← freshSlot
  return seqs
      (.mov dst (.imm 0) ::
        (pieces wordBytes size).flatMap fun (o, w) =>
          [.load t w (.slot src) (offset + o), .bin t .shl (.slot t) (.imm (8 * o)),
            .bin dst .bor (.slot dst) (.slot t)])

/-- Code that writes the low `size` bytes, at most `wordBytes`, of the word `word` little-endian
at the address in slot `dst` plus `offset`. -/
@[expose]
public def wordToBytes (wordBytes size : Nat) (word : Flat.Operand) (dst offset : Nat) :
    M Flat.Stmt := do
  let t ← freshSlot
  return seqs
      ((pieces wordBytes size).flatMap fun (o, w) =>
        [.bin t .shr word (.imm (8 * o)), .store w (.slot dst) (offset + o) (.slot t)])

/-- The number of bytes a word-held value of a type occupies in memory: a scalar's size, or a
word for a reference. -/
@[expose]
public def wordBytes (width : Width) (ty : Ty) : M Nat :=
  match ty with
  | .scalar s => pure (s.bytes width)
  | .ref _ _ => pure width.bytes
  | _ => refuse "a value that is not a scalar or a reference is not a word"

/-- Whether values of a type are held as one word. -/
@[expose]
public def Ty.isWord (width : Width) : Ty → Bool
  | .scalar s => s.bytes width ≤ width.bytes
  | .ref _ _ => true
  | _ => false

/-- Whether values of a type are held as two words (a 64-bit scalar on a 32-bit target). -/
@[expose]
public def Ty.isWide (width : Width) : Ty → Bool
  | .scalar s => width.bytes < s.bytes width
  | _ => false

/-- The code that makes slot `r` hold the canonical word of a scalar of type `s` from a word
whose low bytes, `s.bytes`, are the scalar's: nothing for a type as wide as a word, a mask for a
narrower unsigned type, and for a narrower signed type a shift left and an arithmetic shift right,
which copy its top bit into the bits above it. -/
@[expose]
public def canonOf (width : Width) (s : Scalar) (r : Nat) : Flat.Stmt :=
  if s.bytes width < width.bytes then
    if s.signed then
      let k := width.bits - 8 * s.bytes width
      .seq (.bin r .shl (.slot r) (.imm k)) (.bin r .sar (.slot r) (.imm k))
    else .bin r .band (.slot r) (.imm (2 ^ (8 * s.bytes width) - 1))
  else .skip

/-- Whether `ty` is a 32-bit scalar, whose word in C's RISC-V convention extends its sign to 64
bits. -/
@[expose]
public def isWord32 (ty : Ty) : Bool :=
  ty == .scalar .i32 || ty == .scalar .u32

/-- Code that extends bit 31 of `op` into bits 32 through 63 of slot `t`. -/
@[expose]
public def sext32 (t : Nat) (op : Flat.Operand) : Flat.Stmt :=
  .seq (.bin t .shl op (.imm 32)) (.bin t .sar (.slot t) (.imm 32))

/-- Code that copies a value of type `ty` from `src` to `dest`. -/
@[expose]
public def copy (width : Width) (ty : Ty) (src : Src) (dest : Dest) : M Flat.Stmt :=
  match src, dest with
  | _, .none | .none, _ => pure .skip
  | .word op, .slot n => pure (.mov n op)
  | .word op, .mem a o => do
    pure (.store (← accessOf (← wordBytes width ty)) (.slot a) o op)
  | .pair f, .pair g => pure (seqs [.mov g (.slot f), .mov (g + 1) (.slot (f + 1))])
  | .pair f, .mem a o => do
    let w ← accessOf width.bytes
    pure
        (seqs
          [.store w (.slot a) o (.slot f), .store w (.slot a) (o + width.bytes) (.slot (f + 1))])
  | .wide lo hi, .pair g => pure (seqs [.mov g lo, .mov (g + 1) hi])
  | .wide lo hi, .mem a o => do
    let w ← accessOf width.bytes
    pure (seqs [.store w (.slot a) o lo, .store w (.slot a) (o + width.bytes) hi])
  | .mem a o, .slot n => do
    let load := Flat.Stmt.load n (← accessOf (← wordBytes width ty)) (.slot a) o
    -- a load zero-extends, so a narrow signed scalar is sign-extended after it
    match ty with
    | .scalar s =>
      pure (if s.signed && s.bytes width < width.bytes then .seq load (canonOf width s n) else load)
    | _ =>
      pure load
  | .mem a o, .pair g => do
    let w ← accessOf width.bytes
    pure (seqs [.load g w (.slot a) o, .load (g + 1) w (.slot a) (o + width.bytes)])
  | .mem a o, .mem b p => copyBytes width.bytes (ty.size width) a o b p
  | _, _ => refuse "a value cannot be moved between these locations"

/-- The type and the location of a variable. -/
@[expose]
public def varSrc (scope : Scope) (idx : Nat) : M (Flat.Stmt × Src × Ty) :=
  match scope.vars[idx]? with
  | none => refuse s!"variable {idx} is not in scope"
  | some v =>
    match v.home with
    | .none => pure (.skip, .none, v.ty)
    | .slot n =>
      pure
        (.skip,
          match v.ty with
          | .slice _ _ => .pair n
          | _ =>
            if Ty.isWide scope.width v.ty then .wide (.slot n) (.slot (n + 1)) else .word (.slot n),
          v.ty)
    | .frame off => freshSlot >>= fun t => pure (.frameAddr t off, .mem t 0, v.ty)

/-- The type and the location of an atom's value. -/
@[expose]
public def atomSrc (scope : Scope) : Atom → M (Flat.Stmt × Src × Ty)
  | .lit ty value =>
    if scope.width.bytes < ty.bytes scope.width then
      pure (.skip, .wide (.imm (value % 2 ^ 32)) (.imm (value / 2 ^ 32)), .scalar ty)
    else pure (.skip, .word (.imm (ty.word scope.width value)), .scalar ty)
  | .unit => pure (.skip, .none, .unit)
  | .var idx => varSrc scope idx

/-- An operand holding the word of a scalar or reference atom, with the code that computes it. -/
@[expose]
public def atomOperand (scope : Scope) (a : Atom) : M (Flat.Stmt × Flat.Operand) := do
  let (code, src, ty) ← atomSrc scope a
  match src with
  | .word op =>
    return (code, op)
  | .mem _ _ =>
    let t ← freshSlot
    let load ← copy scope.width ty src (.slot t)
    return (.seq code load, .slot t)
  | _ =>
    refuse "an atom that is not a word is used as a word"

/-- Two operands holding the low and high words of a wide scalar atom, with the code that
computes them. -/
@[expose]
public def atomWide (scope : Scope) (a : Atom) : M (Flat.Stmt × Flat.Operand × Flat.Operand) := do
  let (code, src, _) ← atomSrc scope a
  match src with
  | .wide lo hi =>
    return (code, lo, hi)
  | .mem addr off =>
    do
      let r1 ← freshSlot
      let r2 ← freshSlot
      let w ← accessOf scope.width.bytes
      return (seqs
            [code, .load r1 w (.slot addr) off, .load r2 w (.slot addr) (off + scope.width.bytes)],
          .slot r1, .slot r2)
  | _ =>
    refuse "an atom that is not a wide scalar is used as a wide scalar"

/-- Where a resolved place is. This is data. -/
public inductive Loc where
  /-- a variable of `Unit` -/
  | none
  /-- a whole word variable in slot `n` -/
  | slot (n : Nat)
  /-- a whole slice variable in slots `n` and `n + 1` -/
  | pair (n : Nat)
  /-- memory at the address in slot `addr` plus `offset` -/
  | mem (addr offset : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- The location of a resolved place as a source. -/
@[expose]
public def Loc.src : Loc → Src
  | .none => .none
  | .slot n => .word (.slot n)
  | .pair n => .pair n
  | .mem a o => .mem a o

/-- The location of a resolved place as a destination. -/
@[expose]
public def Loc.dest : Loc → Dest
  | .none => .none
  | .slot n => .slot n
  | .pair n => .pair n
  | .mem a o => .mem a o

/-- A resolved place: the code that computes its address, where it is, and its type. This is
data. -/
public structure Resolved where
  /-- the code that computes the address -/
  code : Flat.Stmt
  /-- where the place is -/
  loc : Loc
  /-- the place's type -/
  ty : Ty

/-- Code that puts into a fresh slot the address `index * elemSize` past the address in slot
`base` plus nothing, given the index operand. -/
@[expose]
public def indexAddr (base : Flat.Operand) (index : Flat.Operand) (elemSize : Nat) :
    M (Flat.Stmt × Nat) := do
  let t ← freshSlot
  if elemSize = 1 then
    return (.bin t .add base index, t)
  else
    let u ← freshSlot
    return (seqs [.bin u .mul index (.imm elemSize), .bin t .add base (.slot u)], t)

/-- Resolve a place. A literal index into an array in memory is an offset, as a field is, so the
element needs no address of its own. -/
@[expose]
public def resolvePlace (scope : Scope) : Place → M Resolved
  | .var idx => do
    match scope.vars[idx]? with
    | none =>
      refuse s!"variable {idx} is not in scope"
    | some v =>
      match v.home, v.ty with
      | .none, ty =>
        return ⟨.skip, .none, ty⟩
      | .slot n, ty@(.slice _ _) =>
        return ⟨.skip, .pair n, ty⟩
      | .slot n, ty =>
        return ⟨.skip, if Ty.isWide scope.width ty then .pair n else .slot n, ty⟩
      | .frame off, ty =>
        let t ← freshSlot
        return ⟨.frameAddr t off, .mem t 0, ty⟩
  | .field base k => do
    let r ← resolvePlace scope base
    match r.ty, r.loc with
    | .struct fields _, .mem a o =>
      match fields.get? k, (fields.fieldOffsets scope.width)[k]? with
      | some fty, some off =>
        return ⟨r.code, .mem a (o + off), fty⟩
      | _, _ =>
        refuse s!"field {k} does not exist"
    | _, _ =>
      refuse s!"field {k} of a value that is not a structure in memory"
  | .index base i => do
    let r ← resolvePlace scope base
    let (icode, iop) ← atomOperand scope i
    match r.ty, r.loc with
    | .arr elem _, .mem a o =>
      match i with
      | .lit _ v =>
        return ⟨r.code, .mem a (o + v * elem.size scope.width), elem⟩
      | _ =>
        let (acode, t) ← indexAddr (.slot a) iop (elem.size scope.width)
        return ⟨seqs [r.code, icode, acode], .mem t o, elem⟩
    | .slice _ elem, .pair f =>
      let (acode, t) ← indexAddr (.slot f) iop (elem.size scope.width)
      return ⟨seqs [r.code, icode, acode], .mem t 0, elem⟩
    | _, _ =>
      refuse "an index into a value that is not an array or a slice"
  | .deref base => do
    let r ← resolvePlace scope base
    match r.ty, r.loc with
    | .ref _ target, .slot n =>
      return ⟨r.code, .mem n 0, target⟩
    | .ref _ target, .mem a o =>
      let w ← accessOf scope.width.bytes
      let t ← freshSlot
      return ⟨.seq r.code (.load t w (.slot a) o), .mem t 0, target⟩
    | _, _ =>
      refuse "a dereference of a value that is not a reference"

/-- The variable at the root of a place when the path to it has no dereference, so that
borrowing the place borrows the variable. -/
private def directRoot : Place → Option Nat
  | .var idx => some idx
  | .field base _ => directRoot base
  | .index base _ => directRoot base
  | .deref _ => none

mutual
/-- Whether a term borrows the variable with de Bruijn index `k`, or a part of it. -/
public def borrowsAt (k : Nat) : Exp → Bool
  | .borrow _ p => directRoot p == some k
  | .borrow2 p q => directRoot p == some k || directRoot q == some k
  | .slice _ p _ _ => directRoot p == some k
  | .letIn _ bound body => borrowsAt k bound || borrowsAt (k + 1) body
  | .assign _ rhs => borrowsAt k rhs
  | .seq a b => borrowsAt k a || borrowsAt k b
  | .ite _ a b => borrowsAt k a || borrowsAt k b
  | .matchEnum _ arms => armsBorrowAt (k + 1) arms
  | .switch _ _ arms dflt => armsBorrowAt k arms || borrowsAt k dflt
  | .loop _ _ _ _ body => borrowsAt (k + 1) body
  | .atom _ | .bin .. | .checked .. | .un .. | .read _ | .len _ | .mk .. | .ctor .. | .call .. |
    .brk | .cont | .ret _ => false
/-- Whether any term of a list borrows the variable with de Bruijn index `k`. -/
private def armsBorrowAt (k : Nat) : ExpList → Bool
  | .nil => false
  | .cons e es => borrowsAt k e || armsBorrowAt k es
end

/-- The home of a new variable of type `ty`: a slot for an unborrowed scalar or reference, two
slots for a slice or a wide scalar, nothing for `Unit`, and the data block otherwise. -/
@[expose]
public def homeFor (width : Width) (ty : Ty) (borrowed : Bool) : M Home :=
  match ty with
  | .unit => pure .none
  | .scalar s =>
    if borrowed then allocData width ty >>= fun off => pure (.frame off)
    else
      if width.bytes < s.bytes width then do
        let n ← freshSlot
        let _ ← freshSlot
        pure (.slot n)
      else freshSlot >>= fun n => pure (.slot n)
  | .ref _ _ =>
    if borrowed then allocData width ty >>= fun off => pure (.frame off)
    else freshSlot >>= fun n => pure (.slot n)
  | .slice _ _ => do
    -- a borrow of a slice's elements goes through the address it holds, so a slice stays in
    -- its slots whether or not it is borrowed
    let n ← freshSlot;
    let _ ← freshSlot;
    pure (.slot n)
  | _ => allocData width ty >>= fun off => pure (.frame off)

/-- The destination of a home of a variable of type `ty`, with the code that computes its
address. -/
@[expose]
public def homeDest (width : Width) (ty : Ty) (home : Home) : M (Flat.Stmt × Dest) :=
  match home with
  | .none => pure (.skip, .none)
  | .slot n =>
    pure
      (.skip,
        match ty with
        | .slice _ _ => .pair n
        | _ => if Ty.isWide width ty then .pair n else .slot n)
  | .frame off => freshSlot >>= fun t => pure (.frameAddr t off, .mem t 0)

/-- Code that puts a word, computed into a slot by `make`, at a destination. -/
@[expose]
public def toDest (width : Width) (ty : Ty) (dest : Dest) (make : Nat → Flat.Stmt) : M Flat.Stmt :=
  match dest with
  | .none => pure .skip
  | .slot n => pure (make n)
  | _ => do
    let t ← freshSlot;
    pure (.seq (make t) (← copy width ty (.word (.slot t)) dest))

/-- Code that puts two words of a wide scalar, computed into two slots by `make`, at a
destination. -/
@[expose]
public def toDestWide (width : Width) (ty : Ty) (dest : Dest) (make : Nat → Nat → M Flat.Stmt) :
    M Flat.Stmt :=
  match dest with
  | .none => pure .skip
  | _ => do
    let t1 ← freshSlot
    let t2 ← freshSlot
    pure (.seq (← make t1 t2) (← copy width ty (.wide (.slot t1) (.slot t2)) dest))

/-- The Flat operation of a Core binary operation, and the mask that wraps its result to the
type, if one is needed. A narrow signed type's division, remainder, right shift and bitwise
operations are made canonical too, so that their words need no argument of their own. -/
@[expose]
public def binOpOf (width : Width) (op : BinOp) (ty : Scalar) : Flat.BinOp × Option Nat :=
  let mask : Option Nat :=
    if ty.bytes width < width.bytes then some (2 ^ (8 * ty.bytes width) - 1) else none
  let signed := ty.signed
  let signedMask : Option Nat := if signed then mask else none
  match op with
  | .add => (.add, none)
  | .sub => (.sub, none)
  | .mul => (.mul, none)
  | .div => (if signed then .sdiv else .udiv, signedMask)
  | .mod => (if signed then .srem else .urem, signedMask)
  | .addW => (.add, mask)
  | .subW => (.sub, mask)
  | .mulW => (.mul, mask)
  | .mulHi => (.mulhu, none)
  | .band => (.band, signedMask)
  | .bor => (.bor, signedMask)
  | .bxor => (.bxor, signedMask)
  | .shl => (.shl, mask)
  | .shr => (if signed then .sar else .shr, signedMask)
  | .eq => (.eq, none)
  | .ne => (.ne, none)
  | .lt => (if signed then .slt else .ult, none)
  | .le => (if signed then .sle else .ule, none)

/-- The code that puts into slot `t` the value of a Core binary operation on two operands: the
Flat operation, then the mask or sign extension that makes its result canonical for the type, if
one is needed. -/
@[expose]
public def binCode (width : Width) (op : BinOp) (ty : Scalar) (t : Nat) (a b : Flat.Operand) :
    Flat.Stmt :=
  match binOpOf width op ty with
  | (fop, none) => .bin t fop a b
  | (fop, some m) =>
    .seq (.bin t fop a b)
      (if ty.signed then canonOf width ty t else .bin t .band (.slot t) (.imm m))

/-- The destination's address slot and offset, which a value built in memory needs. -/
@[expose]
public def memDest (dest : Dest) (what : String) : M (Nat × Nat) :=
  match dest with
  | .mem a o => pure (a, o)
  | _ => refuse s!"{what} must be built in memory"

/-- A destination in fresh storage for a value of a type, with the code that computes its
address and the matching source. -/
@[expose]
public def tempFor (width : Width) (ty : Ty) : M (Flat.Stmt × Dest × Src) :=
  match ty with
  | .unit => pure (.skip, .none, .none)
  | .scalar s =>
    if width.bytes < s.bytes width then do
      let n ← freshSlot
      let _ ← freshSlot
      pure (.skip, .pair n, .wide (.slot n) (.slot (n + 1)))
    else freshSlot >>= fun n => pure (.skip, .slot n, .word (.slot n))
  | .ref _ _ => freshSlot >>= fun n => pure (.skip, .slot n, .word (.slot n))
  | .slice _ _ => do
    let n ← freshSlot;
    let _ ← freshSlot;
    pure (.skip, .pair n, .pair n)
  | _ => do
    let off ← allocData width ty;
    let t ← freshSlot;
    pure (.frameAddr t off, .mem t 0, .mem t 0)

/-- Bitmask for the low 32 bits (`2 ^ 32 - 1`). -/
@[expose]
public def u32Mask : Nat :=
  2 ^ 32 - 1

/-- Narrow `src` to `target` in `t` when `target` is narrower than `width`. -/
@[expose]
public def convWNarrow (width : Width) (target : Scalar) (t : Nat) (src : Flat.Operand) :
    Flat.Stmt :=
  if target.bytes width < width.bytes then
    if target.signed then .seq (.mov t src) (canonOf width target t)
    else .bin t .band src (.imm (target.size width - 1))
  else .mov t src

/-- The words of one argument of a call, with the code that computes them. When `cCall` holds,
32-bit scalar arguments are sign-extended to 64 bits to match C's RISC-V calling convention. -/
@[expose]
public def argWords (scope : Scope) (cCall : Bool) (cls : ParamClass) (a : Atom) :
    M (Flat.Stmt × List Flat.Operand) :=
  match cls with
  | .none => pure (.skip, [])
  | .ref => do
    let (c, op) ← atomOperand scope a;
    pure (c, [op])
  | .slice => do
    let (c, src, _) ← atomSrc scope a
    match src with
    | .pair f =>
      pure (c, [.slot f, .slot (f + 1)])
    | _ =>
      refuse "a slice argument that is not a slice"
  | .word bytes => do
    let (c, src, ty) ← atomSrc scope a
    match src with
    | .word op =>
      if scope.width.bits = 64 then
        if cCall && isWord32 ty then
          let t ← freshSlot;
          pure (.seq c (sext32 t op), [.slot t])
        else if ty = .scalar .i32 then
          -- an `Int32`'s word extends its sign, and a Millipede or system call passes its number
          let t ← freshSlot;
          pure (.seq c (.bin t .band op (.imm u32Mask)), [.slot t])
        else
          pure (c, [op])
      else
        pure (c, [op])
    | .mem addr off =>
      let t ← freshSlot;
      let read ← bytesToWord scope.width.bytes bytes addr off t
      if scope.width.bits = 64 && cCall && isWord32 ty then
        pure (.seq c (.seq read (sext32 t (.slot t))), [.slot t])
      else
        pure (.seq c read, [.slot t])
    | _ =>
      refuse "an argument that is not one word"
  | .wide => do
    let (c, lo, hi) ← atomWide scope a
    pure (c, [lo, hi])

/-- The words of all the arguments of a call. -/
@[expose]
public def argsWords (scope : Scope) (cCall : Bool) :
    List ParamClass → List Atom → M (Flat.Stmt × List Flat.Operand)
  | [], [] => return (.skip, [])
  | [], _ :: _ => refuse "a call has the wrong number of arguments"
  | _ :: _, [] => refuse "a call has the wrong number of arguments"
  | c :: cs, a :: as => do
    let (code, ws) ← argWords scope cCall c a
    let (codes, wss) ← argsWords scope cCall cs as
    return (.seq code codes, ws ++ wss)

/-- Code that returns from the function with the value at `src`. 32-bit scalar results are
sign-extended to 64 bits to match C's RISC-V calling convention. -/
@[expose]
public def emitReturn (scope : Scope) (src : Src) : M Flat.Stmt :=
  match scope.result with
  | .none => pure (.ret [])
  | .words count bytes =>
    match src with
    | .word op =>
      if scope.width.bits = 64 && isWord32 scope.resultTy then
        freshSlot >>= fun t => pure (.seq (sext32 t op) (.ret [.slot t]))
      else pure (.ret [op])
    | .wide lo hi => pure (.ret [lo, hi])
    | .mem a o => do
      let wb := scope.width.bytes
      let r1 ← freshSlot
      let first ← bytesToWord wb (min bytes wb) a o r1
      if count = 1 then
        if scope.width.bits = 64 && isWord32 scope.resultTy then
          pure (.seq first (.seq (sext32 r1 (.slot r1)) (.ret [.slot r1])))
        else
          pure (.seq first (.ret [.slot r1]))
      else
        let r2 ← freshSlot
        let second ← bytesToWord wb (bytes - wb) a (o + wb) r2
        pure (seqs [first, second, .ret [.slot r1, .slot r2]])
    | _ => refuse "a result in words that is not a word or in memory"
  | .hidden _ =>
    match src with
    | .mem _ _ => do
      let c ← copy scope.width scope.resultTy src (.mem scope.hiddenSlot 0)
      pure (.seq c (.ret [.slot scope.hiddenSlot]))
    | _ => refuse "a result through a hidden pointer that is not in memory"

/-- How a call passes its hidden result pointer, if it has one. This is data. -/
public structure Hidden where
  /-- the code that computes the pointer -/
  code : Flat.Stmt
  /-- the pointer as argument words, empty when there is none -/
  words : List Flat.Operand
  /-- the code that copies the result from the buffer to the destination after the call -/
  copyOut : Flat.Stmt
  /-- where the call's result words go -/
  dest : Dest

/-- The hidden result pointer of a call whose result has class `result`. Its buffer is fresh,
because the destination may be a place that a reference argument of the call also reaches, and
the result is copied there after the call. -/
@[expose]
public def hiddenOf (scope : Scope) (sig : Sig) (result : ResultClass) (dest : Dest) : M Hidden :=
  match result with
  | .hidden _ => do
    let (c, d, src) ← tempFor scope.width sig.result
    let (a, o) ← memDest d "a hidden result"
    let t ← freshSlot
    let out ← copy scope.width sig.result src dest
    pure ⟨.seq c (.bin t .add (.slot a) (.imm o)), [Flat.Operand.slot t], out, Dest.none⟩
  | _ => pure ⟨.skip, [], .skip, dest⟩

/-- The statement of a call by symbol or system call, with the hidden pointer's words
`hiddenWords`, the argument words `words` and the result slots `dsts`. -/
@[expose]
public def callStmtOf (scope : Scope) (callee : Callee) (hiddenWords words : List Flat.Operand)
    (dsts : List Nat) : M Flat.Stmt :=
  match callee with
  | .fn sym => pure (.call sym (hiddenWords ++ words) dsts false)
  | .externC sym => pure (.call sym (hiddenWords ++ words) dsts true)
  | .syscall number =>
    if 2 ^ scope.width.bits ≤ number then
      refuse s!"system call number {number} does not fit in a word"
    else
      match dsts with
      | [] => freshSlot >>= fun d => pure (.syscall (.imm number :: words) d)
      | [d] => pure (.syscall (.imm number :: words) d)
      | _ => refuse "a system call returns at most one word"

/-- The code that makes a scalar result narrower than a word canonical, as Core takes an
extern's result modulo the size of its type, because a C callee leaves the bytes above it
unspecified. -/
@[expose]
public def maskOf (width : Width) (ty : Ty) (dsts : List Nat) : Flat.Stmt :=
  match ty, dsts with
  | .scalar s, [r] => canonOf width s r
  | _, _ => .skip

/-- The code that writes the result words `dsts` of a result of type `ty` and class `result`
to the destination. -/
@[expose]
public def resultCodeOf (width : Width) (ty : Ty) (result : ResultClass) (dsts : List Nat)
    (dest : Dest) : M Flat.Stmt :=
  match result, dsts with
  | .words 1 _, [r] =>
    if Ty.isWord width ty then copy width ty (.word (.slot r)) dest
    else
      match dest with
      | .mem a o => wordToBytes width.bytes (ty.size width) (.slot r) a o
      | _ => pure .skip
  | .words 2 bytes, [r1, r2] =>
    if Ty.isWide width ty then copy width ty (.wide (.slot r1) (.slot r2)) dest
    else
      match dest with
      | .mem a o => do
        let low ← wordToBytes width.bytes width.bytes (.slot r1) a o
        pure
            (.seq low
              (← wordToBytes width.bytes (bytes - width.bytes) (.slot r2) a (o + width.bytes)))
      | _ => pure .skip
  | _, _ => pure .skip

/-- The code of a call: the argument words, the call by symbol or system call, and the result
words written to the destination. -/
@[expose]
public def lowerCall (scope : Scope) (callee : Callee) (sig : Sig) (args : List Atom)
    (dest : Dest) : M Flat.Stmt := do
  let conv ←
    match Convention.ofSig scope.width sig with
    | .ok c =>
      pure c
    | .error e =>
      refuse s!"call of {repr callee}: {e}"
  let cCall :=
    match callee with
    | .externC _ => true
    | _ => false
  let (argCode, words) ← argsWords scope cCall conv.params args
  let hidden ← hiddenOf scope sig conv.result dest
  let dsts ← (List.range conv.resultWords).mapM fun _ => freshSlot
  let callStmt ← callStmtOf scope callee hidden.words words dsts
  let resultCode ← resultCodeOf scope.width sig.result conv.result dsts hidden.dest
  return seqs
      [argCode, hidden.code, callStmt, maskOf scope.width sig.result dsts, resultCode,
        hidden.copyOut]

/-- Code that tests whether a word equals a number, into a fresh slot. -/
@[expose]
public def testEq (op : Flat.Operand) (n : Nat) : M (Flat.Stmt × Flat.Operand) := do
  let t ← freshSlot
  return (.bin t .eq op (.imm n), .slot t)

/-- Code that negates the 64-bit two-word value `(lo, hi)` into `(dstLo, dstHi)`. -/
@[expose]
public def neg64Code (lo hi : Flat.Operand) (dstLo dstHi : Nat) : M Flat.Stmt := do
  let brw ← freshSlot
  return seqs
      [.bin brw .ne lo (.imm 0), .bin dstLo .sub (.imm 0) lo, .bin dstHi .sub (.imm 0) hi,
        .bin dstHi .sub (.slot dstHi) (.slot brw)]

/-- Code that divides the 64-bit unsigned integer `(alo, ahi)` by `(blo, bhi)` in 64 iterations,
putting the quotient in `(qlo, qhi)` and the remainder in `(rlo, rhi)`. Each iteration charges
one unit of cost. -/
@[expose]
public def udiv64Code (alo ahi blo bhi : Flat.Operand) (qlo qhi rlo rhi : Nat) : M Flat.Stmt := do
  let xlo ← freshSlot
  let xhi ← freshSlot
  let cnt ← freshSlot
  let test ← freshSlot
  let topX ← freshSlot
  let t1 ← freshSlot
  let t2 ← freshSlot
  let ge ← freshSlot
  let eqHi ← freshSlot
  let leLo ← freshSlot
  let brw ← freshSlot
  addWork 64
  let subStep :=
    seqs
      [.bin brw .ult (.slot rlo) blo, .bin rlo .sub (.slot rlo) blo, .bin rhi .sub (.slot rhi) bhi,
        .bin rhi .sub (.slot rhi) (.slot brw), .bin qlo .bor (.slot qlo) (.imm 1)]
  return seqs
      [.mov xlo alo, .mov xhi ahi, .mov qlo (.imm 0), .mov qhi (.imm 0), .mov rlo (.imm 0),
        .mov rhi (.imm 0), .mov cnt (.imm 0),
        .block
          (.loop
            (seqs
              [.bin test .ult (.slot cnt) (.imm 64), .ite (.slot test) .skip (.br 1), .tick 1,
                .bin topX .shr (.slot xhi) (.imm 31), .bin rhi .shl (.slot rhi) (.imm 1),
                .bin t1 .shr (.slot rlo) (.imm 31), .bin rhi .bor (.slot rhi) (.slot t1),
                .bin rlo .shl (.slot rlo) (.imm 1), .bin rlo .bor (.slot rlo) (.slot topX),
                .bin t1 .shr (.slot xlo) (.imm 31), .bin xhi .shl (.slot xhi) (.imm 1),
                .bin xhi .bor (.slot xhi) (.slot t1), .bin xlo .shl (.slot xlo) (.imm 1),
                .bin t1 .shr (.slot qlo) (.imm 31), .bin qhi .shl (.slot qhi) (.imm 1),
                .bin qhi .bor (.slot qhi) (.slot t1), .bin qlo .shl (.slot qlo) (.imm 1),
                .bin ge .ult bhi (.slot rhi), .bin eqHi .eq bhi (.slot rhi),
                .bin leLo .ule blo (.slot rlo), .bin t2 .band (.slot eqHi) (.slot leLo),
                .bin ge .bor (.slot ge) (.slot t2), .ite (.slot ge) subStep .skip,
                .bin cnt .add (.slot cnt) (.imm 1), .br 0]))]

/-- Code that computes the 64-bit wide binary operation `op` on `(alo, ahi)` and `(blo, bhi)`
into `(rlo, rhi)`. -/
@[expose]
public def binWideCode (op : BinOp) (ty : Scalar) (rlo rhi : Nat) (alo ahi blo bhi : Flat.Operand) :
    M Flat.Stmt :=
  match op with
  | .add | .addW => do
    let c ← freshSlot
    return seqs
        [.bin rlo .add alo blo, .bin c .ult (.slot rlo) alo, .bin rhi .add ahi bhi,
          .bin rhi .add (.slot rhi) (.slot c)]
  | .sub | .subW => do
    let b ← freshSlot
    return seqs
        [.bin b .ult alo blo, .bin rlo .sub alo blo, .bin rhi .sub ahi bhi,
          .bin rhi .sub (.slot rhi) (.slot b)]
  | .mul | .mulW => do
    let p0 ← freshSlot
    let p1 ← freshSlot
    let p2 ← freshSlot
    return seqs
        [.bin rlo .mul alo blo, .bin p0 .mulhu alo blo, .bin p1 .mul alo bhi, .bin p2 .mul ahi blo,
          .bin rhi .add (.slot p0) (.slot p1), .bin rhi .add (.slot rhi) (.slot p2)]
  | .mulHi => do
    let p00h ← freshSlot
    let p01l ← freshSlot
    let p01h ← freshSlot
    let p10l ← freshSlot
    let p10h ← freshSlot
    let p11l ← freshSlot
    let p11h ← freshSlot
    let s1 ← freshSlot
    let c1 ← freshSlot
    let s2 ← freshSlot
    let c2 ← freshSlot
    let cmid ← freshSlot
    let t1 ← freshSlot
    let d1 ← freshSlot
    let t2 ← freshSlot
    let d2 ← freshSlot
    let d3 ← freshSlot
    let chi ← freshSlot
    return seqs
        [.bin p00h .mulhu alo blo, .bin p01l .mul alo bhi, .bin p01h .mulhu alo bhi,
          .bin p10l .mul ahi blo, .bin p10h .mulhu ahi blo, .bin p11l .mul ahi bhi,
          .bin p11h .mulhu ahi bhi, .bin s1 .add (.slot p00h) (.slot p01l),
          .bin c1 .ult (.slot s1) (.slot p00h), .bin s2 .add (.slot s1) (.slot p10l),
          .bin c2 .ult (.slot s2) (.slot s1), .bin cmid .add (.slot c1) (.slot c2),
          .bin t1 .add (.slot p01h) (.slot p10h), .bin d1 .ult (.slot t1) (.slot p01h),
          .bin t2 .add (.slot t1) (.slot p11l), .bin d2 .ult (.slot t2) (.slot t1),
          .bin rlo .add (.slot t2) (.slot cmid), .bin d3 .ult (.slot rlo) (.slot t2),
          .bin chi .add (.slot d1) (.slot d2), .bin chi .add (.slot chi) (.slot d3),
          .bin rhi .add (.slot p11h) (.slot chi)]
  | .band => pure (seqs [.bin rlo .band alo blo, .bin rhi .band ahi bhi])
  | .bor => pure (seqs [.bin rlo .bor alo blo, .bin rhi .bor ahi bhi])
  | .bxor => pure (seqs [.bin rlo .bxor alo blo, .bin rhi .bxor ahi bhi])
  | .shl => do
    let isZero ← freshSlot
    let lt32 ← freshSlot
    let inv ← freshSlot
    let sub32 ← freshSlot
    let t ← freshSlot
    let smallCode :=
      seqs
        [.bin inv .sub (.imm 32) blo, .bin t .shr alo (.slot inv), .bin rhi .shl ahi blo,
          .bin rhi .bor (.slot rhi) (.slot t), .bin rlo .shl alo blo]
    let bigCode :=
      seqs [.bin sub32 .sub blo (.imm 32), .bin rhi .shl alo (.slot sub32), .mov rlo (.imm 0)]
    return seqs
        [.bin isZero .eq blo (.imm 0),
          .ite (.slot isZero) (seqs [.mov rlo alo, .mov rhi ahi])
            (seqs [.bin lt32 .ult blo (.imm 32), .ite (.slot lt32) smallCode bigCode])]
  | .shr => do
    let isZero ← freshSlot
    let lt32 ← freshSlot
    let inv ← freshSlot
    let sub32 ← freshSlot
    let t ← freshSlot
    let hiOp : Flat.BinOp := if ty.signed then .sar else .shr
    let smallCode :=
      seqs
        [.bin inv .sub (.imm 32) blo, .bin t .shl ahi (.slot inv), .bin rlo .shr alo blo,
          .bin rlo .bor (.slot rlo) (.slot t), .bin rhi hiOp ahi blo]
    let bigHi :=
      if ty.signed then Flat.Stmt.bin rhi .sar ahi (.imm 31) else Flat.Stmt.mov rhi (.imm 0)
    let bigCode := seqs [.bin sub32 .sub blo (.imm 32), .bin rlo hiOp ahi (.slot sub32), bigHi]
    return seqs
        [.bin isZero .eq blo (.imm 0),
          .ite (.slot isZero) (seqs [.mov rlo alo, .mov rhi ahi])
            (seqs [.bin lt32 .ult blo (.imm 32), .ite (.slot lt32) smallCode bigCode])]
  | .div | .mod => do
    let qlo ← freshSlot
    let qhi ← freshSlot
    let remLo ← freshSlot
    let remHi ← freshSlot
    if !ty.signed then
      let divCode ← udiv64Code alo ahi blo bhi qlo qhi remLo remHi
      if op == .div then
        return seqs [divCode, .mov rlo (.slot qlo), .mov rhi (.slot qhi)]
      else
        return seqs [divCode, .mov rlo (.slot remLo), .mov rhi (.slot remHi)]
    else
      let sa ← freshSlot
      let sb ← freshSlot
      let axlo ← freshSlot
      let axhi ← freshSlot
      let bxlo ← freshSlot
      let bxhi ← freshSlot
      let negA ← neg64Code alo ahi axlo axhi
      let negB ← neg64Code blo bhi bxlo bxhi
      let divCode ←
        udiv64Code (.slot axlo) (.slot axhi) (.slot bxlo) (.slot bxhi) qlo qhi remLo remHi
      let prepA := Flat.Stmt.ite (.slot sa) negA (seqs [.mov axlo alo, .mov axhi ahi])
      let prepB := Flat.Stmt.ite (.slot sb) negB (seqs [.mov bxlo blo, .mov bxhi bhi])
      if op == .div then
        let negSign ← freshSlot
        let negQ ← neg64Code (.slot qlo) (.slot qhi) rlo rhi
        return seqs
            [.bin sa .shr ahi (.imm 31), .bin sb .shr bhi (.imm 31), prepA, prepB, divCode,
              .bin negSign .bxor (.slot sa) (.slot sb),
              .ite (.slot negSign) negQ (seqs [.mov rlo (.slot qlo), .mov rhi (.slot qhi)])]
      else
        let negR ← neg64Code (.slot remLo) (.slot remHi) rlo rhi
        return seqs
            [.bin sa .shr ahi (.imm 31), .bin sb .shr bhi (.imm 31), prepA, prepB, divCode,
              .ite (.slot sa) negR (seqs [.mov rlo (.slot remLo), .mov rhi (.slot remHi)])]
  | _ => refuse "wide binary operation is not arithmetic"

/-- Code that computes a 64-bit wide comparison `op` on `(alo, ahi)` and `(blo, bhi)` into `t`. -/
@[expose]
public def binWideCmpCode (op : BinOp) (ty : Scalar) (t : Nat) (alo ahi blo bhi : Flat.Operand) :
    M Flat.Stmt := do
  let u ← freshSlot
  let v ← freshSlot
  let w ← freshSlot
  match op with
  | .eq =>
    return seqs [.bin u .eq alo blo, .bin v .eq ahi bhi, .bin t .band (.slot u) (.slot v)]
  | .ne =>
    return seqs [.bin u .ne alo blo, .bin v .ne ahi bhi, .bin t .bor (.slot u) (.slot v)]
  | .lt =>
    let hiOp : Flat.BinOp := if ty.signed then .slt else .ult
    return seqs
        [.bin u hiOp ahi bhi, .bin v .eq ahi bhi, .bin w .ult alo blo,
          .bin v .band (.slot v) (.slot w), .bin t .bor (.slot u) (.slot v)]
  | .le =>
    let hiOp : Flat.BinOp := if ty.signed then .slt else .ult
    return seqs
        [.bin u hiOp ahi bhi, .bin v .eq ahi bhi, .bin w .ule alo blo,
          .bin v .band (.slot v) (.slot w), .bin t .bor (.slot u) (.slot v)]
  | _ =>
    refuse "wide comparison is not a comparison"

/-- Lower a checked operation into a `Result` destination. -/
@[expose]
public def lowerChecked (scope : Scope) (op : CheckedOp) (ty : Scalar) (lhs rhs : Atom)
    (dest : Dest) : M Flat.Stmt := do
  if scope.width.bytes < ty.bytes scope.width then
    let (c1, alo, ahi) ← atomWide scope lhs
    let (c2, blo, bhi) ← atomWide scope rhs
    match dest with
    | .none =>
      return seqs [.tick 1, c1, c2]
    | _ =>
      let (addr, off) ← memDest dest "a checked result"
      let resTy : Ty := .result .unit (.scalar ty)
      let rlo ← freshSlot
      let rhi ← freshSlot
      let bad ← freshSlot
      let compute ←
        match op with
        | .add =>
          do
            let c1s ← freshSlot
            let t ← freshSlot
            let ch1 ← freshSlot
            let ch2 ← freshSlot
            pure
                (seqs
                  [.bin rlo .add alo blo, .bin c1s .ult (.slot rlo) alo, .bin t .add ahi bhi,
                    .bin ch1 .ult (.slot t) ahi, .bin rhi .add (.slot t) (.slot c1s),
                    .bin ch2 .ult (.slot rhi) (.slot t), .bin bad .bor (.slot ch1) (.slot ch2)])
        | .sub =>
          do
            let brw ← freshSlot
            let hiLt ← freshSlot
            let hiEq ← freshSlot
            let hiBrw ← freshSlot
            pure
                (seqs
                  [.bin brw .ult alo blo, .bin rlo .sub alo blo, .bin rhi .sub ahi bhi,
                    .bin rhi .sub (.slot rhi) (.slot brw), .bin hiLt .ult ahi bhi,
                    .bin hiEq .eq ahi bhi, .bin hiBrw .band (.slot hiEq) (.slot brw),
                    .bin bad .bor (.slot hiLt) (.slot hiBrw)])
        | .mul =>
          do
            let p0h ← freshSlot
            let p1l ← freshSlot
            let p1h ← freshSlot
            let p2l ← freshSlot
            let p2h ← freshSlot
            let s1 ← freshSlot
            let c1s ← freshSlot
            let c2s ← freshSlot
            let nzA ← freshSlot
            let nzB ← freshSlot
            let bothNz ← freshSlot
            let nz1 ← freshSlot
            let nz2 ← freshSlot
            pure
                (seqs
                  [.bin rlo .mul alo blo, .bin p0h .mulhu alo blo, .bin p1l .mul alo bhi,
                    .bin p1h .mulhu alo bhi, .bin p2l .mul ahi blo, .bin p2h .mulhu ahi blo,
                    .bin s1 .add (.slot p0h) (.slot p1l), .bin c1s .ult (.slot s1) (.slot p0h),
                    .bin rhi .add (.slot s1) (.slot p2l), .bin c2s .ult (.slot rhi) (.slot s1),
                    .bin nzA .ne ahi (.imm 0), .bin nzB .ne bhi (.imm 0),
                    .bin bothNz .band (.slot nzA) (.slot nzB), .bin nz1 .ne (.slot p1h) (.imm 0),
                    .bin nz2 .ne (.slot p2h) (.imm 0), .bin bad .bor (.slot bothNz) (.slot nz1),
                    .bin bad .bor (.slot bad) (.slot nz2), .bin bad .bor (.slot bad) (.slot c1s),
                    .bin bad .bor (.slot bad) (.slot c2s)])
      let payOff :=
        Layout.payloadOffset scope.width
          (TyList.shapes scope.width (.cons (.scalar ty) (.cons .unit .nil)))
      let zero ← zeroBytes scope.width.bytes (resTy.size scope.width) addr off
      let tagW ← accessOf scope.width.bytes
      let okCode :=
        seqs
          [.store tagW (.slot addr) off (.imm 0),
            ←
              copy scope.width (.scalar ty) (.wide (.slot rlo) (.slot rhi))
                  (.mem addr (off + payOff))]
      let errCode := Flat.Stmt.store tagW (.slot addr) off (.imm 1)
      return seqs [.tick 1, c1, c2, compute, zero, .ite (.slot bad) errCode okCode]
  else
    let (c1, a) ← atomOperand scope lhs
    let (c2, b) ← atomOperand scope rhs
    match dest with
    | .none =>
      return seqs [.tick 1, c1, c2]
    | _ =>
      let (addr, off) ← memDest dest "a checked result"
      let resTy : Ty := .result .unit (.scalar ty)
      let r ← freshSlot
      let bad ← freshSlot
      let limit := ty.size scope.width - 1
      -- the result word `r` and whether the operation does not fit, `bad`
      let compute ←
        match op with
        | .add =>
          pure
              (seqs
                [.bin r .add a b,
                  if limit + 1 = 2 ^ scope.width.bits then .bin bad .ult (.slot r) a
                  else .bin bad .ult (.imm limit) (.slot r)])
        | .sub =>
          pure (seqs [.bin r .sub a b, .bin bad .ult a b])
        | .mul =>
          if limit + 1 = 2 ^ scope.width.bits then
            do
              let q ← freshSlot
              let nz ← freshSlot
              pure
                  (seqs
                    [.bin r .mul a b, .bin q .udiv (.slot r) a, .bin bad .ne (.slot q) b,
                      .bin nz .ne a (.imm 0), .bin bad .band (.slot bad) (.slot nz)])
          else
            pure (seqs [.bin r .mul a b, .bin bad .ult (.imm limit) (.slot r)])
      let payOff :=
        Layout.payloadOffset scope.width
          (TyList.shapes scope.width (.cons (.scalar ty) (.cons .unit .nil)))
      let zero ← zeroBytes scope.width.bytes (resTy.size scope.width) addr off
      let tagW ← accessOf scope.width.bytes
      let okCode :=
        seqs
          [.store tagW (.slot addr) off (.imm 0),
            ← copy scope.width (.scalar ty) (.word (.slot r)) (.mem addr (off + payOff))]
      let errCode := Flat.Stmt.store tagW (.slot addr) off (.imm 1)
      return seqs [.tick 1, c1, c2, compute, zero, .ite (.slot bad) errCode okCode]

/-- Lower a unary operation. -/
@[expose]
public def lowerUn (scope : Scope) (op : UnOp) (ty : Scalar) (arg : Atom) (dest : Dest) :
    M Flat.Stmt := do
  let resScalar : Scalar :=
    match op with
    | .not => ty
    | .toU64 => .u64
    | .toU8 | .toU8W => .u8
    | .toUsize => .usize
    | .conv target | .convW target => target
  let resTy : Ty := .scalar resScalar
  let inWide := scope.width.bytes < ty.bytes scope.width
  let outWide := scope.width.bytes < resScalar.bytes scope.width
  if inWide then
    let (c, alo, ahi) ← atomWide scope arg
    if outWide then
      let make (rlo rhi : Nat) : M Flat.Stmt :=
        match op with
        | .not => pure (seqs [.bin rlo .bxor alo (.imm u32Mask), .bin rhi .bxor ahi (.imm u32Mask)])
        | _ => pure (seqs [.mov rlo alo, .mov rhi ahi])
      return seqs [.tick 1, c, ← toDestWide scope.width resTy dest make]
    else
      let make : Nat → Flat.Stmt := fun t =>
        match op with
        | .toU8W => .bin t .band alo (.imm 255)
        | .convW target => convWNarrow scope.width target t alo
        | _ => .mov t alo
      return seqs [.tick 1, c, ← toDest scope.width resTy dest make]
  else
    let (c, a) ← atomOperand scope arg
    if outWide then
      let make (rlo rhi : Nat) : M Flat.Stmt :=
        match op with
        | .toU64 => pure (seqs [.mov rlo a, .mov rhi (.imm 0)])
        | _ =>
          if ty == .i32 then pure (seqs [.mov rlo a, .bin rhi .sar a (.imm 31)])
          else pure (seqs [.mov rlo a, .mov rhi (.imm 0)])
      return seqs [.tick 1, c, ← toDestWide scope.width resTy dest make]
    else
      let make : Nat → Flat.Stmt := fun t =>
        match op, ty with
        | .not, .bool => .bin t .bxor a (.imm 1)
        | .not, s => .bin t .bxor a (.imm (s.word scope.width (s.size scope.width - 1)))
        | .toU8W, _ => .bin t .band a (.imm 255)
        -- an `Int32`'s number is the low half of its word on 64-bit
        | .toU64, .i32 | .toUsize, .i32 =>
          if scope.width.bits = 64 then .bin t .band a (.imm u32Mask) else .mov t a
        | .convW target, _ => convWNarrow scope.width target t a
        | _, _ => .mov t a
      return seqs [.tick 1, c, ← toDest scope.width resTy dest make]

/-- Lower a pair of borrows `&p, &q`. -/
@[expose]
public def lowerBorrow2 (scope : Scope) (p q : Place) (dest : Dest) : M Flat.Stmt := do
  let rp ← resolvePlace scope p;
  let rq ← resolvePlace scope q
  match rp.loc, rq.loc with
  | .mem a o, .mem b o' =>
    match dest with
    | .none =>
      return seqs [.tick 1, rp.code, rq.code]
    | _ =>
      let (d, e) ← memDest dest "a pair of references"
      let w ← accessOf scope.width.bytes
      let t ← freshSlot;
      let u ← freshSlot
      return seqs
          [.tick 1, rp.code, rq.code, .bin t .add (.slot a) (.imm o),
            .bin u .add (.slot b) (.imm o'), .store w (.slot d) e (.slot t),
            .store w (.slot d) (e + scope.width.bytes) (.slot u)]
  | _, _ =>
    refuse "a double borrow of places that are not in memory"

/-- Lower a slice operation. -/
@[expose]
public def lowerSlice (scope : Scope) (p : Place) (lo hi : Atom) (dest : Dest) : M Flat.Stmt := do
  let r ← resolvePlace scope p;
  let (c1, l) ← atomOperand scope lo
  let (c2, h) ← atomOperand scope hi
  let (baseCode, baseSlot, elem) ←
    match r.ty, r.loc with
    | .arr elem _, .mem a o =>
      do
        let t ← freshSlot;
        pure (Flat.Stmt.bin t .add (.slot a) (.imm o), t, elem)
    | .slice _ elem, .pair f =>
      pure (Flat.Stmt.skip, f, elem)
    | _, _ =>
      refuse "a slice of a value that is not an array or a slice"
  let (ac, ptr) ← indexAddr (.slot baseSlot) l (elem.size scope.width)
  let len ← freshSlot
  -- the address and the length go to two adjacent slots, which are then copied
  let pair ← freshSlot;
  let _ ← freshSlot
  let c3 ← copy scope.width (.slice false elem) (.pair pair) dest
  return seqs
      [.tick 1, r.code, c1, c2, baseCode, ac, .bin len .sub h l, .mov pair (.slot ptr),
        .mov (pair + 1) (.slot len), c3]

/-- Lower a `.len` query on an array or slice. -/
@[expose]
public def lowerLen (scope : Scope) (p : Place) (dest : Dest) : M Flat.Stmt := do
  let r ← resolvePlace scope p
  match r.ty, r.loc with
  | .slice _ _, .pair f =>
    return seqs [.tick 1, ← copy scope.width .usize (.word (.slot (f + 1))) dest]
  | .arr _ n, _ =>
    if 2 ^ scope.width.bits ≤ n then
      refuse s!"the length {n} of an array does not fit a usize"
    return seqs [.tick 1, ← copy scope.width .usize (.word (.imm n)) dest]
  | _, _ =>
    refuse "the length of a value that is not an array or a slice"

/-- Lower a structure or array construction. -/
@[expose]
public def lowerMk (scope : Scope) (ty : Ty) (args : List Atom) (dest : Dest) : M Flat.Stmt := do
  match dest with
  | .none =>
    return .tick 1
  | _ =>
    let (a, o) ← memDest dest "a structure or array"
    let parts : List (Ty × Nat) ←
      match ty with
      | .struct fields _ =>
        pure (fields.toList.zip (fields.fieldOffsets scope.width))
      | .arr elem n =>
        pure ((List.range n).map fun i => (elem, i * elem.size scope.width))
      | _ =>
        refuse "a construction of a type that is not a structure or an array"
    if parts.length ≠ args.length then
      refuse "a construction with the wrong number of parts"
    let zero ← zeroBytes scope.width.bytes (ty.size scope.width) a o
    let writes ←
      (parts.zip args).mapM fun ((pty, poff), arg) => do
          let (c, src, _) ← atomSrc scope arg
          return .seq c (← copy scope.width pty src (.mem a (o + poff)))
    return seqs ([.tick 1, zero] ++ writes)

/-- Lower an enum constructor. -/
@[expose]
public def lowerCtor (scope : Scope) (ty : Ty) (tag : Nat) (payload : Atom) (dest : Dest) :
    M Flat.Stmt := do
  match dest with
  | .none =>
    return .tick 1
  | _ =>
    let (a, o) ← memDest dest "an enum value"
    let payloads ←
      match ty with
      | .enum payloads _ =>
        pure payloads
      | _ =>
        refuse "a constructor of a type that is not an enum"
    let pty ←
      match payloads.get? tag with
      | some t =>
        pure t
      | none =>
        refuse s!"constructor {tag} does not exist"
    if 2 ^ scope.width.bits ≤ tag then
      refuse s!"constructor {tag} does not fit in a word"
    let payOff := Layout.payloadOffset scope.width (payloads.shapes scope.width)
    let zero ← zeroBytes scope.width.bytes (ty.size scope.width) a o
    let tagW ← accessOf scope.width.bytes
    let (c, src, _) ← atomSrc scope payload
    let write ← copy scope.width pty src (.mem a (o + payOff))
    return seqs [.tick 1, zero, .store tagW (.slot a) o (.imm tag), c, write]

/-- Lower a binary operation, placing its scalar or boolean result at `dest`. -/
@[expose]
public def lowerBin (scope : Scope) (op : BinOp) (ty : Scalar) (lhs rhs : Atom) (dest : Dest) :
    M Flat.Stmt := do
  if scope.width.bytes < ty.bytes scope.width then
    let (c1, alo, ahi) ← atomWide scope lhs
    let (c2, blo, bhi) ← atomWide scope rhs
    match op with
    | .eq | .ne | .lt | .le =>
      match dest with
      | .none =>
        return seqs [.tick 1, c1, c2]
      | .slot n =>
        let cmp ← binWideCmpCode op ty n alo ahi blo bhi
        return seqs [.tick 1, c1, c2, cmp]
      | _ =>
        let t ← freshSlot
        let cmp ← binWideCmpCode op ty t alo ahi blo bhi
        let cp ← copy scope.width .bool (.word (.slot t)) dest
        return seqs [.tick 1, c1, c2, cmp, cp]
    | _ =>
      let c3 ←
        toDestWide scope.width (.scalar ty) dest fun rlo rhi =>
            binWideCode op ty rlo rhi alo ahi blo bhi
      return seqs [.tick 1, c1, c2, c3]
  else
    let (c1, a) ← atomOperand scope lhs;
    let (c2, b) ← atomOperand scope rhs
    let resultTy : Ty :=
      match op with
      | .eq | .ne | .lt | .le => .bool
      | _ => .scalar ty
    let c3 ← toDest scope.width resultTy dest fun t => binCode scope.width op ty t a b
    return seqs [.tick 1, c1, c2, c3]

/-- Lower a borrow of a place, producing the address of its memory location. -/
@[expose]
public def lowerBorrow (scope : Scope) (p : Place) (dest : Dest) : M Flat.Stmt := do
  let r ← resolvePlace scope p
  match r.loc with
  | .mem a o =>
    let c ← toDest scope.width (.ref false r.ty) dest fun t => .bin t .add (.slot a) (.imm o)
    return seqs [.tick 1, r.code, c]
  | _ =>
    refuse "a borrow of a place that is not in memory"

mutual
/-- Lower a term, putting its value at `dest`. -/
@[expose]
public def lowerExp (scope : Scope) (e : Exp) (dest : Dest) : M Flat.Stmt :=
  match e with
  | .atom a => do
    let (code, src, ty) ← atomSrc scope a
    return seqs [.tick 1, code, ← copy scope.width ty src dest]
  | .bin op ty lhs rhs => lowerBin scope op ty lhs rhs dest
  | .checked op ty lhs rhs => lowerChecked scope op ty lhs rhs dest
  | .un op ty arg => lowerUn scope op ty arg dest
  | .read p => do
    let r ← resolvePlace scope p
    let src :=
      match r.loc with
      | .pair n =>
        if Ty.isWide scope.width r.ty then Src.wide (.slot n) (.slot (n + 1)) else .pair n
      | loc => loc.src
    return seqs [.tick 1, r.code, ← copy scope.width r.ty src dest]
  | .borrow _ p => lowerBorrow scope p dest
  | .borrow2 p q => lowerBorrow2 scope p q dest
  | .slice _ p lo hi => lowerSlice scope p lo hi dest
  | .len p => lowerLen scope p dest
  | .mk ty args => lowerMk scope ty args dest
  | .ctor ty tag payload => lowerCtor scope ty tag payload dest
  | .call callee sig args => return .seq (.tick 1) (← lowerCall scope callee sig args dest)
  | .letIn ty bound body => do
    withinScope do
        let home ← homeFor scope.width ty (borrowsAt 0 body);
        let (hc, hd) ← homeDest scope.width ty home
        let b ← lowerExp scope bound hd;
        let rest ← lowerExp (scope.push ⟨ty, home, true⟩) body dest
        return seqs [.tick 1, hc, b, rest]
  | .assign p rhs => do
    -- the right side runs into a temporary of the place's type, and the place is resolved after
    -- it, as Core resolves it, so the right side cannot move the place it writes
    let ty := (← resolvePlace scope p).ty
    let (tc, td, ts) ← tempFor scope.width ty;
    let c ← lowerExp scope rhs td
    let r ← resolvePlace scope p
    return seqs [.tick 1, tc, c, r.code, ← copy scope.width r.ty ts r.loc.dest]
  | .seq first second => do
    let a ← lowerExp scope first .none;
    let b ← lowerExp scope second dest
    return seqs [.tick 1, a, b]
  | .ite cond thenBranch elseBranch => do
    let (c, op) ← atomOperand scope cond
    let t ← lowerExp scope thenBranch dest;
    let e ← lowerExp scope elseBranch dest
    return seqs [.tick 1, c, .ite op t e]
  | .matchEnum scrut arms => do
    let r ← resolvePlace scope scrut
    match r.ty, r.loc with
    | .enum payloads _, .mem a o =>
      let tag ← freshSlot;
      let tagW ← accessOf scope.width.bytes
      let payOff := Layout.payloadOffset scope.width (payloads.shapes scope.width)
      let chain ← lowerArms scope payloads arms 0 (.slot tag) (.mem a (o + payOff)) dest
      return seqs [.tick 1, r.code, .load tag tagW (.slot a) o, chain]
    | _, _ =>
      refuse "a match on a value that is not an enum in memory"
  | .switch scrut cases arms dflt => do
    let (_, _, scrutTy) ← atomSrc scope scrut
    if Ty.isWide scope.width scrutTy then
      let (c, alo, ahi) ← atomWide scope scrut
      let dfltCode ← lowerExp scope dflt dest
      let chain ← lowerCasesWide scope cases arms dfltCode alo ahi dest
      return seqs [.tick 1, c, chain]
    else
      let (c, op) ← atomOperand scope scrut;
      let dfltCode ← lowerExp scope dflt dest
      let chain ← lowerCases scope cases arms dfltCode op dest
      return seqs [.tick 1, c, chain]
  | .loop ty lo hi _ body => do
    if scope.width.bytes < ty.bytes scope.width then
      let (c1, lLo, lHi) ← atomWide scope lo
      let (c2, hLo, hHi) ← atomWide scope hi
      let cLo ← freshSlot
      let cHi ← freshSlot
      let bLo ← freshSlot
      let bHi ← freshSlot
      let ltHi ← freshSlot
      let eqHi ← freshSlot
      let ltLo ← freshSlot
      let test ← freshSlot
      let carry ← freshSlot
      withinScope do
          let borrowed := borrowsAt 0 body
          let (home, store) ←
            if borrowed then
              do
                let off ← allocData scope.width (.scalar ty)
                let t ← freshSlot
                let w ← accessOf scope.width.bytes
                pure
                    (Home.frame off,
                      seqs
                        [.frameAddr t off, .store w (.slot t) 0 (.slot cLo),
                          .store w (.slot t) scope.width.bytes (.slot cHi)])
            else
              pure (Home.slot cLo, Flat.Stmt.skip)
          let inner ←
            lowerExp { scope.push ⟨.scalar ty, home, false⟩ with inLoop := true } body .none
          return seqs
              [.tick 1, c1, c2, .mov bLo hLo, .mov bHi hHi, .mov cLo lLo, .mov cHi lHi,
                .block
                  (.loop
                    (seqs
                      [.bin ltHi .ult (.slot cHi) (.slot bHi),
                        .bin eqHi .eq (.slot cHi) (.slot bHi),
                        .bin ltLo .ult (.slot cLo) (.slot bLo),
                        .bin test .band (.slot eqHi) (.slot ltLo),
                        .bin test .bor (.slot ltHi) (.slot test), .ite (.slot test) .skip (.br 1),
                        store, .block inner, .bin cLo .add (.slot cLo) (.imm 1),
                        .bin carry .eq (.slot cLo) (.imm 0),
                        .bin cHi .add (.slot cHi) (.slot carry), .br 0]))]
    else
      let (c1, l) ← atomOperand scope lo;
      let (c2, h) ← atomOperand scope hi
      let counter ← freshSlot;
      let bound ← freshSlot;
      let test ← freshSlot
      withinScope do
          let borrowed := borrowsAt 0 body
          let (home, store) ←
            if borrowed then
              do
                let off ← allocData scope.width (.scalar ty);
                let t ← freshSlot
                let w ← accessOf (ty.bytes scope.width)
                pure (Home.frame off, seqs [.frameAddr t off, .store w (.slot t) 0 (.slot counter)])
            else
              pure (Home.slot counter, Flat.Stmt.skip)
          let inner ←
            lowerExp { scope.push ⟨.scalar ty, home, false⟩ with inLoop := true } body .none
          return seqs
              [.tick 1, c1, c2, .mov bound h, .mov counter l,
                .block
                  (.loop
                    (seqs
                      [.bin test .ult (.slot counter) (.slot bound),
                        .ite (.slot test) .skip (.br 1), store, .block inner,
                        .bin counter .add (.slot counter) (.imm 1), .br 0]))]
  | .brk => if scope.inLoop then return .seq (.tick 1) (.br 2) else refuse "`break` outside a loop"
  | .cont =>
    if scope.inLoop then return .seq (.tick 1) (.br 0) else refuse "`continue` outside a loop"
  | .ret a => do
    let (c, src, _) ← atomSrc scope a;
    return seqs [.tick 1, c, ← emitReturn scope src]
/-- Lower the arms of a `match` from constructor `k` on, as a chain of tests of the tag; the
last arm runs without a test. Each arm binds a copy of the payload at `payload`. -/
@[expose]
public def lowerArms (scope : Scope) (payloads : TyList) :
    ExpList → Nat → Flat.Operand → Src → Dest → M Flat.Stmt
  | .nil, _, _, _, _ => refuse "a match without arms"
  | .cons arm rest, k, tag, payload, dest => do
    let pty ←
      match payloads.get? k with
      | some t =>
        pure t
      | none =>
        refuse s!"a match arm for constructor {k}, which does not exist"
    let armCode ←
      withinScope do
          let home ← homeFor scope.width pty (borrowsAt 0 arm);
          let (hc, hd) ← homeDest scope.width pty home
          let bind ← copy scope.width pty payload hd
          let body ← lowerExp (scope.push ⟨pty, home, false⟩) arm dest
          return seqs [hc, bind, body]
    match rest with
    | .nil =>
      return armCode
    | _ =>
      let (tc, test) ← testEq tag k
      let others ← lowerArms scope payloads rest (k + 1) tag payload dest
      return seqs [tc, .ite test armCode others]
/-- Lower the arms of a `switch` as a chain of comparisons, ending in the lowered default. -/
@[expose]
public def lowerCases (scope : Scope) :
    List Nat → ExpList → Flat.Stmt → Flat.Operand → Dest → M Flat.Stmt
  | [], .nil, dflt, _, _ => return dflt
  | [], .cons _ _, _, _, _ => refuse "a switch with different numbers of cases and arms"
  | _ :: _, .nil, _, _, _ => refuse "a switch with different numbers of cases and arms"
  | c :: cs, .cons arm rest, dflt, op, dest => do
    let (tc, test) ← testEq op c;
    let armCode ← lowerExp scope arm dest
    let others ← lowerCases scope cs rest dflt op dest
    return seqs [tc, .ite test armCode others]
/-- Lower the arms of a `switch` on a 64-bit wide scalar as a chain of two-word comparisons. -/
@[expose]
public def lowerCasesWide (scope : Scope) :
    List Nat → ExpList → Flat.Stmt → Flat.Operand → Flat.Operand → Dest → M Flat.Stmt
  | [], .nil, dflt, _, _, _ => return dflt
  | [], .cons _ _, _, _, _, _ => refuse "a switch with different numbers of cases and arms"
  | _ :: _, .nil, _, _, _, _ => refuse "a switch with different numbers of cases and arms"
  | c :: cs, .cons arm rest, dflt, alo, ahi, dest => do
    let (tc1, eqLo) ← testEq alo (c % 2 ^ 32)
    let (tc2, eqHi) ← testEq ahi (c / 2 ^ 32)
    let test ← freshSlot
    let armCode ← lowerExp scope arm dest
    let others ← lowerCasesWide scope cs rest dflt alo ahi dest
    return seqs [tc1, tc2, .bin test .band eqLo eqHi, .ite (.slot test) armCode others]
end

/-! Explicit unfolding lemmas for `lowerExp`, `lowerArms`, and `lowerCases`, avoiding
Lean's equation-lemma regeneration on the mutual definition. -/

public theorem lowerExp_atom (scope : Scope) (a : Atom) (dest : Dest) :
    lowerExp scope (.atom a) dest =
      (do
        let (code, src, ty) ← atomSrc scope a
        return seqs [.tick 1, code, ← copy scope.width ty src dest]) :=
  rfl

/-- Unfolding equation for `lowerExp` on a binary operation. -/
public theorem lowerExp_bin {scope : Scope} {op : BinOp} {ty : Scalar} {lhs rhs : Atom}
    {dest : Dest} : lowerExp scope (.bin op ty lhs rhs) dest = lowerBin scope op ty lhs rhs dest :=
  rfl

/-- Unfolding equation for `lowerExp` on a checked arithmetic operation. -/
public theorem lowerExp_checked {scope : Scope} {op : CheckedOp} {ty : Scalar} {lhs rhs : Atom}
    {dest : Dest} :
    lowerExp scope (.checked op ty lhs rhs) dest = lowerChecked scope op ty lhs rhs dest :=
  rfl

/-- Unfolding equation for `lowerExp` on a unary operation. -/
public theorem lowerExp_un {scope : Scope} {op : UnOp} {ty : Scalar} {arg : Atom} {dest : Dest} :
    lowerExp scope (.un op ty arg) dest = lowerUn scope op ty arg dest :=
  rfl

public theorem lowerExp_read (scope : Scope) (p : Place) (dest : Dest) :
    lowerExp scope (.read p) dest =
      (do
        let r ← resolvePlace scope p
        let src :=
          match r.loc with
          | .pair n =>
            if Ty.isWide scope.width r.ty then Src.wide (.slot n) (.slot (n + 1)) else .pair n
          | loc => loc.src
        return seqs [.tick 1, r.code, ← copy scope.width r.ty src dest]) :=
  rfl

public theorem lowerExp_borrow (scope : Scope) (mut_ : Bool) (p : Place) (dest : Dest) :
    lowerExp scope (.borrow mut_ p) dest = lowerBorrow scope p dest :=
  rfl

public theorem lowerExp_borrow2 (scope : Scope) (p q : Place) (dest : Dest) :
    lowerExp scope (.borrow2 p q) dest = lowerBorrow2 scope p q dest :=
  rfl

/-- Unfolding equation for `lowerExp` on a slice expression. -/
public theorem lowerExp_slice {scope : Scope} {mut_ : Bool} {p : Place} {lo hi : Atom}
    {dest : Dest} : lowerExp scope (.slice mut_ p lo hi) dest = lowerSlice scope p lo hi dest :=
  rfl

public theorem lowerExp_len (scope : Scope) (p : Place) (dest : Dest) :
    lowerExp scope (.len p) dest = lowerLen scope p dest :=
  rfl

public theorem lowerExp_mk (scope : Scope) (ty : Ty) (args : List Atom) (dest : Dest) :
    lowerExp scope (.mk ty args) dest = lowerMk scope ty args dest :=
  rfl

/-- Unfolding equation for `lowerExp` on an enum constructor. -/
public theorem lowerExp_ctor {scope : Scope} {ty : Ty} {tag : Nat} {payload : Atom} {dest : Dest} :
    lowerExp scope (.ctor ty tag payload) dest = lowerCtor scope ty tag payload dest :=
  rfl

/-- Unfolding equation for `lowerExp` on a function, extern C, or system call. -/
public theorem lowerExp_call {scope : Scope} {callee : Callee} {sig : Sig} {args : List Atom}
    {dest : Dest} :
    lowerExp scope (.call callee sig args) dest =
      return .seq (.tick 1) (← lowerCall scope callee sig args dest) :=
  rfl

public theorem lowerExp_letIn (scope : Scope) (ty : Ty) (bound body : Exp) (dest : Dest) :
    lowerExp scope (.letIn ty bound body) dest =
      (withinScope do
        let home ← homeFor scope.width ty (borrowsAt 0 body);
        let (hc, hd) ← homeDest scope.width ty home
        let b ← lowerExp scope bound hd;
        let rest ← lowerExp (scope.push ⟨ty, home, true⟩) body dest
        return seqs [.tick 1, hc, b, rest]) :=
  rfl

public theorem lowerExp_assign (scope : Scope) (p : Place) (rhs : Exp) (dest : Dest) :
    lowerExp scope (.assign p rhs) dest =
      (do
        let ty := (← resolvePlace scope p).ty
        let (tc, td, ts) ← tempFor scope.width ty;
        let c ← lowerExp scope rhs td
        let r ← resolvePlace scope p
        return seqs [.tick 1, tc, c, r.code, ← copy scope.width r.ty ts r.loc.dest]) :=
  rfl

public theorem lowerExp_seq (scope : Scope) (first second : Exp) (dest : Dest) :
    lowerExp scope (.seq first second) dest =
      (do
        let a ← lowerExp scope first .none;
        let b ← lowerExp scope second dest
        return seqs [.tick 1, a, b]) :=
  rfl

public theorem lowerExp_ite (scope : Scope) (cond : Atom) (thenBranch elseBranch : Exp)
    (dest : Dest) :
    lowerExp scope (.ite cond thenBranch elseBranch) dest =
      (do
        let (c, op) ← atomOperand scope cond
        let t ← lowerExp scope thenBranch dest;
        let e ← lowerExp scope elseBranch dest
        return seqs [.tick 1, c, .ite op t e]) :=
  rfl

public theorem lowerExp_matchEnum (scope : Scope) (scrut : Place) (arms : ExpList) (dest : Dest) :
    lowerExp scope (.matchEnum scrut arms) dest =
      (do
        let r ← resolvePlace scope scrut
        match r.ty, r.loc with
        | .enum payloads _, .mem a o =>
          let tag ← freshSlot;
          let tagW ← accessOf scope.width.bytes
          let payOff := Layout.payloadOffset scope.width (payloads.shapes scope.width)
          let chain ← lowerArms scope payloads arms 0 (.slot tag) (.mem a (o + payOff)) dest
          return seqs [.tick 1, r.code, .load tag tagW (.slot a) o, chain]
        | _, _ =>
          refuse "a match on a value that is not an enum in memory") :=
  rfl

/-- Unfolding equation for `lowerExp` on a `switch` expression. -/
public theorem lowerExp_switch {scope : Scope} {scrut : Atom} {cases : List Nat} {arms : ExpList}
    {dflt : Exp} {dest : Dest} :
    lowerExp scope (.switch scrut cases arms dflt) dest =
      (do
        let (_, _, scrutTy) ← atomSrc scope scrut
        if Ty.isWide scope.width scrutTy then
          let (c, alo, ahi) ← atomWide scope scrut
          let dfltCode ← lowerExp scope dflt dest
          let chain ← lowerCasesWide scope cases arms dfltCode alo ahi dest
          return seqs [.tick 1, c, chain]
        else
          let (c, op) ← atomOperand scope scrut;
          let dfltCode ← lowerExp scope dflt dest
          let chain ← lowerCases scope cases arms dfltCode op dest
          return seqs [.tick 1, c, chain]) :=
  rfl

/-- Unfolding equation for `lowerExp` on a `loop` expression. -/
public theorem lowerExp_loop {scope : Scope} {ty : Scalar} {lo hi : Atom} {limit : Nat} {body : Exp}
    {dest : Dest} :
    lowerExp scope (.loop ty lo hi limit body) dest =
      (do
        if scope.width.bytes < ty.bytes scope.width then
          let (c1, lLo, lHi) ← atomWide scope lo
          let (c2, hLo, hHi) ← atomWide scope hi
          let cLo ← freshSlot
          let cHi ← freshSlot
          let bLo ← freshSlot
          let bHi ← freshSlot
          let ltHi ← freshSlot
          let eqHi ← freshSlot
          let ltLo ← freshSlot
          let test ← freshSlot
          let carry ← freshSlot
          withinScope do
              let borrowed := borrowsAt 0 body
              let (home, store) ←
                if borrowed then
                  do
                    let off ← allocData scope.width (.scalar ty)
                    let t ← freshSlot
                    let w ← accessOf scope.width.bytes
                    pure
                        (Home.frame off,
                          seqs
                            [.frameAddr t off, .store w (.slot t) 0 (.slot cLo),
                              .store w (.slot t) scope.width.bytes (.slot cHi)])
                else
                  pure (Home.slot cLo, Flat.Stmt.skip)
              let inner ←
                lowerExp { scope.push ⟨.scalar ty, home, false⟩ with inLoop := true } body .none
              return seqs
                  [.tick 1, c1, c2, .mov bLo hLo, .mov bHi hHi, .mov cLo lLo, .mov cHi lHi,
                    .block
                      (.loop
                        (seqs
                          [.bin ltHi .ult (.slot cHi) (.slot bHi),
                            .bin eqHi .eq (.slot cHi) (.slot bHi),
                            .bin ltLo .ult (.slot cLo) (.slot bLo),
                            .bin test .band (.slot eqHi) (.slot ltLo),
                            .bin test .bor (.slot ltHi) (.slot test),
                            .ite (.slot test) .skip (.br 1), store, .block inner,
                            .bin cLo .add (.slot cLo) (.imm 1), .bin carry .eq (.slot cLo) (.imm 0),
                            .bin cHi .add (.slot cHi) (.slot carry), .br 0]))]
        else
          let (c1, l) ← atomOperand scope lo;
          let (c2, h) ← atomOperand scope hi
          let counter ← freshSlot;
          let bound ← freshSlot;
          let test ← freshSlot
          withinScope do
              let borrowed := borrowsAt 0 body
              let (home, store) ←
                if borrowed then
                  do
                    let off ← allocData scope.width (.scalar ty);
                    let t ← freshSlot
                    let w ← accessOf (ty.bytes scope.width)
                    pure
                        (Home.frame off,
                          seqs [.frameAddr t off, .store w (.slot t) 0 (.slot counter)])
                else
                  pure (Home.slot counter, Flat.Stmt.skip)
              let inner ←
                lowerExp { scope.push ⟨.scalar ty, home, false⟩ with inLoop := true } body .none
              return seqs
                  [.tick 1, c1, c2, .mov bound h, .mov counter l,
                    .block
                      (.loop
                        (seqs
                          [.bin test .ult (.slot counter) (.slot bound),
                            .ite (.slot test) .skip (.br 1), store, .block inner,
                            .bin counter .add (.slot counter) (.imm 1), .br 0]))]) :=
  rfl

public theorem lowerExp_brk (scope : Scope) (dest : Dest) :
    lowerExp scope .brk dest =
      (if scope.inLoop then return .seq (.tick 1) (.br 2) else refuse "`break` outside a loop") :=
  rfl

public theorem lowerExp_cont (scope : Scope) (dest : Dest) :
    lowerExp scope .cont dest =
      (if scope.inLoop then return .seq (.tick 1) (.br 0)
      else refuse "`continue` outside a loop") :=
  rfl

public theorem lowerExp_ret (scope : Scope) (a : Atom) (dest : Dest) :
    lowerExp scope (.ret a) dest =
      (do
        let (c, src, _) ← atomSrc scope a;
        return seqs [.tick 1, c, ← emitReturn scope src]) :=
  rfl

/-- Unfolding equation for `lowerArms` on an empty arm list. -/
public theorem lowerArms_nil {scope : Scope} {payloads : TyList} {k : Nat} {tag : Flat.Operand}
    {payload : Src} {dest : Dest} :
    lowerArms scope payloads .nil k tag payload dest = refuse "a match without arms" :=
  rfl

/-- Unfolding equation for `lowerArms` on a non-empty arm list. -/
-- readability-allow: binders (equation lemma for 7-argument mutual function lowerArms used by LowerSim* and LowerCtExpr)
public theorem lowerArms_cons {scope : Scope} {payloads : TyList} {arm : Exp} {rest : ExpList}
    {k : Nat} {tag : Flat.Operand} {payload : Src} {dest : Dest} :
    lowerArms scope payloads (.cons arm rest) k tag payload dest =
      (do
        let pty ←
          match payloads.get? k with
          | some t =>
            pure t
          | none =>
            refuse s!"a match arm for constructor {k}, which does not exist"
        let armCode ←
          withinScope do
              let home ← homeFor scope.width pty (borrowsAt 0 arm);
              let (hc, hd) ← homeDest scope.width pty home
              let bind ← copy scope.width pty payload hd
              let body ← lowerExp (scope.push ⟨pty, home, false⟩) arm dest
              return seqs [hc, bind, body]
        match rest with
        | .nil =>
          return armCode
        | _ =>
          let (tc, test) ← testEq tag k
          let others ← lowerArms scope payloads rest (k + 1) tag payload dest
          return seqs [tc, .ite test armCode others]) :=
  rfl

/-- Unfolding equation for `lowerCases` when both case values and arms are empty. -/
public theorem lowerCases_nil_nil (scope : Scope) (dflt : Flat.Stmt) (op : Flat.Operand)
    (dest : Dest) : lowerCases scope [] .nil dflt op dest = return dflt :=
  rfl

/-- Unfolding equation for `lowerCases` when case values are exhausted before arms. -/
public theorem lowerCases_nil_cons {scope : Scope} {arm : Exp} {rest : ExpList} {dflt : Flat.Stmt}
    {op : Flat.Operand} {dest : Dest} :
    lowerCases scope [] (.cons arm rest) dflt op dest =
      refuse "a switch with different numbers of cases and arms" :=
  rfl

/-- Unfolding equation for `lowerCases` when arms are exhausted before case values. -/
public theorem lowerCases_cons_nil {scope : Scope} {c : Nat} {cs : List Nat} {dflt : Flat.Stmt}
    {op : Flat.Operand} {dest : Dest} :
    lowerCases scope (c :: cs) .nil dflt op dest =
      refuse "a switch with different numbers of cases and arms" :=
  rfl

/-- Unfolding equation for `lowerCases` on a matching head case value and arm. -/
-- readability-allow: binders (equation lemma for 7-argument mutual function lowerCases used by LowerSim* and LowerCtExpr)
public theorem lowerCases_cons_cons {scope : Scope} {c : Nat} {cs : List Nat} {arm : Exp}
    {rest : ExpList} {dflt : Flat.Stmt} {op : Flat.Operand} {dest : Dest} :
    lowerCases scope (c :: cs) (.cons arm rest) dflt op dest =
      (do
        let (tc, test) ← testEq op c;
        let armCode ← lowerExp scope arm dest
        let others ← lowerCases scope cs rest dflt op dest
        return seqs [tc, .ite test armCode others]) :=
  rfl

/-- The homes of a function's parameters and the code that stores, at entry, each parameter
that lives in the data block. Parameters are numbered from the first, whose words start at slot
`firstSlot`. This is data, the result of `lowerParams`. -/
public structure Params where
  /-- the parameters as variables, in parameter order -/
  vars : List Var
  /-- the code that copies parameters into the data block -/
  entry : Flat.Stmt

/-- The homes of the parameters `tys` with classes `classes`, whose words start at slot `slot`;
`count` is the number of parameters after these, used to find each one's de Bruijn index. -/
@[expose]
public def lowerParams (width : Width) (body : Exp) :
    List Ty → List ParamClass → Nat → Nat → M Params
  | [], [], _, _ => return ⟨[], .skip⟩
  | [], _ :: _, _, _ => refuse "a signature with the wrong number of parameter classes"
  | _ :: _, [], _, _ => refuse "a signature with the wrong number of parameter classes"
  | ty :: tys, cls :: clss, slot, count => do
    -- the de Bruijn index of this parameter in the body is the number of parameters after it
    let after := tys.length
    let borrowed := borrowsAt after body
    let (v, entry) ←
      match cls, ty with
      | .none, _ =>
        pure (Var.mk ty .none false, Flat.Stmt.skip)
      | .ref, _ =>
        pure (⟨ty, .slot slot, false⟩, .skip)
      | .slice, _ =>
        pure (⟨ty, .slot slot, false⟩, .skip)
      | .word bytes, .scalar s =>
        if borrowed then
          do
            let off ← allocData width ty
            let t ← freshSlot
            let store ← wordToBytes width.bytes bytes (.slot slot) t 0
            pure (⟨ty, .frame off, false⟩, seqs [.frameAddr t off, store])
        else
          -- a C caller leaves the bytes above a narrow scalar unspecified, so they are cleared, or
          -- set to copies of the sign bit for a signed one
          pure (⟨ty, .slot slot, false⟩, canonOf width s slot)
      | .word bytes, _ =>
        do
          let off ← allocData width ty
          let t ← freshSlot
          pure
              (⟨ty, .frame off, false⟩,
                seqs [.frameAddr t off, ← wordToBytes width.bytes bytes (.slot slot) t 0])
      | .wide, _ =>
        if borrowed then
          do
            let off ← allocData width ty
            let t ← freshSlot
            let s1 ← wordToBytes width.bytes width.bytes (.slot slot) t 0
            let s2 ← wordToBytes width.bytes width.bytes (.slot (slot + 1)) t width.bytes
            pure (⟨ty, .frame off, false⟩, seqs [.frameAddr t off, s1, s2])
        else
          pure (⟨ty, .slot slot, false⟩, .skip)
    let rest ← lowerParams width body tys clss (slot + cls.wordCount) count
    return ⟨v :: rest.vars, .seq entry rest.entry⟩

/-- The calls of Millipede functions a term makes, with their signatures. -/
@[expose]
public def callSites : Exp → List (String × Sig)
  | .call (.fn sym) sig _ => [(sym, sig)]
  | .letIn _ a b | .seq a b | .ite _ a b => callSites a ++ callSites b
  | .assign _ rhs => callSites rhs
  | .loop _ _ _ _ body => callSites body
  | .matchEnum _ arms => armSites arms
  | .switch _ _ arms dflt => armSites arms ++ callSites dflt
  | _ => []
where
  /-- The calls the arms of a `match` make. -/
  armSites : ExpList → List (String × Sig)
    | .nil => []
    | .cons arm rest => callSites arm ++ armSites rest

/-- The calls of C functions a term makes, with their symbols and signatures. -/
@[expose]
public def externSites : Exp → List (String × Sig)
  | .call (.externC sym) sig _ => [(sym, sig)]
  | .letIn _ a b | .seq a b | .ite _ a b => externSites a ++ externSites b
  | .assign _ rhs => externSites rhs
  | .loop _ _ _ _ body => externSites body
  | .matchEnum _ arms => armSites arms
  | .switch _ _ arms dflt => armSites arms ++ externSites dflt
  | _ => []
where
  /-- The calls of C functions the arms of a `match` make. -/
  armSites : ExpList → List (String × Sig)
    | .nil => []
    | .cons arm rest => externSites arm ++ armSites rest

/-- The symbols a term calls, as functions or as C functions, at a signature whose result goes
through a hidden pointer. -/
@[expose]
public def hiddenCalls (width : Width) (body : Exp) : List String :=
  ((callSites body ++ externSites body).filter fun site => Convention.hiddenOf width site.2).map
    (·.1)

/-- Lower one function. The parameter words arrive in slots from 0, the hidden result pointer
first when there is one. The function's `work` is the iterations of all its word loops, which
bounds those of the loops one node runs. -/
@[expose]
public def lowerFn (width : Width) (f : Core.Fn) : Except String Flat.Fn := do
  let conv ←
    match Convention.ofSig width f.sig with
    | .ok c =>
      pure c
    | .error e =>
      throw s!"function {f.name}: {e}"
  let hidden : Nat :=
    match conv.result with
    | .hidden _ => 1
    | _ => 0
  let run : M Flat.Stmt := do
    let params ← lowerParams width f.body f.sig.params conv.params hidden f.sig.params.length
    let scope : Scope :=
      { width, vars := params.vars.reverse, inLoop := false, resultTy := f.sig.result,
        result := conv.result, hiddenSlot := 0 }
    let (dc, dest, src) ← tempFor width f.sig.result
    -- the result's slots are written first, so no path reads a slot before writing it
    let init : Flat.Stmt :=
      match dest with
      | .slot n => .mov n (.imm 0)
      | .pair n => .seq (.mov n (.imm 0)) (.mov (n + 1) (.imm 0))
      | _ => .skip
    let body ← lowerExp scope f.body dest
    let ret ← emitReturn scope src
    return seqs [params.entry, dc, init, body, ret]
  match run.run { nextSlot := conv.argWords } with
  | .error e =>
    throw s!"function {f.name}: {e}"
  | .ok (body, alloc) =>
    return { name := f.name, params := conv.argWords, results := conv.resultWords,
             slots := alloc.nextSlot, dataBytes := Layout.roundUp alloc.dataMax alloc.dataAlign,
             dataAlign := alloc.dataAlign, body, work := alloc.work,
             hiddenResult := Convention.hiddenOf width f.sig,
             hiddenCalls := hiddenCalls width f.body }

/-- The symbols a Flat statement calls. -/
public def stmtCallees : Flat.Stmt → List String
  | .call sym _ _ _ => [sym]
  | .seq a b | .ite _ a b => stmtCallees a ++ stmtCallees b
  | .block body | .loop body => stmtCallees body
  | _ => []

/-- Lower a module: each function on its own, and the symbols the functions call that the
module does not define as its externs. -/
@[expose]
public def lower (width : Width) (m : Core.Module) : Except String Flat.Module := do
  let fns ← m.fns.mapM (lowerFn width)
  let defined := fns.map (·.name)
  let called := (fns.flatMap fun f => stmtCallees f.body).eraseDups
  return { name := m.name, fns, externs := called.filter (fun s => !defined.contains s) }

end Millipede.Lower
