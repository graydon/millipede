module

public import Millipede.Core.Value
public import Millipede.Core.World

/-!
# The meaning of Core terms

The meaning of a Core term is what it computes from a store of local variables, an environment
that gives each called function a meaning, an oracle that answers extern calls and a world that
records them. `Exp.eval` gives it by structural recursion over the term, with one arm per
constructor, so the kernel unfolds it and `decide` and `rfl` evaluate small programs.

Evaluation ends in an outcome or in `none`, which means that the term is stuck. A term is stuck
exactly when an obligation fails, such as an index out of range, a plain addition that does not
fit, a division by zero, a loop that would run more times than its static bound, or a call whose
callee's meaning is undefined for its arguments. A term is also stuck when it is ill-formed, for
example when it names a variable that does not exist, which the checks rule out.

An outcome is a signal and the state after the term. The signal says whether the term finished
normally with a value, left the innermost loop with `break`, ended an iteration with `continue`,
or left the function with `return`.

A call passes values. For a reference parameter it passes the value at the place the reference
names, and for a slice parameter the array of the slice's elements. The callee's meaning returns
its result and the final values of its exclusive reference and slice parameters, which the call
writes back to the places the caller's references name. `Fn.meaning` gives a whole function this
form, which is how DESIGN.md has a `&mut` parameter become an extra result.

An extern call, to a C function or a system call, passes its scalar arguments as words. A byte
slice passes its length as a word, and a shared byte slice also passes its bytes as the bytes
the call reads. The pointers of slices are not part of the event, because a source program has
no addresses. The answer's bytes are written in order over the exclusive byte slices, each
taking at most its length, and the answer's word becomes the result, taken modulo the size of
the result type.
-/

@[expose] public section

namespace Millipede.Core

/-- What a call of a function gives back. This is data. -/
structure CallResult where
  /-- the value the function returns -/
  result : Val
  /-- the final values of the exclusive reference and slice parameters, in parameter order; a
  slice's final value is the array of its elements -/
  finals : List Val
  /-- the world after the call -/
  world : World
  deriving Repr, DecidableEq

/-- The meaning of a function: from the argument values and the world before the call to what
the call gives back, or `none` when the call is stuck. -/
abbrev FnMeaning := List Val → World → Option CallResult

/-- An environment gives each function symbol a meaning. -/
abbrev Env := String → FnMeaning

/-- What evaluation is relative to. This is data, fixed for a whole run. -/
structure Ctx where
  /-- the width of a word on the target -/
  width : Width
  /-- the meaning of every function a term may call -/
  env : Env
  /-- the oracle that answers extern calls -/
  oracle : Oracle

/-- The state of a run of a function body. This is data. -/
structure State where
  /-- the values of the store's cells, innermost first, so that de Bruijn variable `i` is cell
  `i` and the oldest cell is at level 0 -/
  cells : List Val
  /-- the events of the run so far -/
  world : World
  /-- the number of term nodes evaluated so far, which the cost bound counts -/
  steps : Nat
  deriving Repr

/-- How a term finished. -/
inductive Signal where
  /-- normally, with its value -/
  | normal (v : Val)
  /-- with `break` -/
  | brk
  /-- with `continue` -/
  | cont
  /-- with `return` and the returned value -/
  | ret (v : Val)
  deriving Repr, DecidableEq

/-- The outcome of evaluating a term: how it finished and the state after it. -/
structure Outcome where
  /-- how the term finished -/
  signal : Signal
  /-- the state after the term -/
  state : State
  deriving Repr

namespace State

/-- The state with one more evaluated node. -/
def tick (st : State) : State := { st with steps := st.steps + 1 }

/-- The state with a new innermost cell. -/
def push (st : State) (v : Val) : State := { st with cells := v :: st.cells }

/-- The state without its innermost cell. -/
def pop (st : State) : State := { st with cells := st.cells.tail }

/-- The value of the cell at a level, counted from the oldest. -/
def cellAt (st : State) (level : Nat) : Option Val :=
  if level < st.cells.length then st.cells[st.cells.length - 1 - level]? else none

/-- The value at a path. -/
def get (st : State) (path : Path) : Option Val :=
  match st.cellAt path.root with
  | some cell => cell.get path.sel
  | none => none

/-- The state with the value at a path replaced. -/
def set (st : State) (path : Path) (v : Val) : Option State :=
  match st.cellAt path.root with
  | some cell =>
    match cell.set path.sel v with
    | some cell' => some { st with cells := st.cells.set (st.cells.length - 1 - path.root) cell' }
    | none => none
  | none => none

end State

/-- The outcome without the innermost cell of its state, which ends the scope of a binding. -/
def Outcome.pop (out : Outcome) : Outcome := { out with state := out.state.pop }

/-! ## Scalars -/

/-- Whether a scalar type has the arithmetic `+ - * / %`: every type but `Bool`. -/
def Scalar.hasArith : Scalar → Bool
  | .bool => false
  | _ => true

/-- Whether a scalar type has the wrapping arithmetic and the shifts: the words and bytes, whose
width does not depend on the target. -/
def Scalar.hasWrap : Scalar → Bool
  | .u64 | .u8 => true
  | .bool | .usize => false

/-- Whether a scalar type has the bitwise operations: every type but `usize`. -/
def Scalar.hasBits : Scalar → Bool
  | .usize => false
  | _ => true

/-- A scalar value of type `ty` when the test `ok` passes, and `none` otherwise. -/
def Scalar.result (ty : Scalar) (ok : Bool) (value : Nat) : Option Val :=
  if ok then some (.scalar ty value) else none

/-- A binary operation on the numbers of two scalars of type `ty`, or `none` when its obligation
fails or the type does not have it. -/
def BinOp.apply (width : Width) (op : BinOp) (ty : Scalar) (a b : Nat) : Option Val :=
  let size := ty.size width
  match op with
  | .add => ty.result (ty.hasArith && decide (a + b < size)) (a + b)
  | .sub => ty.result (ty.hasArith && decide (b ≤ a)) (a - b)
  | .mul => ty.result (ty.hasArith && decide (a * b < size)) (a * b)
  | .div => ty.result (ty.hasArith && b != 0) (a / b)
  | .mod => ty.result (ty.hasArith && b != 0) (a % b)
  | .addW => ty.result ty.hasWrap ((a + b) % size)
  | .subW => ty.result ty.hasWrap ((a + size - b) % size)
  | .mulW => ty.result ty.hasWrap ((a * b) % size)
  | .band => ty.result ty.hasBits (a &&& b)
  | .bor => ty.result ty.hasBits (a ||| b)
  | .bxor => ty.result ty.hasBits (a ^^^ b)
  | .shl => ty.result (ty.hasWrap && decide (b < ty.shiftBits)) ((a <<< b) % size)
  | .shr => ty.result (ty.hasWrap && decide (b < ty.shiftBits)) (a >>> b)
  | .eq => some (.bool (a == b))
  | .ne => some (.bool (a != b))
  | .lt => some (.bool (decide (a < b)))
  | .le => some (.bool (decide (a ≤ b)))

/-- A checked operation, whose value is `ok r` when the result `r` fits and `err ()` when it
does not. -/
def CheckedOp.apply (width : Width) (op : CheckedOp) (ty : Scalar) (a b : Nat) : Option Val :=
  let size := ty.size width
  if ty.hasArith then
    match op with
    | .add => some (if a + b < size then .ok (.scalar ty (a + b)) else .err .unit)
    | .sub => some (if b ≤ a then .ok (.scalar ty (a - b)) else .err .unit)
    | .mul => some (if a * b < size then .ok (.scalar ty (a * b)) else .err .unit)
  else none

/-- A unary operation on the number of a scalar of type `ty`, or `none` when its obligation fails
or the type does not have it. -/
def UnOp.apply (width : Width) (op : UnOp) (ty : Scalar) (a : Nat) : Option Val :=
  match op with
  | .not =>
    match ty with
    | .u64 | .u8 => some (.scalar ty (ty.size width - 1 - a))
    | .bool => some (.scalar .bool (1 - a))
    | .usize => none
  | .toU64 => some (.u64 a)
  | .toU8 => if a < 256 then some (.u8 a) else none
  | .toU8W => some (.u8 (a % 256))
  | .toUsize => if a ≤ width.max then some (.usize a) else none

/-! ## Atoms and places -/

/-- The value of an atom in a store, or `none` for a variable that does not exist or a literal
that does not fit its type. -/
def Atom.eval (width : Width) (cells : List Val) : Atom → Option Val
  | .var idx => cells[idx]?
  | .lit ty value => if value < ty.size width then some (.scalar ty value) else none
  | .unit => some .unit

/-- The number of an atom that is a scalar of type `ty`. -/
def Atom.evalScalar (width : Width) (cells : List Val) (ty : Scalar) (a : Atom) : Option Nat :=
  match a.eval width cells with
  | some (.scalar ty' n) => if ty' = ty then some n else none
  | _ => none

/-- The number of an atom that is a scalar of any type. -/
def Atom.evalNat (width : Width) (cells : List Val) (a : Atom) : Option Nat :=
  match a.eval width cells with
  | some (.scalar _ n) => some n
  | _ => none

/-- The path of a place in a state, or `none` when an index is out of range, a dereferenced
value is not a reference, or a variable does not exist. An index is a `usize`, and indexing a
slice selects an element of the array it views. -/
def Place.resolve (width : Width) (st : State) : Place → Option Path
  | .var idx => if idx < st.cells.length then some ⟨st.cells.length - 1 - idx, []⟩ else none
  | .field base k =>
    match base.resolve width st with
    | some path => some { path with sel := path.sel ++ [k] }
    | none => none
  | .index base a =>
    match base.resolve width st, a.evalScalar width st.cells .usize with
    | some path, some i =>
      match st.get path with
      | some (.agg elems) => if i < elems.length then some { path with sel := path.sel ++ [i] }
        else none
      | some (.slice array start len) =>
        if i < len then some { array with sel := array.sel ++ [start + i] } else none
      | _ => none
    | _, _ => none
  | .deref base =>
    match base.resolve width st with
    | some path =>
      match st.get path with
      | some (.ref target) => some target
      | _ => none
    | none => none

/-- Whether neither of two paths is a prefix of the other, so the places they name do not
overlap. -/
def Path.disjoint (p q : Path) : Bool :=
  p.root != q.root || !(p.sel.isPrefixOf q.sel || q.sel.isPrefixOf p.sel)

/-! ## Calls -/

/-- Whether a parameter type is passed by reference: a reference or a slice. -/
def Ty.isByRef : Ty → Bool
  | .ref _ _ | .slice _ _ => true
  | _ => false

/-- Whether a parameter type is an exclusive reference or slice, whose final value the callee
gives back. -/
def Ty.isExclusive : Ty → Bool
  | .ref exclusive _ | .slice exclusive _ => exclusive
  | _ => false

/-- The value a call passes for one argument: the value at the place a reference names, the
array of a slice's elements, and any other value as it is. -/
def State.passArg (st : State) (ty : Ty) (v : Val) : Option Val :=
  match ty.isByRef, v with
  | true, .ref path => st.get path
  | true, .slice array start len =>
    match st.get array with
    | some (.agg elems) => some (.agg ((elems.drop start).take len))
    | _ => none
  | true, _ => none
  | false, v => some v

/-- The values a call passes for its arguments. -/
def State.passArgs (st : State) : List Ty → List Val → Option (List Val)
  | [], [] => some []
  | ty :: tys, v :: vs =>
    match st.passArg ty v, st.passArgs tys vs with
    | some here, some later => some (here :: later)
    | _, _ => none
  | [], _ :: _ | _ :: _, [] => none

/-- Write the final value of an exclusive reference or slice argument back to the place it
names. A slice's final value must be an array of the slice's length. -/
def State.writeArg (st : State) (v final : Val) : Option State :=
  match v, final with
  | .ref path, final => st.set path final
  | .slice array start len, .agg new =>
    match st.get array with
    | some (.agg elems) =>
      if new.length = len then st.set array (.agg (elems.take start ++ new ++ elems.drop (start + len)))
      else none
    | _ => none
  | _, _ => none

/-- Write back the final values of a call's exclusive reference and slice arguments, given the
parameter types, the argument values and the final values in parameter order. -/
def State.writeBack (st : State) : List Ty → List Val → List Val → Option State
  | [], [], [] => some st
  | [], [], _ :: _ => none
  | ty :: tys, v :: vs, finals =>
    if ty.isExclusive then
      match finals with
      | final :: rest =>
        match st.writeArg v final with
        | some st' => st'.writeBack tys vs rest
        | none => none
      | [] => none
    else st.writeBack tys vs finals
  | [], _ :: _, _ | _ :: _, [], _ => none

/-- The words and bytes of an extern call's arguments, given the parameter types and the passed
values. This is data. -/
structure ExternArgs where
  /-- the argument words -/
  words : List Nat
  /-- the bytes of the shared byte slices, in order -/
  bytesIn : List UInt8
  deriving Repr

/-- The bytes of an array of bytes. -/
def Val.bytes? : Val → Option (List UInt8)
  | .agg elems =>
    elems.mapM fun elem =>
      match elem with
      | .scalar .u8 n => some (UInt8.ofNat n)
      | _ => none
  | _ => none

/-- The words and bytes of an extern call's arguments. A scalar is a word, a byte slice gives
its length as a word, and a shared byte slice also gives its bytes. Any other parameter makes
the call stuck. -/
def externArgs : List Ty → List Val → Option ExternArgs
  | [], [] => some ⟨[], []⟩
  | ty :: tys, v :: vs =>
    match ty, v, externArgs tys vs with
    | .scalar _, .scalar _ n, some later => some { later with words := n :: later.words }
    | .slice exclusive (.scalar .u8), .agg elems, some later =>
      if exclusive then some { later with words := elems.length :: later.words }
      else
        match Val.bytes? (.agg elems) with
        | some bytes => some ⟨elems.length :: later.words, bytes ++ later.bytesIn⟩
        | none => none
    | _, _, _ => none
  | [], _ :: _ | _ :: _, [] => none

/-- The final values of an extern call's exclusive byte slices: the bytes the call wrote are
laid over the slices in order, each taking at most its length. -/
def externFinals : List Ty → List Val → List UInt8 → List Val
  | [], _, _ => []
  | ty :: tys, v :: vs, out =>
    match ty.isExclusive, v with
    | true, .agg elems =>
      let written := (out.take elems.length).map fun b => Val.u8 b.toNat
      .agg (written ++ elems.drop written.length) :: externFinals tys vs (out.drop elems.length)
    | _, _ => externFinals tys vs out
  | _ :: _, [], _ => []

/-- The value of an extern call's result word for a result type: a scalar taken modulo the size
of its type, or unit. -/
def externResult (width : Width) (ty : Ty) (word : Nat) : Option Val :=
  match ty with
  | .unit => some .unit
  | .scalar s => some (.scalar s (word % s.size width))
  | _ => none

/-- An extern call made against the oracle, given the passed values. -/
def Ctx.callExtern (ctx : Ctx) (name : ExternName) (sig : Sig) (passed : List Val)
    (world : World) : Option CallResult :=
  match externArgs sig.params passed with
  | some args =>
    let out := World.callExtern ctx.oracle world ⟨name, args.words, args.bytesIn⟩
    match externResult ctx.width sig.result out.answer.result with
    | some result =>
      some { result, finals := externFinals sig.params passed out.answer.bytesOut, world := out.world }
    | none => none
  | none => none

/-- A call of a callee with the passed values: a Millipede function by its meaning in the
environment, and an extern against the oracle. -/
def Ctx.call (ctx : Ctx) (callee : Callee) (sig : Sig) (passed : List Val) (world : World) :
    Option CallResult :=
  match callee with
  | .fn sym => ctx.env sym passed world
  | .externC sym => ctx.callExtern (.cfn sym) sig passed world
  | .syscall number => ctx.callExtern (.syscall number) sig passed world

/-! ## Terms -/

/-- Run `count` iterations of a loop body from counter value `counter`. The body is given as a
function of the counter's value and the state. An iteration that finishes normally or with
`continue` goes on to the next, `break` leaves the loop with the value `()`, and `return` leaves
it with its value. -/
def Exp.iterate (body : Nat → State → Option Outcome) : Nat → Nat → State → Option Outcome
  | 0, _, st => some ⟨.normal .unit, st⟩
  | count + 1, counter, st =>
    match body counter st with
    | some ⟨.normal _, st'⟩ => Exp.iterate body count (counter + 1) st'
    | some ⟨.cont, st'⟩ => Exp.iterate body count (counter + 1) st'
    | some ⟨.brk, st'⟩ => some ⟨.normal .unit, st'⟩
    | some ⟨.ret v, st'⟩ => some ⟨.ret v, st'⟩
    | none => none

/-- The index of the first case equal to a number. -/
def firstCase (cases : List Nat) (n : Nat) : Option Nat :=
  match cases with
  | [] => none
  | c :: rest => if c = n then some 0 else (firstCase rest n).map (· + 1)

/-- The outcome of a term that finishes normally with a value. -/
def Outcome.value (v : Val) (st : State) : Outcome := ⟨.normal v, st⟩

mutual
/-- The meaning of a term in a state, or `none` when it is stuck. Every node counts one step. -/
def Exp.eval (ctx : Ctx) : Exp → State → Option Outcome
  | .atom a, st =>
    (a.eval ctx.width st.cells).map fun v => .value v st.tick
  | .bin op ty lhs rhs, st =>
    match lhs.evalScalar ctx.width st.cells ty, rhs.evalScalar ctx.width st.cells ty with
    | some a, some b => (op.apply ctx.width ty a b).map fun v => .value v st.tick
    | _, _ => none
  | .checked op ty lhs rhs, st =>
    match lhs.evalScalar ctx.width st.cells ty, rhs.evalScalar ctx.width st.cells ty with
    | some a, some b => (op.apply ctx.width ty a b).map fun v => .value v st.tick
    | _, _ => none
  | .un op ty arg, st =>
    match arg.evalScalar ctx.width st.cells ty with
    | some a => (op.apply ctx.width ty a).map fun v => .value v st.tick
    | none => none
  | .read p, st =>
    match p.resolve ctx.width st with
    | some path => (st.get path).map fun v => .value v st.tick
    | none => none
  | .borrow _ p, st =>
    (p.resolve ctx.width st).map fun path => .value (.ref path) st.tick
  | .borrow2 p q, st =>
    match p.resolve ctx.width st, q.resolve ctx.width st with
    | some pp, some qp =>
      if pp.disjoint qp then some (.value (.agg [.ref pp, .ref qp]) st.tick) else none
    | _, _ => none
  | .slice _ p lo hi, st =>
    match p.resolve ctx.width st, lo.evalScalar ctx.width st.cells .usize,
        hi.evalScalar ctx.width st.cells .usize with
    | some path, some l, some h =>
      match st.get path with
      | some (.agg elems) =>
        if l ≤ h ∧ h ≤ elems.length then some (.value (.slice path l (h - l)) st.tick) else none
      | some (.slice array start len) =>
        if l ≤ h ∧ h ≤ len then some (.value (.slice array (start + l) (h - l)) st.tick)
        else none
      | _ => none
    | _, _, _ => none
  | .len p, st =>
    match p.resolve ctx.width st with
    | some path =>
      match st.get path with
      | some (.slice _ _ len) => some (.value (.usize len) st.tick)
      | some (.agg elems) => some (.value (.usize elems.length) st.tick)
      | _ => none
    | none => none
  | .mk _ args, st =>
    (args.mapM (Atom.eval ctx.width st.cells)).map fun vs => .value (.agg vs) st.tick
  | .ctor _ tag payload, st =>
    (payload.eval ctx.width st.cells).map fun v => .value (.enum tag v) st.tick
  | .call callee sig args, st =>
    match args.mapM (Atom.eval ctx.width st.cells) with
    | some vals =>
      match st.passArgs sig.params vals with
      | some passed =>
        match ctx.call callee sig passed st.world with
        | some r =>
          (st.writeBack sig.params vals r.finals).map fun st' =>
            .value r.result { st' with world := r.world, steps := st.steps + 1 }
        | none => none
      | none => none
    | none => none
  | .letIn _ bound body, st =>
    match bound.eval ctx st.tick with
    | some ⟨.normal v, st'⟩ => (body.eval ctx (st'.push v)).map Outcome.pop
    | some ⟨signal, st'⟩ => some ⟨signal, st'⟩
    | none => none
  | .assign p rhs, st =>
    match rhs.eval ctx st.tick with
    | some ⟨.normal v, st'⟩ =>
      match p.resolve ctx.width st' with
      | some path => (st'.set path v).map fun st'' => .value .unit st''
      | none => none
    | some ⟨signal, st'⟩ => some ⟨signal, st'⟩
    | none => none
  | .seq first second, st =>
    match first.eval ctx st.tick with
    | some ⟨.normal _, st'⟩ => second.eval ctx st'
    | some ⟨signal, st'⟩ => some ⟨signal, st'⟩
    | none => none
  | .ite cond thenBranch elseBranch, st =>
    match cond.evalScalar ctx.width st.cells .bool with
    | some 1 => thenBranch.eval ctx st.tick
    | some 0 => elseBranch.eval ctx st.tick
    | _ => none
  | .matchEnum scrut arms, st =>
    match scrut.resolve ctx.width st with
    | some path =>
      match st.get path with
      | some (.enum tag payload) => (arms.evalArm ctx tag (st.tick.push payload)).map Outcome.pop
      | _ => none
    | none => none
  | .switch scrut cases arms dflt, st =>
    match scrut.evalNat ctx.width st.cells with
    | some n =>
      match firstCase cases n with
      | some k => arms.evalArm ctx k st.tick
      | none => dflt.eval ctx st.tick
    | none => none
  | .loop ty lo hi limit body, st =>
    match lo.evalScalar ctx.width st.cells ty, hi.evalScalar ctx.width st.cells ty with
    | some l, some h =>
      if h - l ≤ limit then
        Exp.iterate (fun i s => (body.eval ctx (s.push (.scalar ty i))).map Outcome.pop)
          (h - l) l st.tick
      else none
    | _, _ => none
  | .brk, st => some ⟨.brk, st.tick⟩
  | .cont, st => some ⟨.cont, st.tick⟩
  | .ret a, st => (a.eval ctx.width st.cells).map fun v => ⟨.ret v, st.tick⟩
/-- The meaning of arm `k` of a list of arms, or `none` when there is no such arm. -/
def ExpList.evalArm (ctx : Ctx) : ExpList → Nat → State → Option Outcome
  | .nil, _, _ => none
  | .cons arm rest, k, st =>
    match k with
    | 0 => arm.eval ctx st
    | k + 1 => rest.evalArm ctx k st
end

/-! ## Functions -/

/-- The cells a function's body starts with, as two lists in parameter order. This is data. -/
structure EntryCells where
  /-- the parameters' values; a reference parameter holds a reference to its target cell and a
  slice parameter a slice of all of its target cell -/
  params : List Val
  /-- the values of the reference and slice parameters, which are kept in cells below the
  parameters so that the parameters can refer to them -/
  targets : List Val
  deriving Repr

/-- Lay out the arguments of a call as the callee's entry cells, numbering the target cells from
level `next`. -/
def entryCells : List Ty → List Val → Nat → Option EntryCells
  | [], [], _ => some ⟨[], []⟩
  | ty :: tys, v :: vs, next =>
    match ty, v with
    | .ref _ _, v => (entryCells tys vs (next + 1)).map fun later =>
        ⟨.ref ⟨next, []⟩ :: later.params, v :: later.targets⟩
    | .slice _ _, .agg elems => (entryCells tys vs (next + 1)).map fun later =>
        ⟨.slice ⟨next, []⟩ 0 elems.length :: later.params, .agg elems :: later.targets⟩
    | .slice _ _, _ => none
    | _, v => (entryCells tys vs next).map fun later => ⟨v :: later.params, later.targets⟩
  | [], _ :: _, _ | _ :: _, [], _ => none

/-- The final values of the exclusive reference and slice parameters, read from their target
cells, the first at level `next`. -/
def finalValues (st : State) : List Ty → Nat → Option (List Val)
  | [], _ => some []
  | ty :: tys, next =>
    if ty.isByRef then
      if ty.isExclusive then
        match st.cellAt next, finalValues st tys (next + 1) with
        | some v, some later => some (v :: later)
        | _, _ => none
      else finalValues st tys (next + 1)
    else finalValues st tys next

/-- The value a function's body gives as its result: the value it finishes with normally or
returns. A body that ends with `break` or `continue` outside a loop is stuck. -/
def Signal.result : Signal → Option Val
  | .normal v => some v
  | .ret v => some v
  | .brk | .cont => none

/-- The meaning of a function: run its body on cells that hold the arguments, then give back the
result and the final values of the exclusive reference and slice parameters. -/
def Fn.meaning (ctx : Ctx) (f : Fn) : FnMeaning := fun args world =>
  match entryCells f.sig.params args 0 with
  | some entry =>
    let start : State :=
      { cells := entry.params.reverse ++ entry.targets.reverse, world, steps := 0 }
    match f.body.eval ctx start with
    | some out =>
      match out.signal.result, finalValues out.state f.sig.params 0 with
      | some result, some finals => some { result, finals, world := out.state.world }
      | _, _ => none
    | none => none
  | none => none

end Millipede.Core
