module

public import Millipede.Compile.Check

/-!
# Linearity and borrowing

Two checks run over every function after its types are checked, and each refuses a function
with a message that names the variable or the construct at fault.

The linearity check makes sure that each value of a linear type is used exactly once on every
path. Reading, passing, returning or matching on a linear variable moves it, and any later use is
refused. When a linear variable's scope ends, at the end of its `let` or arm or at a `return`,
`break` or `continue` that leaves it, it must have been moved. A loop may not move a linear
variable bound outside it, both branches of an `if` or `match` must move the same variables, and
assigning to a moved linear variable gives it a value again, as in `x := f x`.

The borrow checker makes sure that a reference never sees a place change behind it. It records,
for each variable that holds a reference, the places it borrows, each a root variable and a path
of fields, indices and dereferences. A reference made from another one, by a copy, a read out of
a double borrow's pair, a borrow through it or a slice of a slice, borrows every place the other
one borrows. A borrow is live while its reference variable is used later in the function. While
an exclusive borrow is live, no other access may reach a place that overlaps the borrowed one or
read a variable that indexes it, and while a shared borrow is live, no write may; passing or
copying an exclusive reference counts as a write, and one call may not be passed one exclusive
reference twice. Two places overlap when one path is a prefix of the other up to indices, which
may be equal, so two fields never overlap and two elements may. A double borrow carries the
obligation that its two places differ, so it is not refused here.

The value of a `let` or a `match` arm may be a reference, as in `let r := if c then &x else &y`.
The checker follows the places it borrows through every branch and refuses one that borrows a
variable its own `let` or arm binds (`escape`), and an assignment whose right side may change a
variable that indexes the assigned place (`indexKept`).
-/

namespace Millipede.Borrow

open Millipede.Core
open Millipede.Check (Binder placeTy placeRoot)

/-- The de Bruijn level of the variable with index `idx`, counted from the outermost variable,
which does not change as more variables are bound. -/
@[expose]
public def level (ctx : Check.Ctx) (idx : Nat) : Nat :=
  ctx.vars.length - 1 - idx

/-! ## Linearity -/

/-- The type of the variable at a level, if it is in scope. -/
@[expose]
public def typeAt (ctx : Check.Ctx) (lvl : Nat) : Option Ty :=
  (ctx.vars[ctx.vars.length - 1 - lvl]?).map (·.ty)

/-- Whether the variable at a level has a linear type. -/
@[expose]
public def linearAt (ctx : Check.Ctx) (lvl : Nat) : Bool :=
  ((typeAt ctx lvl).map Ty.isLinear).getD false

/-- The variables used up on the path so far, by level, which is data: those moved, those taken
apart by reading their fields, and the linear fields read out of those, by level and position. -/
public structure Moved where
  /-- the variables moved or taken apart -/
  vars : List Nat := []
  /-- the variables taken apart -/
  opened : List Nat := []
  /-- the linear fields read out of variables taken apart -/
  taken : List (Nat × Nat) := []
  /-- the place a `replace` read, which the assignment that follows it may write -/
  hole : Option Place := none

/-- `m` without the variable at level `lvl`, whose scope has ended or which holds a value again. -/
@[expose]
public def Moved.drop (m : Moved) (lvl : Nat) : Moved :=
  { m with
    vars := m.vars.filter (· != lvl), opened := m.opened.filter (· != lvl),
    taken := m.taken.filter (·.1 != lvl) }

/-- Whether the variable at level `lvl` holds no linear value left to use: it is not linear, or it
was moved, or it was taken apart and each of its linear fields read. -/
@[expose]
public def Moved.used (ctx : Check.Ctx) (m : Moved) (lvl : Nat) : Bool :=
  !linearAt ctx lvl ||
    m.vars.contains lvl &&
      (!m.opened.contains lvl ||
        match typeAt ctx lvl with
        | some (.struct fields _) =>
          fields.toList.zipIdx.all fun (t, k) => !t.isLinear || m.taken.contains (lvl, k)
        | _ => true)

/-- Refuse a use of a moved variable. -/
@[expose]
public def notMoved (ctx : Check.Ctx) (moved : Moved) (idx : Nat) : Except String Unit :=
  if moved.vars.contains (level ctx idx) then .error s!"variable {idx} is used after it was moved"
  else .ok ()

/-- Refuse moving the variable at level `lvl`, with index `idx`, inside a loop that it is bound
outside of. `loopBase` is the level of the innermost loop's counter. -/
@[expose]
public def notOuter (loopBase : Option Nat) (lvl idx : Nat) : Except String Unit :=
  match loopBase with
  | some base =>
    if lvl < base then .error s!"variable {idx} is linear, bound outside a loop and moved inside it"
    else .ok ()
  | none => .ok ()

/-- Move the variable with index `idx` when its type is linear, and refuse a use of a moved
variable. -/
@[expose]
public def moveVar (ctx : Check.Ctx) (loopBase : Option Nat) (moved : Moved) (idx : Nat) :
    Except String Moved := do
  notMoved ctx moved idx
  let lvl := level ctx idx
  if linearAt ctx lvl then
    notOuter loopBase lvl idx
    return { moved with vars := lvl :: moved.vars }
  else
    return moved

/-- Move the variable of an atom. -/
@[expose]
public def moveAtom (ctx : Check.Ctx) (loopBase : Option Nat) (moved : Moved) :
    Atom → Except String Moved
  | .var idx => moveVar ctx loopBase moved idx
  | _ => .ok moved

/-- Move the variables of a list of atoms in order. -/
@[expose]
public def moveAtoms (ctx : Check.Ctx) (loopBase : Option Nat) :
    Moved → List Atom → Except String Moved
  | moved, [] => .ok moved
  | moved, a :: as => do
    moveAtoms ctx loopBase (← moveAtom ctx loopBase moved a) as

/-- Read field `k`, of type `ty`, of the variable with index `idx`, which takes the variable
apart: the variable is used up, and a linear field may be read once. -/
@[expose]
public def takeField (ctx : Check.Ctx) (loopBase : Option Nat) (moved : Moved) (idx k : Nat)
    (ty : Ty) : Except String Moved := do
  let lvl := level ctx idx
  unless moved.opened.contains lvl do
    notMoved ctx moved idx
  if ty.isLinear && moved.taken.contains (lvl, k) then
    throw s!"field {k} of variable {idx} is read twice"
  notOuter loopBase lvl idx
  return { moved with
      vars := lvl :: moved.vars, opened := lvl :: moved.opened,
      taken := if ty.isLinear then (lvl, k) :: moved.taken else moved.taken }

/-- Read a place: a linear value is moved, which only a whole variable may be, a field of a
variable of a linear structure declared linear, or a linear field, takes the variable apart, and
any other read needs its root not to have been moved. -/
@[expose]
public def readPlace (ctx : Check.Ctx) (loopBase : Option Nat) (moved : Moved) (p : Place) :
    Except String Moved := do
  let ty ← placeTy ctx p
  if let .field (.var idx) k := p then
    if let some (.struct fields linear) := typeAt ctx (level ctx idx) then
      if
          (Ty.struct fields linear).isLinear &&
            (linear || ty.isLinear || moved.opened.contains (level ctx idx)) then
        return ← takeField ctx loopBase moved idx k ty
  if ty.isLinear then
    match p with
    | .var idx =>
      moveVar ctx loopBase moved idx
    | _ =>
      throw "a linear value cannot be moved out of a part of a variable or a reference"
  else
    notMoved ctx moved (placeRoot p)
    return moved

/-- Refuse when a linear variable at one of the levels from `lowest` up has not been used. -/
@[expose]
public def allMovedFrom (ctx : Check.Ctx) (lowest : Nat) (moved : Moved) (what : String) :
    Except String Unit := do
  for lvl in List.range ctx.vars.length do
    if lowest ≤ lvl && !moved.used ctx lvl then
      throw s!"the linear variable {ctx.vars.length - 1 - lvl} is not used before {what}"

/-- The moved variables after both branches, which must agree when both finish normally. -/
@[expose]
public def joinMoved (a b : Option Moved) : Except String (Option Moved) :=
  match a, b with
  | none, m | m, none => .ok m
  | some x, some y =>
    if
        x.vars.all y.vars.contains && y.vars.all x.vars.contains &&
          x.opened.all y.opened.contains &&
          y.opened.all x.opened.contains &&
          x.taken.all y.taken.contains &&
          y.taken.all x.taken.contains then
      .ok (some x)
    else .error "a linear variable is moved on one branch and not on the other"

/-- End the scope of the innermost variable: it must have been used if it is linear, and its
level is forgotten. -/
@[expose]
public def endScope (ctx : Check.Ctx) (moved : Option Moved) : Except String (Option Moved) :=
  match moved with
  | none => .ok none
  | some m =>
    let lvl := ctx.vars.length - 1
    if !m.used ctx lvl then .error "a linear variable is not used before the end of its scope"
    else .ok (some (m.drop lvl))

/-- A place under one more binder. -/
@[expose]
public def liftPlace : Place → Place
  | .var idx => .var (idx + 1)
  | .field base k => .field (liftPlace base) k
  | .index base a =>
    .index (liftPlace base)
      (match a with
      | .var i => .var (i + 1)
      | a => a)
  | .deref base => .deref (liftPlace base)

/-- Whether two places are the same path from the same variable. -/
@[expose]
public def samePlace : Place → Place → Bool
  | .var i, .var j => i == j
  | .field b k, .field c l => k == l && samePlace b c
  | .index b a, .index c x => decide (a = x) && samePlace b c
  | .deref b, .deref c => samePlace b c
  | _, _ => false

/-- The place that `let x := replace p e` reads and writes, if `bound` and `body` are the value
and the body of such a `let`: `p` is read, then written under the new binder. -/
@[expose]
public def replacedPlace? (bound body : Exp) : Option Place :=
  match bound, body with
  | .read p, .seq (.assign q _) _ => if samePlace q (liftPlace p) then some p else none
  | _, _ => none

mutual
/-- The moved variables after a term finishes normally, or `none` when it never does. -/
@[expose]
public def linExp (ctx : Check.Ctx) (loopBase : Option Nat) (moved : Moved) :
    Exp → Except String (Option Moved)
  | .atom a => return some (← moveAtom ctx loopBase moved a)
  | .bin _ _ l r | .checked _ _ l r => return some (← moveAtoms ctx loopBase moved [l, r])
  | .un _ _ a => return some (← moveAtom ctx loopBase moved a)
  | .read p => return some (← readPlace ctx loopBase moved p)
  | .borrow _ p | .len p => do
    notMoved ctx moved (placeRoot p);
    return some moved
  | .borrow2 p q => do
    notMoved ctx moved (placeRoot p);
    notMoved ctx moved (placeRoot q);
    return some moved
  | .slice _ p lo hi => do
    notMoved ctx moved (placeRoot p);
    return some (← moveAtoms ctx loopBase moved [lo, hi])
  | .mk _ args => return some (← moveAtoms ctx loopBase moved args)
  | .ctor _ _ payload => return some (← moveAtom ctx loopBase moved payload)
  | .call _ _ args => return some (← moveAtoms ctx loopBase moved args)
  | .letIn ty bound body => do
    -- `let x := replace p e` reads a place and writes it in one statement, so the place keeps a
    -- value even when it is a linear part of a variable or a reference
    let start ←
      match replacedPlace? bound body with
      | some p =>
        do
          notMoved ctx moved (placeRoot p)
          pure (some { moved with hole := some (liftPlace p) })
      | none =>
        linExp ctx loopBase moved bound
    match start with
    | none =>
      return none
    | some m =>
      let inner := ctx.push ty .local
      endScope inner (← linExp inner loopBase m body)
  | .assign p rhs => do
    match ← linExp ctx loopBase moved rhs with
    | none =>
      return none
    | some m =>
      let hole := m.hole
      let m := { m with hole := none }
      if (← placeTy ctx p).isLinear && !hole.any (samePlace p) then
        match p with
        | .var idx =>
          let lvl := level ctx idx
          unless m.used ctx lvl do
            throw s!"an assignment to variable {idx} drops a linear value"
          return some (m.drop lvl)
        | _ =>
          throw "an assignment to a part of a variable drops a linear value"
      else
        notMoved ctx m (placeRoot p)
        return some m
  | .seq first second => do
    match ← linExp ctx loopBase moved first with
    | none =>
      return none
    | some m =>
      linExp ctx loopBase m second
  | .ite cond t e => do
    let m ← moveAtom ctx loopBase moved cond
    joinMoved (← linExp ctx loopBase m t) (← linExp ctx loopBase m e)
  | .matchEnum scrut arms => do
    let m ← readPlace ctx loopBase moved scrut
    match ← placeTy ctx scrut with
    | .enum payloads _ =>
      linArms ctx loopBase m payloads arms
    | _ =>
      throw "a `match` on a value that is not an enum"
  | .switch scrut _ arms dflt => do
    let m ← moveAtom ctx loopBase moved scrut
    joinMoved (← linCases ctx loopBase m arms) (← linExp ctx loopBase m dflt)
  | .loop ty lo hi _ body => do
    let m ← moveAtoms ctx loopBase moved [lo, hi]
    let inner := ctx.push (.scalar ty) .counter
    let _ ← linExp inner (some (inner.vars.length - 1)) m body
    return some m
  | .brk | .cont => do
    allMovedFrom ctx (loopBase.getD 0) moved "leaving the loop's iteration"
    return none
  | .ret a => do
    let m ← moveAtom ctx loopBase moved a
    allMovedFrom ctx 0 m "`return`"
    return none
/-- The moved variables after the arms of an enum `match`, each binding its payload. -/
@[expose]
public def linArms (ctx : Check.Ctx) (loopBase : Option Nat) (moved : Moved) :
    TyList → ExpList → Except String (Option Moved)
  | .cons t ts, .cons arm rest => do
    let inner := ctx.push t .payload
    let here ← endScope inner (← linExp inner loopBase moved arm)
    match rest with
    | .nil =>
      return here
    | _ =>
      joinMoved here (← linArms ctx loopBase moved ts rest)
  | _, _ => .error "a `match` whose arms are not one per constructor"
/-- The moved variables after the arms of a `match` on numerals. -/
@[expose]
public def linCases (ctx : Check.Ctx) (loopBase : Option Nat) (moved : Moved) :
    ExpList → Except String (Option Moved)
  | .nil => .ok none
  | .cons arm rest => do
    joinMoved (← linExp ctx loopBase moved arm) (← linCases ctx loopBase moved rest)
end

/-! ## Borrowing -/

/-- One step of a path from a variable to a place. This is data. -/
public inductive Step where
  /-- a field -/
  | field (k : Nat)
  /-- an element at an index -/
  | index (a : Atom)
  /-- the target of a reference -/
  | deref
  deriving DecidableEq, Repr, Inhabited

/-- The root variable of a place, by level, and the steps from it, outermost first. -/
@[expose]
public def rootPath (ctx : Check.Ctx) : Place → Nat × List Step
  | .var idx => (level ctx idx, [])
  | .field base k =>
    let (r, s) := rootPath ctx base;
    (r, s ++ [.field k])
  | .index base a =>
    let (r, s) := rootPath ctx base;
    (r, s ++ [.index a])
  | .deref base =>
    let (r, s) := rootPath ctx base;
    (r, s ++ [.deref])

/-- Whether two paths from one variable may reach overlapping places: one is a prefix of the
other, where indices may be equal unless both are different literals. -/
@[expose]
public def overlap : List Step → List Step → Bool
  | [], _ | _, [] => true
  | .field k :: ps, .field l :: qs => k == l && overlap ps qs
  | .index (.lit _ i) :: ps, .index (.lit _ j) :: qs => i == j && overlap ps qs
  | _ :: ps, _ :: qs => overlap ps qs

/-- A place that a reference value points at: the level of the place's root variable, the steps
from it, and whether the reference is exclusive. This is data. -/
public structure Target where
  /-- the level of the place's root variable -/
  root : Nat
  /-- the steps from the root to the place -/
  path : List Step
  /-- whether the reference is exclusive -/
  exclusive : Bool
  deriving DecidableEq, Repr, Inhabited

/-- A live borrow: the level of the variable that holds a reference, and a place the reference
points at. This is data. -/
public structure Loan where
  /-- the level of the variable that holds the reference -/
  holder : Nat
  /-- the place the reference points at -/
  target : Target
  deriving DecidableEq, Repr, Inhabited

/-- Refuse an access to a place, a write when `write` is set, that conflicts with a loan whose
holder is in `live`. -/
@[expose]
public def access (ctx : Check.Ctx) (loans : List Loan) (live : List Nat) (write : Bool)
    (p : Place) : Except String Unit := do
  let (root, path) := rootPath ctx p
  for loan in loans do
    if
        live.contains loan.holder && loan.holder != root && loan.target.root == root &&
          overlap loan.target.path path &&
          (loan.target.exclusive || write) then
      let use := if write then "written" else "used"
      let how := if loan.target.exclusive then " exclusively" else ""
      throw s!"variable {ctx.vars.length - 1 - root} is {use} while it is borrowed{how}"

/-- Refuse a read of an atom's variable that conflicts with a live loan. -/
@[expose]
public def accessAtom (ctx : Check.Ctx) (loans : List Loan) (live : List Nat) :
    Atom → Except String Unit
  | .var idx => access ctx loans live false (.var idx)
  | _ => .ok ()

/-- Refuse passing an atom for a parameter of type `ty` when it conflicts with a live loan.
Passing an exclusive reference or slice is an exclusive use of the variable, as a write is,
because the callee may write where it points. -/
@[expose]
public def accessArg (ctx : Check.Ctx) (loans : List Loan) (live : List Nat) (ty : Ty) :
    Atom → Except String Unit
  | .var idx => access ctx loans live ty.isExclusive (.var idx)
  | _ => .ok ()

/-- The atoms that index a place, outermost first. -/
@[expose]
public def indexAtoms : Place → List Atom
  | .var _ => []
  | .field base _ | .deref base => indexAtoms base
  | .index base a => indexAtoms base ++ [a]

/-- Refuse an access to a place, or a read of a variable that indexes it, that conflicts with a
live loan. -/
@[expose]
public def accessPlace (ctx : Check.Ctx) (loans : List Loan) (live : List Nat) (write : Bool)
    (p : Place) : Except String Unit := do
  access ctx loans live write p
  for a in indexAtoms p do
    accessAtom ctx loans live a

/-- The levels of the variables named by a place. -/
@[expose]
public def placeLevels (ctx : Check.Ctx) : Place → List Nat
  | .var idx => [level ctx idx]
  | .field base _ | .deref base => placeLevels ctx base
  | .index base a =>
    placeLevels ctx base ++
      (match a with
      | .var i => [level ctx i]
      | _ => [])

/-- The levels of the variables named by atoms. -/
@[expose]
public def atomLevels (ctx : Check.Ctx) (atoms : List Atom) : List Nat :=
  atoms.filterMap fun
    | .var idx => some (level ctx idx)
    | _ => none

mutual
/-- The levels of the variables a term names, counting only variables bound outside it. -/
@[expose]
public def usedLevels (ctx : Check.Ctx) : Exp → List Nat
  | .atom a | .un _ _ a | .ctor _ _ a | .ret a => atomLevels ctx [a]
  | .bin _ _ l r | .checked _ _ l r => atomLevels ctx [l, r]
  | .read p | .borrow _ p | .len p => placeLevels ctx p
  | .borrow2 p q => placeLevels ctx p ++ placeLevels ctx q
  | .slice _ p lo hi => placeLevels ctx p ++ atomLevels ctx [lo, hi]
  | .mk _ args | .call _ _ args => atomLevels ctx args
  | .letIn ty bound body => usedLevels ctx bound ++ usedLevels (ctx.push ty .local) body
  | .assign p rhs => placeLevels ctx p ++ usedLevels ctx rhs
  | .seq a b => usedLevels ctx a ++ usedLevels ctx b
  | .ite c a b => atomLevels ctx [c] ++ usedLevels ctx a ++ usedLevels ctx b
  | .matchEnum p arms => placeLevels ctx p ++ usedArms ctx arms
  | .switch a _ arms dflt => atomLevels ctx [a] ++ usedCases ctx arms ++ usedLevels ctx dflt
  | .loop ty lo hi _ body =>
    atomLevels ctx [lo, hi] ++ usedLevels (ctx.push (.scalar ty) .counter) body
  | .brk | .cont => []
/-- The levels of the variables the arms of a `match` name; a payload's level is counted too,
which is harmless because no loan names it. -/
@[expose]
public def usedArms (ctx : Check.Ctx) : ExpList → List Nat
  | .nil => []
  | .cons arm rest => usedLevels (ctx.push .unit .payload) arm ++ usedArms ctx rest
/-- The levels of the variables the arms of a `match` on numerals name, which bind nothing. -/
@[expose]
public def usedCases (ctx : Check.Ctx) : ExpList → List Nat
  | .nil => []
  | .cons arm rest => usedLevels ctx arm ++ usedCases ctx rest
end

/-- Whether a type holds an exclusive reference or slice. -/
@[expose]
public def holdsExclusive : Ty → Bool
  | .ref exclusive _ | .slice exclusive _ => exclusive
  | .unit | .scalar _ => false
  | .arr elem _ | .slots elem _ => holdsExclusive elem
  | .struct fields _ | .enum fields _ => listHoldsExclusive fields
where
  /-- Whether any type of a list holds an exclusive reference or slice. -/
  listHoldsExclusive : TyList → Bool
    | .nil => false
    | .cons t ts => holdsExclusive t || listHoldsExclusive ts

/-- The places that the references held by the variable at a level point at. -/
@[expose]
public def heldBy (loans : List Loan) (lvl : Nat) : List Target :=
  (loans.filter (·.holder == lvl)).map (·.target)

/-- The places a borrow or slice of a place points at: the place itself, and, when its root
variable holds a reference, every place that variable points at, because the borrow reaches
those places through it. -/
@[expose]
public def borrowTargets (ctx : Check.Ctx) (loans : List Loan) (exclusive : Bool) (p : Place) :
    List Target :=
  let (root, path) := rootPath ctx p
  ⟨root, path, exclusive⟩ :: heldBy loans root

/-- The places a value read from a place points at, which are none unless the value holds a
reference. Such a value points where the place's root variable points, and when it holds an
exclusive reference it also borrows the place it was read from exclusively, so that the copy and
the original are never used at once. -/
@[expose]
public def readTargets (ctx : Check.Ctx) (loans : List Loan) (p : Place) :
    Except String (List Target) := do
  let ty ← placeTy ctx p
  if !Lower.Ty.holdsRef ty then
    return []
  let (root, path) := rootPath ctx p
  let own : List Target := if holdsExclusive ty then [⟨root, path, true⟩] else []
  return own ++ heldBy loans root

/-- Check a read of a place against the live loans and give the places its value points at.
Reading a value that holds an exclusive reference is an exclusive use of the place, as a write
is, because the copy may then write where the place points. -/
@[expose]
public def readChecked (ctx : Check.Ctx) (loans : List Loan) (live : List Nat) (p : Place) :
    Except String (List Target) := do
  accessPlace ctx loans live (holdsExclusive (← placeTy ctx p)) p
  readTargets ctx loans p

/-- The places a term's value points at once the variable at level `lvl`, of type `ty`, which
the term binds, goes out of scope. A place inside a variable that holds a reference can be
borrowed only through that reference, so the value points where the variable points, which are
among its other places, and the place is dropped. A place inside any other variable is refused,
because the value would outlive it. -/
@[expose]
public def escape (lvl : Nat) (ty : Ty) (binder : String) (targets : List Target) :
    Except String (List Target) :=
  if targets.all (·.root != lvl) then .ok targets
  else
    if Lower.Ty.holdsRef ty then .ok (targets.filter (·.root != lvl))
    else .error s!"a reference to the variable that {binder} binds outlives that variable"

/-- The type of the variable with index `idx`, if it is in scope. -/
@[expose]
public def varTy (ctx : Check.Ctx) (idx : Nat) : Option Ty :=
  match ctx.vars[idx]? with
  | some v => some v.ty
  | none => none

/-- The index of an atom's variable, if it is one. -/
@[expose]
public def atomVar : Atom → Option Nat
  | .var idx => some idx
  | _ => none

/-- Refuse a call that passes one variable twice when it is an exclusive reference or slice,
because the callee would see two exclusive references to one place. -/
@[expose]
public def distinctExclusive (ctx : Check.Ctx) (args : List Atom) : Except String Unit := do
  let vars := args.filterMap atomVar
  for idx in vars do
    if ((varTy ctx idx).map Ty.isExclusive).getD false && vars.count idx > 1 then
      throw s!"the exclusive reference {idx} is passed twice to one call"

mutual
/-- The roots of the places that a term borrows exclusively, directly or through a reference
it borrows from, by level. -/
@[expose]
public def exclusiveRoots (ctx : Check.Ctx) (loans : List Loan) : Exp → List Nat
  | .borrow exclusive p | .slice exclusive p _ _ =>
    if exclusive then ((borrowTargets ctx loans true p).filter (·.exclusive)).map (·.root) else []
  | .borrow2 p q =>
    ((borrowTargets ctx loans true p ++ borrowTargets ctx loans true q).filter (·.exclusive)).map
      (·.root)
  | .letIn ty bound body =>
    exclusiveRoots ctx loans bound ++ exclusiveRoots (ctx.push ty .local) loans body
  | .assign _ rhs => exclusiveRoots ctx loans rhs
  | .seq a b | .ite _ a b => exclusiveRoots ctx loans a ++ exclusiveRoots ctx loans b
  | .matchEnum _ arms => exclusiveRootsArms ctx loans arms
  | .switch _ _ arms dflt => exclusiveRootsCases ctx loans arms ++ exclusiveRoots ctx loans dflt
  | .loop ty _ _ _ body => exclusiveRoots (ctx.push (.scalar ty) .counter) loans body
  | .atom _ | .bin .. | .checked .. | .un .. | .read _ | .len _ | .mk .. | .ctor .. | .call .. |
    .brk | .cont | .ret _ => []
/-- The roots of the places that the arms of a `match` borrow exclusively. -/
@[expose]
public def exclusiveRootsArms (ctx : Check.Ctx) (loans : List Loan) : ExpList → List Nat
  | .nil => []
  | .cons arm rest =>
    exclusiveRoots (ctx.push .unit .payload) loans arm ++ exclusiveRootsArms ctx loans rest
/-- The roots of the places that the arms of a `match` on numerals borrow exclusively. -/
@[expose]
public def exclusiveRootsCases (ctx : Check.Ctx) (loans : List Loan) : ExpList → List Nat
  | .nil => []
  | .cons arm rest => exclusiveRoots ctx loans arm ++ exclusiveRootsCases ctx loans rest
end

/-- Refuse an assignment whose right side may change a variable that indexes the assigned
place, through an exclusive reference that it borrows or that a variable it uses holds. Core
finds the assigned place after the right side runs and the compiled code before, so such a
change would make them write different places. -/
@[expose]
public def indexKept (ctx : Check.Ctx) (loans : List Loan) (p : Place) (rhs : Exp) :
    Except String Unit := do
  let changed :=
    exclusiveRoots ctx loans rhs ++
      ((usedLevels ctx rhs).flatMap (heldBy loans) |>.filter (·.exclusive) |>.map (·.root))
  for lvl in atomLevels ctx (indexAtoms p) do
    if changed.contains lvl then
      throw
          s!"the right side of an assignment may change variable {ctx.vars.length - 1 - lvl}, \
        which indexes the assigned place"

mutual
/-- Check the accesses of a term against the live loans, where `liveAfter` holds the levels of
the variables used after the term, and give the places that the term's value points at, which
are none unless the value holds a reference. -/
@[expose]
public def borrowExp (ctx : Check.Ctx) (loans : List Loan) (liveAfter : List Nat) :
    Exp → Except String (List Target)
  | .atom a =>
    match a with
    | .var idx => readChecked ctx loans (liveAfter ++ atomLevels ctx [a]) (.var idx)
    | _ => return []
  | .un _ _ a | .ctor _ _ a | .ret a => do
    accessAtom ctx loans (liveAfter ++ atomLevels ctx [a]) a
    return []
  | .bin _ _ l r | .checked _ _ l r => do
    let live := liveAfter ++ atomLevels ctx [l, r]
    accessAtom ctx loans live l;
    accessAtom ctx loans live r
    return []
  | .mk _ args => do
    let live := liveAfter ++ atomLevels ctx args
    for a in args do
      accessAtom ctx loans live a
    return []
  | .call _ sig args => do
    distinctExclusive ctx args
    let live := liveAfter ++ atomLevels ctx args
    for (a, ty) in args.zip sig.params do
      accessArg ctx loans live ty a
    return []
  | e@(.read p) => readChecked ctx loans (liveAfter ++ usedLevels ctx e) p
  | e@(.len p) => do
    accessPlace ctx loans (liveAfter ++ usedLevels ctx e) false p
    return []
  | e@(.borrow exclusive p) => do
    accessPlace ctx loans (liveAfter ++ usedLevels ctx e) exclusive p
    return borrowTargets ctx loans exclusive p
  | e@(.slice exclusive p lo hi) => do
    let live := liveAfter ++ usedLevels ctx e
    accessPlace ctx loans live exclusive p
    accessAtom ctx loans live lo;
    accessAtom ctx loans live hi
    return borrowTargets ctx loans exclusive p
  | e@(.borrow2 p q) => do
    -- as for a single borrow, no reference may point at a value that holds a reference
    if Lower.Ty.holdsRef (← placeTy ctx p) || Lower.Ty.holdsRef (← placeTy ctx q) then
      throw "a double borrow of a value that holds a reference"
    let live := liveAfter ++ usedLevels ctx e
    accessPlace ctx loans live true p;
    accessPlace ctx loans live true q
    return borrowTargets ctx loans true p ++ borrowTargets ctx loans true q
  | .letIn ty bound body => do
    let inner := ctx.push ty .local
    let bound ← borrowExp ctx loans (liveAfter ++ usedLevels inner body) bound
    let holder := inner.vars.length - 1
    let value ← borrowExp inner (bound.map (⟨holder, ·⟩) ++ loans) liveAfter body
    escape holder ty "a `let`" value
  | .assign p rhs => do
    let _ ← borrowExp ctx loans (liveAfter ++ placeLevels ctx p) rhs
    accessPlace ctx loans (liveAfter ++ placeLevels ctx p) true p
    indexKept ctx loans p rhs
    return []
  | .seq a b => do
    let _ ← borrowExp ctx loans (liveAfter ++ usedLevels ctx b) a
    borrowExp ctx loans liveAfter b
  | .ite c a b => do
    accessAtom ctx loans (liveAfter ++ usedLevels ctx a ++ usedLevels ctx b) c
    return (← borrowExp ctx loans liveAfter a) ++ (← borrowExp ctx loans liveAfter b)
  | .matchEnum p arms => do
    accessPlace ctx loans (liveAfter ++ usedArms ctx arms) false p
    match ← placeTy ctx p with
    | .enum payloads _ =>
      borrowArms ctx loans liveAfter payloads arms
    | _ =>
      throw "a `match` on a value that is not an enum"
  | .switch a _ arms dflt => do
    accessAtom ctx loans (liveAfter ++ usedCases ctx arms ++ usedLevels ctx dflt) a
    return (← borrowCases ctx loans liveAfter arms) ++ (← borrowExp ctx loans liveAfter dflt)
  | e@(.loop ty lo hi _ body) => do
    let used := usedLevels ctx e
    accessAtom ctx loans (liveAfter ++ used) lo
    accessAtom ctx loans (liveAfter ++ used) hi
    -- the next iteration uses again what the body uses of the variables outside the loop
    let _ ← borrowExp (ctx.push (.scalar ty) .counter) loans (liveAfter ++ used) body
    return []
  | .brk | .cont => .ok []
/-- Check the arms of an enum `match`, each with its payload bound, and give the places their
values point at. -/
@[expose]
public def borrowArms (ctx : Check.Ctx) (loans : List Loan) (liveAfter : List Nat) :
    TyList → ExpList → Except String (List Target)
  | _, .nil => .ok []
  | .cons ty tys, .cons arm rest => do
    let here ← borrowExp (ctx.push ty .payload) loans liveAfter arm
    let here ← escape ctx.vars.length ty "a `match` arm" here
    return here ++ (← borrowArms ctx loans liveAfter tys rest)
  | .nil, .cons .. => .error "a `match` whose arms are not one per constructor"
/-- Check the arms of a `match` on numerals and give the places their values point at. -/
@[expose]
public def borrowCases (ctx : Check.Ctx) (loans : List Loan) (liveAfter : List Nat) :
    ExpList → Except String (List Target)
  | .nil => .ok []
  | .cons arm rest => do
    return (← borrowExp ctx loans liveAfter arm) ++ (← borrowCases ctx loans liveAfter rest)
end

/-- Check the linearity and the borrows of one function, whose types have been checked. -/
@[expose]
public def fn (width : Width) (f : Fn) : Except String Unit := do
  let vars : List Check.Var := f.sig.params.reverse.map fun t => ⟨t, Binder.param⟩
  let ctx : Check.Ctx := { width, vars, result := f.sig.result, inLoop := false, callable := [] }
  let fail (msg : String) : Except String Unit := .error s!"function {f.name}: {msg}"
  match linExp ctx none {} f.body with
  | .error e =>
    fail e
  | .ok none =>
    pure ()
  | .ok (some moved) =>
    match allMovedFrom ctx 0 moved "the end of the function" with
    | .error e =>
      fail e
    | .ok () =>
      pure ()
  match borrowExp ctx [] [] f.body with
  | .error e =>
    fail e
  | .ok _ =>
    pure ()

/-- Check the linearity and the borrows of every function of a module. -/
@[expose]
public def module (width : Width) (m : Module) : Except String Unit :=
  m.fns.forM fun f => fn width f

end Millipede.Borrow
