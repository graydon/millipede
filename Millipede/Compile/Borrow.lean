module

public import Millipede.Compile.Check

/-!
# Linearity and borrowing

Two checks run over every function after its types are checked. The linearity check makes sure
that each value of a linear type is used exactly once on every path, and the borrow checker makes
sure that a reference never sees a place change behind it. Each refuses a function with a
message that names the variable or the construct at fault.

The linearity check follows the variables a path moves. Reading a linear variable, passing it,
returning it or matching on it moves it, and any later use of it is refused. When a linear
variable's scope ends, at the end of its `let` or arm or at a `return`, `break` or `continue`
that leaves it, it must have been moved. A linear variable bound outside a loop cannot be moved
inside it, because the loop would move it again on its next iteration, and both branches of an
`if` or `match` must move the same variables. Assigning to a moved linear variable gives it a
value again, which is how `x := f x` is written.

The borrow checker records, for each variable that holds a reference, the place it borrows,
written as a root variable and a path of fields, indices and dereferences. A copy of an
exclusive reference borrows the reference it copies, and one call may not be passed the same
exclusive reference twice. A borrow is live while its reference variable is used later in the
function. While an exclusive borrow is live, no
other access may reach a place that overlaps the borrowed one, and while a shared borrow is
live, no write may. Two places overlap when one path is a prefix of the other up to indices,
which may be equal, so two fields of a structure never overlap and two elements of an array
always may. A double borrow carries the obligation that its two places differ, so it is not
refused here.
-/

@[expose] public section

namespace Millipede.Borrow

open Millipede.Core
open Millipede.Check (Binder placeTy)

/-- The de Bruijn level of the variable with index `idx`, counted from the outermost variable,
which does not change as more variables are bound. -/
def level (ctx : Check.Ctx) (idx : Nat) : Nat := ctx.vars.length - 1 - idx

/-! ## Linearity -/

/-- Whether the variable at a level has a linear type. -/
def linearAt (ctx : Check.Ctx) (lvl : Nat) : Bool :=
  match ctx.vars[ctx.vars.length - 1 - lvl]? with
  | some v => v.ty.isLinear
  | none => false

/-- The moved variables, by level, on the path so far. -/
abbrev Moved := List Nat

/-- Refuse a use of a moved variable. -/
def notMoved (ctx : Check.Ctx) (moved : Moved) (idx : Nat) : Except String Unit :=
  if moved.contains (level ctx idx) then .error s!"variable {idx} is used after it was moved"
  else .ok ()

/-- Move the variable with index `idx` when its type is linear, and refuse a use of a moved
variable. `loopBase` is the level of the innermost loop's counter, below which no linear
variable may be moved. -/
def moveVar (ctx : Check.Ctx) (loopBase : Option Nat) (moved : Moved) (idx : Nat) :
    Except String Moved := do
  notMoved ctx moved idx
  let lvl := level ctx idx
  if linearAt ctx lvl then
    if let some base := loopBase then
      if lvl < base then
        throw s!"variable {idx} is linear, bound outside a loop and moved inside it"
    return lvl :: moved
  else return moved

/-- Move the variable of an atom. -/
def moveAtom (ctx : Check.Ctx) (loopBase : Option Nat) (moved : Moved) :
    Atom → Except String Moved
  | .var idx => moveVar ctx loopBase moved idx
  | _ => .ok moved

/-- Move the variables of a list of atoms in order. -/
def moveAtoms (ctx : Check.Ctx) (loopBase : Option Nat) :
    Moved → List Atom → Except String Moved
  | moved, [] => .ok moved
  | moved, a :: as => do moveAtoms ctx loopBase (← moveAtom ctx loopBase moved a) as

/-- The variable at the root of a place. -/
def placeRoot : Place → Nat
  | .var idx => idx
  | .field base _ | .index base _ | .deref base => placeRoot base

/-- Read a place: a linear value is moved, which only a whole variable may be, and any other
read needs its root not to have been moved. -/
def readPlace (ctx : Check.Ctx) (loopBase : Option Nat) (moved : Moved) (p : Place) :
    Except String Moved := do
  let ty ← placeTy ctx p
  if ty.isLinear then
    match p with
    | .var idx => moveVar ctx loopBase moved idx
    | _ => throw "a linear value cannot be moved out of a part of a variable or a reference"
  else
    notMoved ctx moved (placeRoot p)
    return moved

/-- Refuse when a linear variable at one of the levels from `lowest` up has not been moved. -/
def allMovedFrom (ctx : Check.Ctx) (lowest : Nat) (moved : Moved) (what : String) :
    Except String Unit := do
  for lvl in List.range ctx.vars.length do
    if lowest ≤ lvl && linearAt ctx lvl && !moved.contains lvl then
      throw s!"the linear variable {ctx.vars.length - 1 - lvl} is not used before {what}"

/-- The moved variables after both branches, which must agree when both finish normally. -/
def joinMoved (a b : Option Moved) : Except String (Option Moved) :=
  match a, b with
  | none, m | m, none => .ok m
  | some x, some y =>
    if x.all y.contains && y.all x.contains then .ok (some x)
    else .error "a linear variable is moved on one branch and not on the other"

/-- End the scope of the innermost variable: it must have been moved if it is linear, and its
level is forgotten. -/
def endScope (ctx : Check.Ctx) (moved : Option Moved) : Except String (Option Moved) :=
  match moved with
  | none => .ok none
  | some m =>
    let lvl := ctx.vars.length - 1
    if linearAt ctx lvl && !m.contains lvl then
      .error "a linear variable is not used before the end of its scope"
    else .ok (some (m.filter (· != lvl)))

mutual
/-- The moved variables after a term finishes normally, or `none` when it never does. -/
def linExp (ctx : Check.Ctx) (loopBase : Option Nat) (moved : Moved) : Exp →
    Except String (Option Moved)
  | .atom a => return some (← moveAtom ctx loopBase moved a)
  | .bin _ _ l r | .checked _ _ l r => return some (← moveAtoms ctx loopBase moved [l, r])
  | .un _ _ a => return some (← moveAtom ctx loopBase moved a)
  | .read p => return some (← readPlace ctx loopBase moved p)
  | .borrow _ p | .len p => do notMoved ctx moved (placeRoot p); return some moved
  | .borrow2 p q => do
    notMoved ctx moved (placeRoot p); notMoved ctx moved (placeRoot q); return some moved
  | .slice _ p lo hi => do
    notMoved ctx moved (placeRoot p); return some (← moveAtoms ctx loopBase moved [lo, hi])
  | .mk _ args => return some (← moveAtoms ctx loopBase moved args)
  | .ctor _ _ payload => return some (← moveAtom ctx loopBase moved payload)
  | .call _ _ args => return some (← moveAtoms ctx loopBase moved args)
  | .letIn ty bound body => do
    match ← linExp ctx loopBase moved bound with
    | none => return none
    | some m =>
      let inner := ctx.push ty .local
      endScope inner (← linExp inner loopBase m body)
  | .assign p rhs => do
    match ← linExp ctx loopBase moved rhs with
    | none => return none
    | some m =>
      if (← placeTy ctx p).isLinear then
        match p with
        | .var idx =>
          let lvl := level ctx idx
          unless m.contains lvl do throw s!"an assignment to variable {idx} drops a linear value"
          return some (m.filter (· != lvl))
        | _ => throw "an assignment to a part of a variable drops a linear value"
      else
        notMoved ctx m (placeRoot p)
        return some m
  | .seq first second => do
    match ← linExp ctx loopBase moved first with
    | none => return none
    | some m => linExp ctx loopBase m second
  | .ite cond t e => do
    let m ← moveAtom ctx loopBase moved cond
    joinMoved (← linExp ctx loopBase m t) (← linExp ctx loopBase m e)
  | .matchEnum scrut arms => do
    let m ← readPlace ctx loopBase moved scrut
    match ← placeTy ctx scrut with
    | .enum payloads _ => linArms ctx loopBase m payloads arms
    | _ => throw "a `match` on a value that is not an enum"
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
def linArms (ctx : Check.Ctx) (loopBase : Option Nat) (moved : Moved) : TyList → ExpList →
    Except String (Option Moved)
  | .cons t ts, .cons arm rest => do
    let inner := ctx.push t .payload
    let here ← endScope inner (← linExp inner loopBase moved arm)
    match rest with
    | .nil => return here
    | _ => joinMoved here (← linArms ctx loopBase moved ts rest)
  | _, _ => .error "a `match` whose arms are not one per constructor"
/-- The moved variables after the arms of a `match` on numerals. -/
def linCases (ctx : Check.Ctx) (loopBase : Option Nat) (moved : Moved) : ExpList →
    Except String (Option Moved)
  | .nil => .ok none
  | .cons arm rest => do
    joinMoved (← linExp ctx loopBase moved arm) (← linCases ctx loopBase moved rest)
end

/-! ## Borrowing -/

/-- One step of a path from a variable to a place. This is data. -/
inductive Step where
  /-- a field -/
  | field (k : Nat)
  /-- an element at an index -/
  | index (a : Atom)
  /-- the target of a reference -/
  | deref
  deriving DecidableEq, Repr, Inhabited

/-- The root variable of a place, by level, and the steps from it, outermost first. -/
def rootPath (ctx : Check.Ctx) : Place → Nat × List Step
  | .var idx => (level ctx idx, [])
  | .field base k => let (r, s) := rootPath ctx base; (r, s ++ [.field k])
  | .index base a => let (r, s) := rootPath ctx base; (r, s ++ [.index a])
  | .deref base => let (r, s) := rootPath ctx base; (r, s ++ [.deref])

/-- Whether two paths from one variable may reach overlapping places: one is a prefix of the
other, where indices may be equal unless both are different literals. -/
def overlap : List Step → List Step → Bool
  | [], _ | _, [] => true
  | .field k :: ps, .field l :: qs => k == l && overlap ps qs
  | .index (.lit _ i) :: ps, .index (.lit _ j) :: qs => i == j && overlap ps qs
  | _ :: ps, _ :: qs => overlap ps qs

/-- A live borrow: the level of the variable holding the reference, the borrowed place and
whether the borrow is exclusive. This is data. -/
structure Loan where
  /-- the level of the variable that holds the reference -/
  holder : Nat
  /-- the level of the borrowed place's root variable -/
  root : Nat
  /-- the steps from the root to the borrowed place -/
  path : List Step
  /-- whether the borrow is exclusive -/
  exclusive : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Refuse an access to a place, a write when `write` is set, that conflicts with a loan whose
holder is in `live`. -/
def access (ctx : Check.Ctx) (loans : List Loan) (live : List Nat) (write : Bool) (p : Place) :
    Except String Unit := do
  let (root, path) := rootPath ctx p
  for loan in loans do
    if live.contains loan.holder && loan.holder != root && loan.root == root &&
        overlap loan.path path && (loan.exclusive || write) then
      throw s!"variable {ctx.vars.length - 1 - root} is {if write then "written" else "used"} \
        while it is borrowed{if loan.exclusive then " exclusively" else ""}"

/-- Refuse a read of an atom's variable that conflicts with a live loan. -/
def accessAtom (ctx : Check.Ctx) (loans : List Loan) (live : List Nat) : Atom → Except String Unit
  | .var idx => access ctx loans live false (.var idx)
  | _ => .ok ()

/-- The levels of the variables named by a place. -/
def placeLevels (ctx : Check.Ctx) : Place → List Nat
  | .var idx => [level ctx idx]
  | .field base _ | .deref base => placeLevels ctx base
  | .index base a => placeLevels ctx base ++ (match a with | .var i => [level ctx i] | _ => [])

/-- The levels of the variables named by atoms. -/
def atomLevels (ctx : Check.Ctx) (atoms : List Atom) : List Nat :=
  atoms.filterMap fun | .var idx => some (level ctx idx) | _ => none

mutual
/-- The levels of the variables a term names, counting only variables bound outside it. -/
def usedLevels (ctx : Check.Ctx) : Exp → List Nat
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
  | .switch a _ arms dflt => atomLevels ctx [a] ++ usedArms ctx arms ++ usedLevels ctx dflt
  | .loop ty lo hi _ body =>
    atomLevels ctx [lo, hi] ++ usedLevels (ctx.push (.scalar ty) .counter) body
  | .brk | .cont => []
/-- The levels of the variables the arms of a `match` name; a payload's level is counted too,
which is harmless because no loan names it. -/
def usedArms (ctx : Check.Ctx) : ExpList → List Nat
  | .nil => []
  | .cons arm rest => usedLevels (ctx.push .unit .payload) arm ++ usedArms ctx rest
end

/-- The type of the variable with index `idx`, if it is in scope. -/
def varTy (ctx : Check.Ctx) (idx : Nat) : Option Ty :=
  match ctx.vars[idx]? with
  | some v => some v.ty
  | none => none

/-- The loans a `let` of a reference creates for its new variable at level `holder`: a borrow
or slice of a place lends that place, a double borrow lends both places, and a copy of a
reference variable shares that variable's loans. -/
def newLoans (ctx : Check.Ctx) (loans : List Loan) (holder : Nat) : Exp → List Loan
  | .borrow exclusive p | .slice exclusive p _ _ =>
    let (root, path) := rootPath ctx p
    [⟨holder, root, path, exclusive⟩]
  | .borrow2 p q =>
    let (rp, pp) := rootPath ctx p
    let (rq, pq) := rootPath ctx q
    [⟨holder, rp, pp, true⟩, ⟨holder, rq, pq, true⟩]
  | .atom (.var idx) | .read (.var idx) =>
    let copied := (loans.filter (·.holder == level ctx idx)).map fun l => { l with holder }
    -- a copy of an exclusive reference borrows the reference itself, so the two are never used
    -- at once
    match varTy ctx idx with
    | some (.ref true _) | some (.slice true _) => ⟨holder, level ctx idx, [], true⟩ :: copied
    | _ => copied
  | _ => []

/-- Refuse a call that passes one variable twice when it is an exclusive reference or slice,
because the callee would see two exclusive references to one place. -/
def distinctExclusive (ctx : Check.Ctx) (args : List Atom) : Except String Unit := do
  let vars := args.filterMap fun | .var idx => some idx | _ => none
  for idx in vars do
    match varTy ctx idx with
    | some (.ref true _) | some (.slice true _) =>
      if vars.count idx > 1 then
        throw s!"the exclusive reference {idx} is passed twice to one call"
    | _ => pure ()

mutual
/-- Check the accesses of a term against the live loans, where `liveAfter` holds the levels of
the variables used after the term. -/
def borrowExp (ctx : Check.Ctx) (loans : List Loan) (liveAfter : List Nat) : Exp →
    Except String Unit
  | .atom a | .un _ _ a | .ctor _ _ a | .ret a =>
    accessAtom ctx loans (liveAfter ++ atomLevels ctx [a]) a
  | .bin _ _ l r | .checked _ _ l r => do
    let live := liveAfter ++ atomLevels ctx [l, r]
    accessAtom ctx loans live l; accessAtom ctx loans live r
  | .mk _ args => do
    let live := liveAfter ++ atomLevels ctx args
    for a in args do accessAtom ctx loans live a
  | .call _ _ args => do
    distinctExclusive ctx args
    let live := liveAfter ++ atomLevels ctx args
    for a in args do accessAtom ctx loans live a
  | e@(.read p) | e@(.len p) => access ctx loans (liveAfter ++ usedLevels ctx e) false p
  | e@(.borrow exclusive p) => access ctx loans (liveAfter ++ usedLevels ctx e) exclusive p
  | e@(.slice exclusive p lo hi) => do
    let live := liveAfter ++ usedLevels ctx e
    access ctx loans live exclusive p
    accessAtom ctx loans live lo; accessAtom ctx loans live hi
  | e@(.borrow2 p q) => do
    let live := liveAfter ++ usedLevels ctx e
    access ctx loans live true p; access ctx loans live true q
  | .letIn ty bound body => do
    let inner := ctx.push ty .local
    borrowExp ctx loans (liveAfter ++ usedLevels inner body) bound
    let holder := inner.vars.length - 1
    borrowExp inner (newLoans ctx loans holder bound ++ loans) liveAfter body
  | .assign p rhs => do
    borrowExp ctx loans (liveAfter ++ placeLevels ctx p) rhs
    access ctx loans (liveAfter ++ placeLevels ctx p) true p
  | .seq a b => do
    borrowExp ctx loans (liveAfter ++ usedLevels ctx b) a
    borrowExp ctx loans liveAfter b
  | .ite c a b => do
    accessAtom ctx loans (liveAfter ++ usedLevels ctx a ++ usedLevels ctx b) c
    borrowExp ctx loans liveAfter a
    borrowExp ctx loans liveAfter b
  | .matchEnum p arms => do
    access ctx loans (liveAfter ++ usedArms ctx arms) false p
    borrowArms ctx loans liveAfter arms
  | .switch a _ arms dflt => do
    accessAtom ctx loans (liveAfter ++ usedArms ctx arms ++ usedLevels ctx dflt) a
    borrowCases ctx loans liveAfter arms
    borrowExp ctx loans liveAfter dflt
  | e@(.loop ty lo hi _ body) => do
    let used := usedLevels ctx e
    accessAtom ctx loans (liveAfter ++ used) lo
    accessAtom ctx loans (liveAfter ++ used) hi
    -- the next iteration uses again what the body uses of the variables outside the loop
    borrowExp (ctx.push (.scalar ty) .counter) loans (liveAfter ++ used) body
  | .brk | .cont => .ok ()
/-- Check the arms of an enum `match`, each with its payload bound. -/
def borrowArms (ctx : Check.Ctx) (loans : List Loan) (liveAfter : List Nat) : ExpList →
    Except String Unit
  | .nil => .ok ()
  | .cons arm rest => do
    borrowExp (ctx.push .unit .payload) loans liveAfter arm
    borrowArms ctx loans liveAfter rest
/-- Check the arms of a `match` on numerals. -/
def borrowCases (ctx : Check.Ctx) (loans : List Loan) (liveAfter : List Nat) : ExpList →
    Except String Unit
  | .nil => .ok ()
  | .cons arm rest => do
    borrowExp ctx loans liveAfter arm
    borrowCases ctx loans liveAfter rest
end

/-- Check the linearity and the borrows of one function, whose types have been checked. -/
def fn (width : Width) (f : Fn) : Except String Unit := do
  let vars : List Check.Var := f.sig.params.reverse.map fun t => ⟨t, Binder.param⟩
  let ctx : Check.Ctx := { width, vars, result := f.sig.result, inLoop := false, callable := [] }
  let fail (msg : String) : Except String Unit := .error s!"function {f.name}: {msg}"
  match linExp ctx none [] f.body with
  | .error e => fail e
  | .ok none => pure ()
  | .ok (some moved) =>
    match allMovedFrom ctx 0 moved "the end of the function" with
    | .error e => fail e
    | .ok () => pure ()
  match borrowExp ctx [] [] f.body with
  | .error e => fail e
  | .ok () => pure ()

/-- Check the linearity and the borrows of every function of a module. -/
def module (width : Width) (m : Module) : Except String Unit :=
  m.fns.forM fun f => fn width f

end Millipede.Borrow
