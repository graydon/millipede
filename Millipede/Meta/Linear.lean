module

public import Millipede.Meta.Check
public meta import Millipede.Meta.Check

/-!
# The linearity of a typed body

`checkLinear` checks that each value of a linear type is used exactly once on every path of a
body, and refuses one that is not with a message naming the variable. It follows the rules that
`Millipede.Borrow` checks again on the Core term before the module is compiled, on the typed body
so that its messages name variables as the source writes them.

Reading, passing, returning or matching on a linear variable moves it, and a later use is
refused. Reading a field of a variable of a structure declared linear, or a linear field of any
structure, takes the variable apart: the variable is used up, each linear field may be read once,
and each must have been read when the variable's scope ends. `let ⟨a, b⟩ := x` reads each field so.
A linear value is taken out of a part of a variable or a reference only by `replace`, which writes
a new value there in the same statement. Assigning a moved linear variable gives it a value
again, both branches of an `if` or `match` move the same variables, and a loop moves no linear
variable bound outside it.
-/

@[expose] public meta section

namespace Millipede.Meta

open Lean Meta

/-- The linearity state at one point of a body, which is data: the linear variables moved, the
variables taken apart by reading their fields, and the linear fields read out of those. -/
structure LinState where
  /-- the unique ids of the variables moved or taken apart -/
  moved : List Nat := []
  /-- the unique ids of the variables taken apart -/
  opened : List Nat := []
  /-- the linear fields read out of variables taken apart, by id and position -/
  taken : List (Nat × Nat) := []

/-- The variables in scope, innermost first, and those bound outside the innermost loop, which
the loop may not move. This is data. -/
structure LinCtx where
  /-- the variables in scope by unique id, name and type, innermost first -/
  vars : List (Nat × Name × MTy) := []
  /-- the variables bound outside the innermost loop, if there is one -/
  outer : Option (List Nat) := none

/-- Whether a type is linear. -/
def MTy.isLinear (ty : MTy) : Bool := ty.core.isLinear

/-- How a variable is named in a message. -/
def linName (name : Name) : MessageData :=
  if name == `_unused then m!"the value bound by `let _`"
  else if name == `__mp_whole then m!"the value taken apart"
  else m!"`{name}`"

/-- Refuse a variable whose scope ends before its linear value is used: a linear variable must be
moved, and one taken apart must have had each linear field read. -/
def LinState.checkUsed (s : LinState) : Nat × Name × MTy → MetaM Unit
  | (id, name, ty) => do
    unless ty.isLinear do return
    unless s.moved.contains id do
      throwError "the linear value of {linName name}, of type {ty.display}, is never used"
    let .struct _ fields := ty | return
    if s.opened.contains id then
      for ((f, fty), k) in fields.zipIdx do
        if fty.isLinear && !s.taken.contains (id, k) then
          throwError "the linear field `{f}` of {linName name}, which was taken apart, is never \
            used"

/-- `s` without the variables `ids`, whose scope has ended. -/
def LinState.forget (s : LinState) (ids : List Nat) : LinState :=
  { moved := s.moved.filter (!ids.contains ·), opened := s.opened.filter (!ids.contains ·),
    taken := s.taken.filter (!ids.contains ·.1) }

/-- Refuse a use of a variable that was moved. -/
def LinState.notMoved (s : LinState) (id : Nat) (name : Name) : MetaM Unit := do
  if s.moved.contains id then
    throwError "{linName name} is used after it was {if s.opened.contains id then
      "taken apart" else "moved"}"

/-- Refuse moving a variable bound outside the innermost loop. -/
def LinCtx.notOuter (c : LinCtx) (id : Nat) (name : Name) : MetaM Unit := do
  if (c.outer.getD []).contains id then
    throwError "the linear {linName name} is bound outside a loop and moved inside it"

/-- The state after both branches, which must move the same variables when both finish. -/
def linJoin (c : LinCtx) : Option LinState → Option LinState → MetaM (Option LinState)
  | none, s | s, none => pure s
  | some a, some b => do
    let same (x y : List Nat) := x.all y.contains && y.all x.contains
    let diff := (a.moved.filter (!b.moved.contains ·)) ++ (b.moved.filter (!a.moved.contains ·))
    unless same a.moved b.moved && same a.opened b.opened &&
        a.taken.all b.taken.contains && b.taken.all a.taken.contains do
      let name := (diff.head?.bind fun id => (c.vars.find? (·.1 == id)).map (·.2.1)).getD `_
      throwError "{linName name} is moved on one branch and not on the other, but a linear value \
        is used the same on every path"
    return some a

mutual

/-- The state after an expression. -/
partial def linEx (c : LinCtx) (s : LinState) : Ex → MetaM LinState
  | .var id name ty => do
    unless ty.isLinear do return s
    s.notMoved id name
    c.notOuter id name
    return { s with moved := id :: s.moved }
  | .lit .. | .unit => pure s
  | .bin _ _ a b | .checked _ _ a b => do linEx c (← linEx c s a) b
  | .and a b | .or a b => do
    let s ← linEx c s a
    let s' ← linEx c s b
    unless s'.moved.length == s.moved.length do
      throwError "the right side of `&&` or `||`, which runs only sometimes, moves a linear value"
    return s'
  | .un _ _ _ a | .minLit a _ _ | .ctor _ _ _ a => linEx c s a
  | .read p => linRead c s p
  | .mk _ args | .call _ _ _ args _ => args.foldlM (linEx c) s
  | .ite cond a b _ => do
    let s ← linEx c s cond
    let some s ← linJoin c (some (← linEx c s a)) (some (← linEx c s b)) | pure s
    return s
  | .borrow _ p => linPlaceUse c s p
  | .proj e .. => do
    if e.ty.isLinear then
      throwError "a field of a linear value of type {e.ty.display} is read by taking the value \
        apart with `let ⟨…⟩`"
    linEx c s e
  | .replace .. => throwError "`replace` is the right side of a `let`"
  | .slice _ p lo hi => do linEx c (← linEx c (← linPlaceUse c s p) lo) hi
  | .len p => linPlaceUse c s p
  | .elem e i _ => do linEx c (← linEx c s e) i

/-- The state after the indices of a place are read and its root is checked to hold a value. -/
partial def linPlaceUse (c : LinCtx) (s : LinState) : Pl → MetaM LinState
  | .var id name _ => do s.notMoved id name; pure s
  | .field base .. | .deref base _ => linPlaceUse c s base
  | .index base i _ => do linEx c (← linPlaceUse c s base) i

/-- The state after reading a place. A linear variable is moved, a field of a variable of a
linear structure may take it apart, and any other linear value is refused. -/
partial def linRead (c : LinCtx) (s : LinState) (p : Pl) : MetaM LinState := do
  match p with
  | .var id name ty => linEx c s (.var id name ty)
  | .field (.var id name ty@(.struct head _)) k f fty =>
    if ty.isLinear && (head.linear || fty.isLinear || s.opened.contains id) then
      if s.moved.contains id && !s.opened.contains id then s.notMoved id name
      if fty.isLinear && s.taken.contains (id, k) then
        throwError "the linear field `{f}` of {linName name} is read twice"
      c.notOuter id name
      return { moved := if s.moved.contains id then s.moved else id :: s.moved,
               opened := if s.opened.contains id then s.opened else id :: s.opened,
               taken := if fty.isLinear then (id, k) :: s.taken else s.taken }
    linPlaceUse c s p
  | _ =>
    if p.ty.isLinear then
      throwError "a linear value of type {p.ty.display} is taken out of a part of `{p.root.1}` or \
        a reference only by `let x := replace p e`, which puts `e` in its place"
    linPlaceUse c s p

end

/-- Refuse a scope's end, by leaving its block or by `return`, `break` or `continue`, while one of
`vars` holds a linear value not used. -/
def linLeave (s : LinState) (vars : List (Nat × Name × MTy)) : MetaM Unit :=
  vars.forM s.checkUsed

mutual

/-- The state after a block, or `none` when it never finishes normally. The variables the block
declares must have been used when it ends, and are forgotten after it. -/
partial def linBlock (c : LinCtx) (s : LinState) (b : List St) : MetaM (Option LinState) := do
  let mut c := c
  let mut s := s
  let mut declared : List (Nat × Name × MTy) := []
  for st in b do
    let some s' ← linStmt c s st | return none
    s := s'
    if let .letDecl id name ty _ _ := st then
      c := { c with vars := (id, name, ty) :: c.vars }
      declared := (id, name, ty) :: declared
  linLeave s declared
  return some (s.forget (declared.map (·.1)))

/-- The state after one statement, or `none` when it never finishes normally. -/
partial def linStmt (c : LinCtx) (s : LinState) : St → MetaM (Option LinState)
  | .letDecl _ _ _ _ (.replace p rhs) => do linEx c (← linPlaceUse c s p) rhs
  | .letDecl _ _ _ _ rhs | .expr rhs => linEx c s rhs
  | .assign p rhs => do
    let s ← linEx c (← linPlaceIndices c s p) rhs
    unless p.ty.isLinear do return ← linPlaceUse c s p
    let .var id name ty := p
      | throwError "assigning a part of `{p.root.1}` drops its linear value; take the value out \
          with `let x := replace p e`"
    unless s.moved.contains id do
      throwError "assigning {linName name} drops its linear value, which is not used"
    linLeave s [(id, name, ty)]
    return s.forget [id]
  | .ite cond t e => do
    let s ← linEx c s cond
    linJoin c (← linBlock c s t) (← linBlock c s e)
  | .loop id name sc lo hi _ body => do
    let s ← linEx c (← linEx c s lo) hi
    let inner : LinCtx := { vars := (id, name, .scalar sc) :: c.vars, outer := c.vars.map (·.1) }
    discard <| linBlock inner s body
    return s
  | .require .. => pure (some s)
  | .brk | .cont => do
    linLeave s (c.vars.filter fun v => !(c.outer.getD []).contains v.1)
    return none
  | .ret e => do
    linLeave (← linEx c s e) c.vars
    return none
  | .matchEnum scrut arms => do
    let s ← linEx c s scrut
    arms.foldlM (init := none) fun acc (.mk ctor id name? ty body) => do
      let name := name?.getD (ctor.updatePrefix .anonymous)
      let here ← linBlock { c with vars := (id, name, ty) :: c.vars } s body
      let here ← here.mapM fun s => do
        unless name?.isSome || !ty.isLinear do
          throwError "the linear payload of `{ctor}` is never used; bind it in the pattern"
        linLeave s [(id, name, ty)]
        pure (s.forget [id])
      if acc.isNone && here.isNone then pure none else linJoin c acc here
  | .switch scrut cases dflt => do
    let s ← linEx c s scrut
    let mut acc ← linBlock c s dflt
    for (_, body) in cases do acc ← linJoin c acc (← linBlock c s body)
    return acc

/-- The state after the indices of a place are read. -/
partial def linPlaceIndices (c : LinCtx) (s : LinState) : Pl → MetaM LinState
  | .var .. => pure s
  | .field base .. | .deref base _ => linPlaceIndices c s base
  | .index base i _ => do linEx c (← linPlaceIndices c s base) i

end

/-- Check the linearity of a body whose parameters are `params`, by unique id, name and type: each
linear value is used exactly once on every path, and each linear parameter by the end. -/
def checkLinear (params : List (Nat × Name × MTy)) (body : List St) : MetaM Unit := do
  let c : LinCtx := { vars := params.reverse }
  if let some s ← linBlock c {} body then linLeave s c.vars

end Millipede.Meta
