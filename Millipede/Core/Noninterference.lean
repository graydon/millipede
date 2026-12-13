module

public import Millipede.Core.Sem

/-!
# Noninterference over Core

The label check of `mp def` refuses flows from secret to public values, but it runs on the
elaborator's typed body and its labels are erased before Core, so no theorem about Core can name
them yet. This file states what the check is meant to guarantee, for the lattice of two labels,
public and secret, as the open claim `Noninterference.Statement`.

`Labelled` is a typing judgment over Core terms that gives every cell of the store a label, the
labels a Core-level check would read from the elaborator. It says that every value is computed
from cells whose labels flow to its own, that an assignment and a call write no secret into a
public cell, that a branch on a secret writes no public cell and calls no function that reaches
the world, and that a reference has the label of the cell it points into. `Noninterferes` says
that two runs whose arguments agree on their public parts, from worlds and against oracles that
agree on public events, give the same public results, public final values and public events.
-/

@[expose] public section

namespace Millipede.Core

/-- The label of an atom in the store whose cells have the labels `cells`, innermost first. A
literal is public, and a cell the store does not have is taken as secret. -/
def Atom.label (cells : List Bool) : Atom → Bool
  | .var idx => cells.getD idx true
  | _ => false

/-- The label of the cell a place starts from. -/
def Place.rootLabel (cells : List Bool) : Place → Bool
  | .var idx => cells.getD idx true
  | .field base _ | .index base _ | .deref base => rootLabel cells base

/-- The join of the labels of a place's indices, which choose the part it names. -/
def Place.indexLabel (cells : List Bool) : Place → Bool
  | .var _ => false
  | .field base _ | .deref base => indexLabel cells base
  | .index base i => indexLabel cells base || Atom.label cells i

/-- The label of the value of a place. -/
def Place.label (cells : List Bool) (p : Place) : Bool := p.rootLabel cells || p.indexLabel cells

namespace Noninterference

/-- The labels of a callee as its declaration publishes them, with `true` for secret: what an
observer that sees only public values may learn of a call. This is data. -/
structure CallLabels where
  /-- whether each parameter is secret, in order -/
  params : List Bool
  /-- whether the final value of each exclusive reference or slice parameter is secret, in order -/
  finals : List Bool
  /-- whether the result is secret -/
  result : Bool
  /-- whether a call may append events to the world; an extern always does -/
  effectful : Bool

/-- The labels of every callee, by what Core calls. -/
abbrev Labels := Callee → CallLabels

/-- Whether information may flow from label `a` to label `b`. -/
abbrev Flows (a b : Bool) : Prop := a = true → b = true

/-- Whether a call reaches the world: an extern always does, and a function as its labels say. -/
def reachesWorld (labels : Labels) : Callee → Bool
  | .fn sym => (labels (.fn sym)).effectful
  | _ => true

/-- A reference or slice bound by `let` has the label of the cell it points into, and its indices
flow to that label, so a write through it is checked against that cell. -/
def RefBound (cells : List Bool) (bound : Exp) (label : Bool) : Prop :=
  match bound with
  | .borrow _ p | .slice _ p _ _ => label = p.rootLabel cells ∧ Flows (p.indexLabel cells) label
  | .read (.var idx) => label = cells.getD idx true
  | _ => False

mutual
/-- `Labelled labels result cells pc e value exit` says that the term `e`, run in a store whose
cells have the labels `cells` under a control path of label `pc`, gives a value whose label flows
to `value`, leaves its block early only under a control path whose label flows to `exit`, and
returns only values whose label flows to `result`. This is a proposition, the specification of a
Core-level label check. -/
inductive Labelled (labels : Labels) (result : Bool) :
    List Bool → Bool → Exp → Bool → Bool → Prop where
  | atom {cells pc a value exit} : Flows (a.label cells) value →
      Labelled labels result cells pc (.atom a) value exit
  | bin {cells pc op ty a b value exit} : Flows (a.label cells || b.label cells) value →
      Labelled labels result cells pc (.bin op ty a b) value exit
  | checked {cells pc op ty a b value exit} : Flows (a.label cells || b.label cells) value →
      Labelled labels result cells pc (.checked op ty a b) value exit
  | un {cells pc op ty a value exit} : Flows (a.label cells) value →
      Labelled labels result cells pc (.un op ty a) value exit
  | read {cells pc p value exit} : Flows (p.label cells) value →
      Labelled labels result cells pc (.read p) value exit
  | borrow {cells pc x p value exit} : Flows (p.label cells) value →
      Labelled labels result cells pc (.borrow x p) value exit
  | borrow2 {cells pc p q value exit} : Flows (p.label cells || q.label cells) value →
      Labelled labels result cells pc (.borrow2 p q) value exit
  | slice {cells pc x p lo hi value exit} :
      Flows (p.label cells || lo.label cells || hi.label cells) value →
      Labelled labels result cells pc (.slice x p lo hi) value exit
  | len {cells pc p value exit} : Flows (p.label cells) value →
      Labelled labels result cells pc (.len p) value exit
  | mk {cells pc ty args value exit} : Flows (args.any (Atom.label cells)) value →
      Labelled labels result cells pc (.mk ty args) value exit
  | ctor {cells pc ty tag a value exit} : Flows (a.label cells) value →
      Labelled labels result cells pc (.ctor ty tag a) value exit
  /-- each argument flows to its parameter, the callee writes an exclusive argument at its
  parameter's label under the control path, and a callee that reaches the world is called only on
  a public control path -/
  | call {cells pc callee sig args value exit} :
      (reachesWorld labels callee = true → pc = false) →
      args.length = (labels callee).params.length →
      (∀ (k : Nat) (a : Atom) (secret : Bool), args[k]? = some a → (labels callee).params[k]? = some secret →
        Flows (a.label cells) secret ∧
        ((sig.params[k]?.map Ty.isExclusive) = some true → Flows (secret || pc) (a.label cells))) →
      Flows (labels callee).result value →
      Labelled labels result cells pc (.call callee sig args) value exit
  /-- the bound value, computed under the control path, flows to the new cell's label `cell` -/
  | letIn {cells pc ty bound body boundValue cell value exit} :
      Labelled labels result cells pc bound boundValue exit →
      Flows (boundValue || pc) cell →
      (ty.isByRef = true → RefBound cells bound cell) →
      Labelled labels result (cell :: cells) (pc || exit) body value exit →
      Labelled labels result cells pc (.letIn ty bound body) value exit
  | assign {cells pc p rhs rhsValue value exit} :
      Labelled labels result cells pc rhs rhsValue exit →
      Flows (rhsValue || pc || exit || p.indexLabel cells) (p.rootLabel cells) →
      Labelled labels result cells pc (.assign p rhs) value exit
  /-- what follows a term that may leave its block early runs under the label of that exit -/
  | seq {cells pc a b aValue value exit} :
      Labelled labels result cells pc a aValue exit →
      Labelled labels result cells (pc || exit) b value exit →
      Labelled labels result cells pc (.seq a b) value exit
  | ite {cells pc c t e value exit} :
      Flows (c.label cells) value →
      Labelled labels result cells (pc || c.label cells) t value exit →
      Labelled labels result cells (pc || c.label cells) e value exit →
      Labelled labels result cells pc (.ite c t e) value exit
  | matchEnum {cells pc p arms payload value exit} :
      Flows (p.label cells) value →
      Flows (p.label cells || pc) payload →
      LabelledArms labels result (payload :: cells) (pc || p.label cells) arms value exit →
      Labelled labels result cells pc (.matchEnum p arms) value exit
  | switch {cells pc a cases arms dflt value exit} :
      Flows (a.label cells) value →
      LabelledArms labels result cells (pc || a.label cells) arms value exit →
      Labelled labels result cells (pc || a.label cells) dflt value exit →
      Labelled labels result cells pc (.switch a cases arms dflt) value exit
  /-- the body runs under the bounds' label and the label of its own early exits, since a
  `break` or `continue` decides whether the iterations after it run -/
  | loop {cells pc ty lo hi limit body counter bodyValue value exit} :
      Flows (lo.label cells || hi.label cells || pc) counter →
      Labelled labels result (counter :: cells) (pc || lo.label cells || hi.label cells || exit)
        body bodyValue exit →
      Labelled labels result cells pc (.loop ty lo hi limit body) value exit
  | brk {cells pc value exit} : Flows pc exit → Labelled labels result cells pc .brk value exit
  | cont {cells pc value exit} : Flows pc exit → Labelled labels result cells pc .cont value exit
  | ret {cells pc a value exit} : Flows pc exit → Flows (a.label cells || pc) result →
      Labelled labels result cells pc (.ret a) value exit

/-- Each arm of a `match` is labelled alike. -/
inductive LabelledArms (labels : Labels) (result : Bool) :
    List Bool → Bool → ExpList → Bool → Bool → Prop where
  | nil {cells pc value exit} : LabelledArms labels result cells pc .nil value exit
  | cons {cells pc e es value exit} :
      Labelled labels result cells pc e value exit →
      LabelledArms labels result cells pc es value exit →
      LabelledArms labels result cells pc (.cons e es) value exit
end

/-- The labels of the cells a function's body starts with, innermost first: the parameters, the
last one first, above the targets of the reference and slice parameters, which have their
parameters' labels. -/
def entryLabels (params : List Ty) (secret : List Bool) : List Bool :=
  let pairs := params.zip secret
  (pairs.map (·.2)).reverse ++ ((pairs.filter (·.1.isByRef)).map (·.2)).reverse

/-- The labels of the final values of a function's exclusive parameters, from its parameters'. -/
def finalLabels (params : List Ty) (secret : List Bool) : List Bool :=
  ((params.zip secret).filter (·.1.isExclusive)).map (·.2)

/-- The function `f` is labelled by its own labels in `labels`: its body is, from its parameters'
labels on a public control path, with a result whose label flows to its own, which a `Unit` result
always does, and its final values have its parameters' labels. -/
def FnLabelled (labels : Labels) (f : Fn) : Prop :=
  let own := labels (.fn f.name)
  let result := own.result || f.sig.result == .unit
  own.params.length = f.sig.params.length ∧ own.finals = finalLabels f.sig.params own.params ∧
  ∃ value exit, Flows value result ∧
    Labelled labels result (entryLabels f.sig.params own.params) false f.body value exit

/-! ## What an observer sees -/

/-- What Core calls for an extern name. -/
def calleeOf : ExternName → Callee
  | .syscall number => .syscall number
  | .cfn sym => .externC sym

/-- The part of an event an observer sees: the extern's name, its words and bytes when all its
parameters are public, and its answer when its result is public. -/
def publicEvent (labels : Labels) (e : Event) : ExternCall × Option ExternAnswer :=
  let lab := labels (calleeOf e.call.name)
  let call := if lab.params.any id then { e.call with args := [], bytesIn := [] } else e.call
  (call, if lab.result then none else some e.answer)

/-- The public part of a world. -/
def publicTrace (labels : Labels) (w : World) : List (ExternCall × Option ExternAnswer) :=
  w.map (publicEvent labels)

/-- Two oracles agree on public calls: after worlds with the same public part, two calls with the
same public part get the same answer when the answer is public. -/
def OraclesAgree (labels : Labels) (o₁ o₂ : Oracle) : Prop :=
  ∀ (w₁ w₂ : World) (c₁ c₂ : ExternCall), publicTrace labels w₁ = publicTrace labels w₂ →
    (publicEvent labels ⟨c₁, default⟩).1 = (publicEvent labels ⟨c₂, default⟩).1 →
    (labels (calleeOf c₁.name)).result = false → o₁ w₁ c₁ = o₂ w₂ c₂

/-- Two lists of values agree where the labels say public. -/
def PublicAgree (secret : List Bool) (vs₁ vs₂ : List Val) : Prop :=
  vs₁.length = vs₂.length ∧ ∀ k : Nat, secret[k]? = some false → vs₁[k]? = vs₂[k]?

/-- A meaning, under every oracle, noninterferes for the labels `own`: two calls whose arguments
agree on the public parameters, from worlds with the same public part and against oracles that
agree on public calls, that both give back, agree on the public part of the world after them, on
the result when it is public, and on each public final value. -/
def Noninterferes (labels : Labels) (own : CallLabels) (meaning : Oracle → FnMeaning) : Prop :=
  ∀ (o₁ o₂ : Oracle) (args₁ args₂ : List Val) (w₁ w₂ : World) (r₁ r₂ : CallResult),
    OraclesAgree labels o₁ o₂ → publicTrace labels w₁ = publicTrace labels w₂ →
    PublicAgree own.params args₁ args₂ →
    meaning o₁ args₁ w₁ = some r₁ → meaning o₂ args₂ w₂ = some r₂ →
    publicTrace labels r₁.world = publicTrace labels r₂.world ∧
    (own.result = false → r₁.result = r₂.result) ∧ PublicAgree own.finals r₁.finals r₂.finals

/-- What the environment's callees are assumed to meet: each noninterferes for its labels, and one
that its labels say does not reach the world leaves the world as it was. -/
structure EnvLabelled (labels : Labels) (env : Oracle → Env) : Prop where
  /-- each callee noninterferes for its labels -/
  noninterferes : ∀ sym, Noninterferes labels (labels (.fn sym)) (fun o => env o sym)
  /-- a callee that does not reach the world keeps it -/
  keeps : ∀ sym o args w r, (labels (.fn sym)).effectful = false → env o sym args w = some r →
    r.world = w

/-- The open claim: a function that `Labelled` covers noninterferes for its labels, in every
environment whose callees noninterfere for theirs. The label check of `mp def` is meant to accept
only such functions, but it runs on the elaborator's typed body, and a Core-level check that
decides `FnLabelled` from labels the elaborator emits does not exist yet. -/
def Statement : Prop :=
  ∀ (width : Width) (labels : Labels) (env : Oracle → Env) (f : Fn),
    FnLabelled labels f → EnvLabelled labels env →
    Noninterferes labels (labels (.fn f.name)) (fun o => f.meaning ⟨width, env o, o⟩)

end Millipede.Core.Noninterference
