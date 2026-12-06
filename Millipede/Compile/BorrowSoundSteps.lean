module

public import Millipede.Compile.BorrowSoundGood
public import Millipede.Core.Cost

/-!
# The invariant, term by term

`Borrow.NoAlias.Preserved.Statement` says that every visit of a run of a checked function is
good. This file splits it by the constructor of the term, so that each piece is one arm of
`Core.Exp.eval` and can be proved on its own.

A term keeps the invariant, `Keeps`, when every run of it from a good visit has only good visits
and ends in an outcome that keeps the invariant in the sense of `Ghost.post`: the value it
finishes with, pushed as a new variable whose loans are the places the checker says it points
at, or the state it leaves with. One statement per constructor says that the constructor keeps
the invariant when its parts do. `keeps_of_parts` composes them by induction over the term, and
`preserved_of_parts` proves `Preserved.Statement` from them and from `Entry.Statement`, which
says that the visit of a checked function's body at its entry is good.

`Millipede/Tests/BorrowHoles.lean` evaluates `Ghost.post` on the outcome of every visit of runs
of the accepted examples, which is what all the statements together say of those runs.
-/

@[expose] public section

namespace Millipede.Borrow.NoAlias

open Millipede.Core

/-- Every function a term calls gives back a result and final values that hold no
reference. -/
def CallsRefFree (ctx : Ctx) (e : Exp) : Prop :=
  ∀ sym ∈ e.callees, ∀ passed world r, ctx.env sym passed world = some r →
    refFree r.result ∧ ∀ v ∈ r.finals, refFree v

/-- A term keeps the invariant: from a good visit of it, every visit of its run is good, and its
outcome keeps the invariant. -/
def Keeps (ctx : Ctx) (e : Exp) : Prop :=
  ∀ (g : Ghost) (st : State), CallsRefFree ctx e → CVisit.good ⟨⟨e, st⟩, g⟩ = true →
    (∀ cv ∈ cvisits ctx g e st, cv.good = true) ∧
      ∀ out, e.eval ctx st = some out → g.post e out = true

/-- Every term of a list keeps the invariant. -/
def KeepsArms (ctx : Ctx) : ExpList → Prop
  | .nil => True
  | .cons arm rest => Keeps ctx arm ∧ KeepsArms ctx rest

/-! ## One statement per constructor -/

/-- An atom keeps the invariant: a variable's value is copied, with the places it points at. -/
def Atom.Statement : Prop := ∀ (ctx : Ctx) (a : Atom), Keeps ctx (.atom a)

/-- An operation on scalars, a length, and a structure, array or enum built from atoms keep the
invariant: the state does not change and the value holds no reference. -/
def Scalar.Statement : Prop :=
  ∀ (ctx : Ctx), (∀ op ty l r, Keeps ctx (.bin op ty l r)) ∧
    (∀ op ty l r, Keeps ctx (.checked op ty l r)) ∧ (∀ op ty a, Keeps ctx (.un op ty a)) ∧
    (∀ p, Keeps ctx (.len p)) ∧ (∀ ty args, Keeps ctx (.mk ty args)) ∧
    (∀ ty tag a, Keeps ctx (.ctor ty tag a))

/-- A read of a place keeps the invariant. -/
def Read.Statement : Prop := ∀ (ctx : Ctx) (p : Place), Keeps ctx (.read p)

/-- A borrow, a double borrow and a slice keep the invariant: the new reference is covered by
the places the checker records, and the access check refuses every conflicting live
reference. -/
def Borrows.Statement : Prop :=
  ∀ (ctx : Ctx), (∀ exclusive p, Keeps ctx (.borrow exclusive p)) ∧
    (∀ p q, Keeps ctx (.borrow2 p q)) ∧ (∀ exclusive p lo hi, Keeps ctx (.slice exclusive p lo hi))

/-- A call keeps the invariant: the callee gives back no reference, and the final values it
writes back hold none. -/
def Call.Statement : Prop :=
  ∀ (ctx : Ctx) (callee : Callee) (sig : Sig) (args : List Atom), Keeps ctx (.call callee sig args)

/-- A `let` keeps the invariant when its value and its body do. -/
def LetIn.Statement : Prop :=
  ∀ (ctx : Ctx) (ty : Ty) (bound body : Exp), Keeps ctx bound → Keeps ctx body →
    Keeps ctx (.letIn ty bound body)

/-- An assignment keeps the invariant when its right side does. -/
def Assign.Statement : Prop :=
  ∀ (ctx : Ctx) (p : Place) (rhs : Exp), Keeps ctx rhs → Keeps ctx (.assign p rhs)

/-- A sequence keeps the invariant when its two parts do. -/
def Seq.Statement : Prop :=
  ∀ (ctx : Ctx) (first second : Exp), Keeps ctx first → Keeps ctx second →
    Keeps ctx (.seq first second)

/-- An `if` keeps the invariant when its branches do. -/
def Ite.Statement : Prop :=
  ∀ (ctx : Ctx) (cond : Atom) (thenBranch elseBranch : Exp), Keeps ctx thenBranch →
    Keeps ctx elseBranch → Keeps ctx (.ite cond thenBranch elseBranch)

/-- An enum `match` keeps the invariant when its arms do. -/
def MatchEnum.Statement : Prop :=
  ∀ (ctx : Ctx) (scrut : Place) (arms : ExpList), KeepsArms ctx arms →
    Keeps ctx (.matchEnum scrut arms)

/-- A `match` on numerals keeps the invariant when its arms and its default do. -/
def Switch.Statement : Prop :=
  ∀ (ctx : Ctx) (scrut : Atom) (cases : List Nat) (arms : ExpList) (dflt : Exp),
    KeepsArms ctx arms → Keeps ctx dflt → Keeps ctx (.switch scrut cases arms dflt)

/-- A loop keeps the invariant when its body does. -/
def Loop.Statement : Prop :=
  ∀ (ctx : Ctx) (ty : Scalar) (lo hi : Atom) (limit : Nat) (body : Exp), Keeps ctx body →
    Keeps ctx (.loop ty lo hi limit body)

/-- The visit of the body of a function that passes the checks, at its entry, is good. -/
def Entry.Statement : Prop :=
  ∀ (ctx : Ctx) (callable : List (String × Sig)) (f : Fn) (args : List Val) (world : World)
    (entry : EntryCells), Premises ctx callable f args → entryCells f.sig.params args 0 = some entry →
    let start : State :=
      { cells := entry.params.reverse ++ entry.targets.reverse, world := world, steps := 0 }
    let ghost := Ghost.entry ctx.width callable f entry.targets.length
    CVisit.good { visit := { exp := f.body, state := start }, ghost } = true

/-! ## `break`, `continue` and `return` -/

theorem Ghost.inv_tick (g : Ghost) (live : List Nat) (st : State) :
    g.inv live st.tick = g.inv live st := rfl

theorem Ghost.pairOk_mono {g : Ghost} {live live' : List Nat} (hsub : ∀ h ∈ live', h ∈ live)
    {a b : Nat × Held} (h : g.pairOk live a b = true) : g.pairOk live' a b = true := by
  obtain ⟨h1, x1⟩ := a
  obtain ⟨h2, x2⟩ := b
  simp only [Ghost.pairOk] at h ⊢
  by_cases hc1 : h1 ∈ live' <;> by_cases hc2 : h2 ∈ live' <;> simp_all

/-- The invariant with fewer live variables follows from the invariant with more. -/
theorem Ghost.inv_mono {g : Ghost} {live live' : List Nat} {st : State}
    (hsub : ∀ h ∈ live', h ∈ live) (h : g.inv live st = true) : g.inv live' st = true := by
  simp only [Ghost.inv, Bool.and_eq_true, List.all_eq_true] at h ⊢
  exact ⟨h.1, fun a ha b hb => Ghost.pairOk_mono hsub (h.2 a ha b hb)⟩

/-- A term that leaves at once, with the state ticked, keeps the invariant when the variables
it uses are only live at it. -/
theorem keeps_of_exit {ctx : Ctx} {e : Exp} (hvisits : ∀ g st, cvisits ctx g e st = [⟨⟨e, st⟩, g⟩])
    (heval : ∀ st out, e.eval ctx st = some out → out.state = st.tick ∧
      ∃ v, out.signal = .brk ∨ out.signal = .cont ∨ out.signal = .ret v) :
    Keeps ctx e := by
  intro g st _ hgood
  refine ⟨by simp [hvisits, hgood], ?_⟩
  intro out hout
  obtain ⟨hst, v, hsig⟩ := heval st out hout
  have hinv : g.inv (g.liveAfter ++ usedLevels g.ctx e) st = true := by
    simp only [CVisit.good, Bool.and_eq_true] at hgood
    exact hgood.1.1
  have := Ghost.inv_mono (live' := g.liveAfter) (fun h hh => List.mem_append_left _ hh) hinv
  rcases hsig with hsig | hsig | hsig <;> simp [Ghost.post, hsig, hst, Ghost.inv_tick, this]

theorem exit_keeps (ctx : Ctx) : Keeps ctx .brk ∧ Keeps ctx .cont ∧ ∀ a, Keeps ctx (.ret a) := by
  refine ⟨keeps_of_exit (fun _ _ => by simp [cvisits]) ?_, keeps_of_exit (fun _ _ => by
    simp [cvisits]) ?_, fun a => keeps_of_exit (fun _ _ => by simp [cvisits]) ?_⟩
  · intro st out h
    simp [Exp.eval] at h
    subst h
    exact ⟨rfl, .unit, .inl rfl⟩
  · intro st out h
    simp [Exp.eval] at h
    subst h
    exact ⟨rfl, .unit, .inr (.inl rfl)⟩
  · intro st out h
    simp only [Exp.eval, Option.map_eq_some_iff] at h
    obtain ⟨v, _, rfl⟩ := h
    exact ⟨rfl, v, .inr (.inr rfl)⟩

/-- The statements that compose into `Preserved.Statement`. This is proof-only evidence. -/
structure Parts : Prop where
  /-- atoms -/
  atom : Atom.Statement
  /-- operations on scalars, lengths and constructions -/
  scalar : Scalar.Statement
  /-- reads -/
  read : Read.Statement
  /-- borrows and slices -/
  borrow : Borrows.Statement
  /-- calls -/
  call : Call.Statement
  /-- `let` -/
  letIn : LetIn.Statement
  /-- assignments -/
  assign : Assign.Statement
  /-- sequences -/
  seq : Seq.Statement
  /-- `if` -/
  ite : Ite.Statement
  /-- enum `match` -/
  matchEnum : MatchEnum.Statement
  /-- `match` on numerals -/
  switch : Switch.Statement
  /-- loops -/
  loop : Loop.Statement

mutual
theorem keeps_of_parts (parts : Parts) (ctx : Ctx) : ∀ e, Keeps ctx e
  | .atom a => parts.atom ctx a
  | .bin op ty l r => (parts.scalar ctx).1 op ty l r
  | .checked op ty l r => (parts.scalar ctx).2.1 op ty l r
  | .un op ty a => (parts.scalar ctx).2.2.1 op ty a
  | .len _ => (parts.scalar ctx).2.2.2.1 _
  | .mk ty args => (parts.scalar ctx).2.2.2.2.1 ty args
  | .ctor ty tag a => (parts.scalar ctx).2.2.2.2.2 ty tag a
  | .read p => parts.read ctx p
  | .borrow exclusive p => (parts.borrow ctx).1 exclusive p
  | .borrow2 p q => (parts.borrow ctx).2.1 p q
  | .slice exclusive p lo hi => (parts.borrow ctx).2.2 exclusive p lo hi
  | .call callee sig args => parts.call ctx callee sig args
  | .brk => (exit_keeps ctx).1
  | .cont => (exit_keeps ctx).2.1
  | .ret a => (exit_keeps ctx).2.2 a
  | .letIn ty bound body =>
    parts.letIn ctx ty bound body (keeps_of_parts parts ctx bound) (keeps_of_parts parts ctx body)
  | .assign p rhs => parts.assign ctx p rhs (keeps_of_parts parts ctx rhs)
  | .seq first second =>
    parts.seq ctx first second (keeps_of_parts parts ctx first) (keeps_of_parts parts ctx second)
  | .ite cond a b => parts.ite ctx cond a b (keeps_of_parts parts ctx a) (keeps_of_parts parts ctx b)
  | .matchEnum scrut arms => parts.matchEnum ctx scrut arms (keepsArms_of_parts parts ctx arms)
  | .switch scrut cases arms dflt =>
    parts.switch ctx scrut cases arms dflt (keepsArms_of_parts parts ctx arms)
      (keeps_of_parts parts ctx dflt)
  | .loop ty lo hi limit body => parts.loop ctx ty lo hi limit body (keeps_of_parts parts ctx body)
theorem keepsArms_of_parts (parts : Parts) (ctx : Ctx) : ∀ arms, KeepsArms ctx arms
  | .nil => trivial
  | .cons arm rest => ⟨keeps_of_parts parts ctx arm, keepsArms_of_parts parts ctx rest⟩
end

/-- Every visit of a run of a checked function is good, given the statements per constructor
and at entry. -/
theorem preserved_of_parts (parts : Parts) (entry : Entry.Statement) : Preserved.Statement := by
  intro ctx callable f args world hprem cv hcv
  unfold fnCVisits at hcv
  cases hentry : entryCells f.sig.params args 0 with
  | none => simp [hentry] at hcv
  | some cells =>
    simp only [hentry] at hcv
    exact (keeps_of_parts parts ctx f.body _ _ hprem.calleesRefFree
      (entry ctx callable f args world cells hprem hentry)).1 cv hcv

/-- The borrow checker is sound, given the statements per constructor and at entry. -/
theorem statement_of_parts (parts : Parts) (entry : Entry.Statement) : Statement :=
  statement_of_preserved (preserved_of_parts parts entry)

end Millipede.Borrow.NoAlias
