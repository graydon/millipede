module

public import Millipede.Core.Events

/-!
# The inference of event budgets

A class is a name such as `"stdio.out"`, and an event is of class `c` when its extern lists `c`
among its classes. The elaborator closes the classes an extern declares under prefixes, so an
extern of `"stdio.out"` lists `"stdio"` too, and a budget of `"stdio"` counts the events of every
private class under it. A function's budgets give, for each class, the most events of that class one call
appends, and a class a function's budgets do not name has none.

The budgets of a function are inferred from its Core term and what it calls, which `Scope` holds:
the classes of each extern and the budgets of each Millipede function. `Scope.infer` gives, for
each class that an extern or a callee names, the event bound of the term in which a call of a Millipede function
weighs its budget of that class and an extern call weighs one when its extern lists the class.
`Scope.check` checks declared budgets against the term in the same way, and `fn_within` proves
that a function whose check passes keeps its budget of every class, under a classification of all
externs that agrees with the scope and an environment whose callees keep theirs.
-/

namespace Millipede.Events

open Millipede.Core

/-- The budgets of a function, which are data: each class with the most events of that class
that one call appends. -/
public abbrev Budgets :=
  List (String × Nat)

/-- The budget of a class, zero when the budgets do not name it. -/
@[expose]
public def Budgets.get (budgets : Budgets) (cls : String) : Nat :=
  (budgets.lookup cls).getD 0

/-- The classes of a dotted name and of each name it begins with, shortest first. -/
@[expose]
public def prefixes (cls : String) : List String :=
  let parts := cls.splitOn "."
  (List.range parts.length).map fun k => ".".intercalate (parts.take (k + 1))

/-- What the inference for one function reads, which is data: the classes each extern it calls
lists, closed under prefixes, and the budgets of each Millipede function it calls. -/
public structure Scope where
  /-- each extern the function calls, with its classes -/
  externs : List (ExternName × List String)
  /-- each Millipede function the function calls, by symbol, with its budgets -/
  callees : List (String × Budgets)
  deriving Repr, Inhabited

/-- The classes the scope gives an extern, none when it does not hold it. -/
@[expose]
public def Scope.classesOf (scope : Scope) (name : ExternName) : List String :=
  (scope.externs.lookup name).getD []

/-- The budgets the scope gives a Millipede function, none when it does not hold it. -/
@[expose]
public def Scope.budgetsOf (scope : Scope) (sym : String) : Budgets :=
  (scope.callees.lookup sym).getD []

/-- The classes the scope names, for which a term may have events. -/
@[expose]
public def Scope.classes (scope : Scope) : List String :=
  (scope.externs.flatMap (·.2) ++ scope.callees.flatMap (·.2.map (·.1))).eraseDups

/-- The weight of a call in the inference for the class `cls`: a Millipede function's budget of
the class, and one for an extern that lists it. -/
@[expose]
public def Scope.weight (scope : Scope) (cls : String) : Callee → Nat
  | .fn sym => (scope.budgetsOf sym).get cls
  | .externC sym => if cls ∈ scope.classesOf (.cfn sym) then 1 else 0
  | .syscall number => if cls ∈ scope.classesOf (.syscall number) then 1 else 0

/-- The budgets inferred for a function's body: the event bound of each class the scope names,
leaving out the classes of which the body has no events. -/
@[expose]
public def Scope.infer (scope : Scope) (body : Exp) : Budgets :=
  scope.classes.filterMap fun cls =>
    match body.eventBound (scope.weight cls) with
    | 0 => none
    | n + 1 => some (cls, n + 1)

/-- Whether `budgets` bound a function's body: the event bound of each class the scope names is
at most the budget of that class. -/
@[expose]
public def Scope.check (scope : Scope) (body : Exp) (budgets : Budgets) : Bool :=
  scope.classes.all fun cls => decide (body.eventBound (scope.weight cls) ≤ budgets.get cls)

/-- Whether the classification `classes` lists the class `cls` for an extern, which is what an
event of class `cls` is. -/
@[expose]
public def counts (classes : ExternName → List String) (cls : String) (name : ExternName) : Bool :=
  (classes name).contains cls

/-- A pair that a string-keyed lookup finds is in the list. -/
private theorem mem_of_str_lookup {β : Type} {l : List (String × β)} {key : String} {value : β}
    (found : l.lookup key = some value) : (key, value) ∈ l := by
  induction l with
  | nil => simp at found
  | cons head tail ih =>
    simp only [List.lookup] at found
    split at found
    · rename_i keyEq
      cases found
      have eq : key = head.1 := by simpa using keyEq
      subst eq
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem head (ih found)

/-- A class in the list that an extern lookup finds is in one of the list's class lists. -/
private theorem mem_flatMap_of_extern_lookup {l : List (ExternName × List String)}
    {key : ExternName} {cls : String} (found : cls ∈ (l.lookup key).getD []) :
    cls ∈ l.flatMap (·.2) := by
  induction l with
  | nil => simp at found
  | cons head tail ih =>
    simp only [List.lookup] at found
    split at found
    · simp only [Option.getD_some] at found
      exact List.mem_flatMap.mpr ⟨head, List.mem_cons_self, found⟩
    · obtain ⟨pair, inTail, inClasses⟩ := List.mem_flatMap.mp (ih found)
      exact List.mem_flatMap.mpr ⟨pair, List.mem_cons_of_mem head inTail, inClasses⟩

/-- A class the scope does not name weighs nothing. -/
private theorem Scope.weight_of_not_mem {scope : Scope} {cls : String}
    (absent : cls ∉ scope.classes) : scope.weight cls = fun _ => 0 := by
  funext callee
  cases callee with
  | fn sym =>
    -- a budget the scope gives a callee names its class among the scope's
    simp only [Scope.weight, Budgets.get]
    cases lookup : (scope.budgetsOf sym).lookup cls with
    | none => rfl
    | some n =>
      have inBudgets := mem_of_str_lookup lookup
      unfold Scope.budgetsOf at inBudgets
      cases callee : scope.callees.lookup sym with
      | none => simp [callee] at inBudgets
      | some budgets =>
        simp only [callee, Option.getD_some] at inBudgets
        have named : ∃ a b, (a, b) ∈ scope.callees ∧ ∃ x, (cls, x) ∈ b :=
          ⟨sym, budgets, mem_of_str_lookup callee, n, inBudgets⟩
        exact
          absent.elim
            (by
              simp only [Scope.classes, List.mem_eraseDups]
              simp [named])
  | externC sym
  | syscall sym =>
    -- an extern's class is among the scope's
    simp only [Scope.weight]
    split
    · rename_i listed
      have named := List.mem_flatMap.mp (mem_flatMap_of_extern_lookup listed)
      exact absent.elim (by simp [Scope.classes, named])
    · rfl

/-- What the check of a function is sound under, which is proof-only evidence: the classification
lists no class for an extern the function calls that the scope does not, and each Millipede
function it calls keeps, for every class, the budget the scope gives it. -/
public structure Agrees (classes : ExternName → List String) (scope : Scope) (ctx : Ctx) (f : Fn) :
    Prop where
  /-- each class of an extern the function calls is one the scope gives it -/
  externs : ∀ name ∈ f.body.externs, ∀ cls ∈ classes name, cls ∈ scope.classesOf name
  /-- each callee keeps the budgets the scope gives it -/
  callees :
    ∀ sym ∈ f.body.callees,
      ∀ cls, Env.Budget (counts classes cls) ((scope.budgetsOf sym).get cls) ctx.env sym

/-- The extern classification, callee scope, and declared budgets used to check one function. This
is data. -/
public structure BudgetSpec where
  /-- classification of each extern into its event classes -/
  classes : ExternName → List String
  /-- callee budgets and extern classes read by the check -/
  scope : Scope
  /-- per-class event budgets checked against the function -/
  budgets : Budgets

/-- A function's body passes the budget check of `spec`, and its call context and extern
classification agree with `spec.scope`. This is proof-only evidence. -/
public structure FnBudgetOk (spec : BudgetSpec) (ctx : Ctx) (fn : Fn) : Prop where
  /-- the budget check accepts the function body -/
  checked : spec.scope.check fn.body spec.budgets = true
  /-- the extern classification and callees agree with the scope -/
  agrees : Agrees spec.classes spec.scope ctx fn

/-- A function whose check passes keeps its budgets. A call of a function whose body
`Scope.check` accepts with `spec.budgets` appends events to the world, at most
`spec.budgets.get cls` of each class `cls`, when the classification agrees with the scope and the
callees keep their budgets. A class the scope names is bounded by the check and
`Fn.meaning_budget`, and a class it does not name weighs nothing, so the body has no events of
it. -/
public theorem fn_within {spec : BudgetSpec} (site : FnCallSite)
    (ok : FnBudgetOk spec site.ctx site.fn) (cls : String) {result : CallResult}
    (called : site.fn.meaning site.ctx site.args site.world = some result) :
    ∃ events : World,
      result.world = site.world ++ events ∧
        World.count (counts spec.classes cls) events ≤ spec.budgets.get cls := by
  -- the run appends at most the event bound of the class
  have weighs :
    Weighs (counts spec.classes cls) (spec.scope.weight cls) site.ctx.env site.fn.body.callees
      site.fn.body.externs :=
    ⟨fun sym member => ok.agrees.callees sym member cls, fun callee name named member listed => by
      have := ok.agrees.externs name member cls (by simpa [counts] using listed)
      cases callee <;> cases named <;> simp_all [Scope.weight]⟩
  obtain ⟨events, appended, le⟩ := Fn.meaning_budget site weighs called
  refine ⟨events, appended, Nat.le_trans le ?_⟩
  -- which the check bounds, or which is zero for a class the scope does not name
  by_cases named : cls ∈ spec.scope.classes
  · simpa using List.all_eq_true.mp ok.checked cls named
  · rw [Scope.weight_of_not_mem named, Exp.eventBound_zero]
    exact Nat.zero_le _

end Millipede.Events
