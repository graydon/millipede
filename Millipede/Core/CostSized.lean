module

public import Millipede.Core.Cost

/-!
# Step bounds in the sizes of the arguments

A loop over a slice runs once for each element, so the steps of a function with such a loop grow
with the slice's length, while `Exp.stepBound` counts the loop's static bound, which for a slice
is the largest length any slice may have. `Exp.sized` bounds the steps of a term by a linear
function in the sizes of the function's arguments, a `SizeLin`, where the size of a value is its
number when it is a scalar and its length when it is an array or a slice, `Val.size`.

The analysis knows of some variables a linear function in the arguments' sizes that bounds their
size, which `Facts` records. A parameter's cell is no larger than its argument. A variable bound to
a literal is no larger than the literal, one bound to a known variable or to its length inherits
its fact, and a slice is no longer than its upper end. A loop whose upper bound is a known variable
runs at most that many times, and so does a loop whose body starts by leaving when its counter
reaches a known variable, which is how `for i in 0...<min s.len n` is written. A variable bound to
a known one stays unknown when its scope assigns it, so that its assignments keep the other facts.
Otherwise a loop counts its static bound, as `Exp.stepBound` does. A loop whose body itself grows
with the sizes counts its static bound too, so the bound stays linear.

A fact about a variable survives a term that never replaces the variable's whole value, which
`Exp.keeps` checks: the term passes no call anything exclusive, which a call would write back, and
assigns no known variable and no place behind a reference. Writing an element of a value keeps its
size, so assignments of elements and fields are allowed.

`Exp.eval_keeps_facts` proves that such a term keeps the facts, and `Exp.eval_steps_sized` that a
run's steps stay within `Exp.sized`. `Fn.steps_le_sized` applies the latter to a function's body
from its entry cells.
-/

namespace Millipede.Core

/-! ## Linear functions in the sizes of the arguments -/

/-- The sum of the products of two lists of numbers, element by element. -/
@[expose] public def dotNat : List Nat → List Nat → Nat
  | c :: cs, s :: ss => c * s + dotNat cs ss
  | _, _ => 0

/-- Two lists of numbers joined element by element, the longer list's tail kept as it is. -/
@[expose] public def zipNat (f : Nat → Nat → Nat) : List Nat → List Nat → List Nat
  | a :: as, b :: bs => f a b :: zipNat f as bs
  | [], bs => bs
  | as, [] => as

/-- A linear function in the sizes of a function's arguments: a constant plus a coefficient for
the size of each argument, in order. This is data. -/
public structure SizeLin where
  /-- the constant -/
  const : Nat
  /-- the coefficient of the size of argument `k`, at position `k`; a missing one is zero -/
  perArg : List Nat
  deriving @[expose] DecidableEq, Repr, Inhabited

namespace SizeLin

/-- The value of the function at the sizes `sizes` of the arguments. -/
@[expose] public def eval (b : SizeLin) (sizes : List Nat) : Nat :=
  b.const + dotNat b.perArg sizes

/-- The constant function. -/
@[expose] public def ofNat (n : Nat) : SizeLin :=
  ⟨n, []⟩

/-- The function `n` more than `b`. -/
@[expose] public def plus (n : Nat) (b : SizeLin) : SizeLin :=
  { b with const := n + b.const }

/-- The sum of two functions. -/
@[expose] public def add (a b : SizeLin) : SizeLin :=
  ⟨a.const + b.const, zipNat (· + ·) a.perArg b.perArg⟩

/-- A function at least each of two, coefficient by coefficient. -/
@[expose] public def join (a b : SizeLin) : SizeLin :=
  ⟨max a.const b.const, zipNat max a.perArg b.perArg⟩

/-- A function times a number. -/
@[expose] public def scale (n : Nat) (b : SizeLin) : SizeLin :=
  ⟨n * b.const, b.perArg.map (n * ·)⟩

/-- The function `c` times the size of argument `k`. -/
@[expose] public def single (k c : Nat) : SizeLin :=
  ⟨0, List.replicate k 0 ++ [c]⟩

/-- Whether the function does not depend on the sizes. -/
@[expose] public def isConst (b : SizeLin) : Bool :=
  b.perArg.all (· == 0)

end SizeLin

private theorem dotNat_zipNat_add :
    ∀ (a b s : List Nat), dotNat (zipNat (· + ·) a b) s = dotNat a s + dotNat b s
  | a :: as, b :: bs, x :: xs => by
    simp only [zipNat, dotNat, dotNat_zipNat_add as bs xs, Nat.add_mul]; omega
  | [], b, s => by cases b <;> simp [zipNat, dotNat]
  | a :: as, [], s => by simp [zipNat, dotNat]
  | a :: as, b :: bs, [] => by simp [zipNat, dotNat]

private theorem dotNat_le_zipNat_max :
    ∀ (a b s : List Nat),
      dotNat a s ≤ dotNat (zipNat max a b) s ∧ dotNat b s ≤ dotNat (zipNat max a b) s
  | a :: as, b :: bs, x :: xs => by
    have := dotNat_le_zipNat_max as bs xs
    have := Nat.mul_le_mul_right x (Nat.le_max_left a b)
    have := Nat.mul_le_mul_right x (Nat.le_max_right a b)
    simp only [zipNat, dotNat]; omega
  | [], b, s => by cases b <;> simp [zipNat, dotNat]
  | a :: as, [], s => by simp [zipNat, dotNat]
  | a :: as, b :: bs, [] => by simp [zipNat, dotNat]

private theorem dotNat_map_mul (n : Nat) : ∀ (a s : List Nat), dotNat (a.map (n * ·)) s = n * dotNat a s
  | a :: as, x :: xs => by
    simp only [List.map_cons, dotNat, dotNat_map_mul n as xs, Nat.mul_add, Nat.mul_assoc]
  | [], _ => by simp [dotNat]
  | _ :: _, [] => by simp [dotNat]

private theorem dotNat_replicate_append (c : Nat) :
    ∀ (k : Nat) (s : List Nat), dotNat (List.replicate k 0 ++ [c]) s = c * s.getD k 0
  | 0, [] => by simp [dotNat]
  | 0, x :: xs => by simp [dotNat]
  | k + 1, [] => by simp [dotNat, List.replicate_succ]
  | k + 1, x :: xs => by simp [dotNat, List.replicate_succ, dotNat_replicate_append c k xs]

private theorem dotNat_const : ∀ (a s : List Nat), a.all (· == 0) = true → dotNat a s = 0
  | a :: as, x :: xs, h => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp [dotNat, h.1, dotNat_const as xs h.2]
  | [], _, _ => by simp [dotNat]
  | _ :: _, [], _ => by simp [dotNat]

namespace SizeLin

@[simp]
public theorem eval_ofNat (n : Nat) (s : List Nat) : (ofNat n).eval s = n := by simp [eval, ofNat, dotNat]

@[simp]
public theorem eval_plus (n : Nat) (b : SizeLin) (s : List Nat) : (plus n b).eval s = n + b.eval s := by
  simp only [eval, plus]; omega

@[simp]
public theorem eval_add (a b : SizeLin) (s : List Nat) : (add a b).eval s = a.eval s + b.eval s := by
  simp only [eval, add, dotNat_zipNat_add]; omega

public theorem le_eval_join (a b : SizeLin) (s : List Nat) :
    a.eval s ≤ (join a b).eval s ∧ b.eval s ≤ (join a b).eval s := by
  have := dotNat_le_zipNat_max a.perArg b.perArg s
  simp only [eval, join]
  omega

@[simp]
public theorem eval_scale (n : Nat) (b : SizeLin) (s : List Nat) : (scale n b).eval s = n * b.eval s := by
  simp [eval, scale, dotNat_map_mul, Nat.mul_add]

@[simp]
public theorem eval_single (k c : Nat) (s : List Nat) : (single k c).eval s = c * s.getD k 0 := by
  simp [eval, single, dotNat_replicate_append]

public theorem eval_isConst {b : SizeLin} (h : b.isConst = true) (s : List Nat) : b.eval s = b.const := by
  simp [eval, dotNat_const _ _ h]

end SizeLin

/-! ## Sizes and facts -/

/-- The size of a value: its number when it is a scalar, its length when it is an array, a
structure or a slice, and zero otherwise. -/
@[expose] public def Val.size : Val → Nat
  | .scalar _ n => n
  | .agg elems => elems.length
  | .slice _ _ len => len
  | .unit | .enum .. | .ref _ => 0

/-- What the analysis knows of the cells of a store, innermost first: `some b` for a cell whose
value's size is at most `b` at the sizes of the arguments, and `none` for one it knows nothing of.
A cell past the end of the list is unknown. -/
public abbrev Facts :=
  List (Option SizeLin)

/-- A value is no larger than a bound at the sizes `sizes`. This is a `Prop`. -/
public abbrev SizeOk (sizes : List Nat) (b : SizeLin) (v : Val) : Prop :=
  v.size ≤ b.eval sizes

/-- The cells hold what the facts say, as `ok` reads a fact of a value, such as `SizeOk` at the
sizes of the arguments. This is a `Prop`. -/
@[expose] public def FactsHold (ok : SizeLin → Val → Prop) (facts : Facts) (cells : List Val) : Prop :=
  ∀ (i : Nat) (b : SizeLin) (v : Val), facts[i]? = some (some b) → cells[i]? = some v → ok b v

/-- What is known of the size of an atom's value: a known variable's fact and a literal's number. -/
@[expose] public def atomFact (facts : Facts) : Atom → Option SizeLin
  | .var j => facts.getD j none
  | .lit _ n => some (.ofNat n)
  | .unit => none

/-- The fact on the length of the place `p` held in `facts`, when `p` is a variable. -/
@[expose] public def placeFact (facts : Facts) : Place → Option SizeLin
  | .var j => facts.getD j none
  | _ => none

/-- The fact on a slice taken from `p` up to `hi`: the upper bound's atom fact when constant
or when `p` has no constant fact, and otherwise `p`'s constant or fallback fact. -/
@[expose] public def sliceFact (facts : Facts) (p : Place) (hi : Atom) : Option SizeLin :=
  match atomFact facts hi, placeFact facts p with
  | some a, some b => some (if !a.isConst && b.isConst then b else a)
  | some a, none => some a
  | none, b => b

/-- Whether an assignment of a place may leave the size of every known cell as it was: the place
is not a known variable and not behind a reference, so it is either an unknown variable or a part
of a value, whose size an assignment keeps. -/
@[expose] public def placeKeeps (facts : Facts) : Place → Bool
  | .var i => (facts.getD i none).isNone
  | .field .. | .index .. => true
  | .deref _ => false

mutual
/-- Whether a run of a term keeps the facts: it passes no call anything exclusive, so that no
call writes a cell back, and replaces no known cell's value as a whole. -/
@[expose] public def Exp.keeps (facts : Facts) : Exp → Bool
  | .call _ sig _ => sig.params.all (!·.isExclusive)
  | .assign p rhs => placeKeeps facts p && rhs.keeps facts
  | .letIn _ bound body => bound.keeps facts && body.keeps (none :: facts)
  | .seq first second => first.keeps facts && second.keeps facts
  | .ite _ thenBranch elseBranch => thenBranch.keeps facts && elseBranch.keeps facts
  | .matchEnum _ arms => arms.keeps (none :: facts)
  | .switch _ _ arms dflt => arms.keeps facts && dflt.keeps facts
  | .loop _ _ _ _ body => body.keeps (none :: facts)
  | .atom _ | .bin .. | .checked .. | .un .. | .read _ | .borrow .. | .borrow2 .. | .slice .. |
    .len _ | .mk .. | .ctor .. | .brk | .cont | .ret _ => true
/-- Whether a run of every arm keeps the facts. -/
@[expose] public def ExpList.keeps (facts : Facts) : ExpList → Bool
  | .nil => true
  | .cons arm rest => arm.keeps facts && rest.keeps facts
end

/-- The facts that hold after a term that may not keep them: all of them when it keeps them, and
none otherwise. -/
@[expose] public def Facts.after (facts : Facts) (e : Exp) : Facts :=
  if e.keeps facts then facts else []

/-- The fact a variable bound to a term starts with: what is known of an atom, of `x` for the
length of `x`, of a slice from its upper end or base place, of an array's constructor, through
nested `let` or sequential blocks, or of the join of both branches of a conditional. -/
@[expose] public def factOf (facts : Facts) : Exp → Option SizeLin
  | .atom a => atomFact facts a
  | .len (.var j) => facts.getD j none
  | .slice _ p _ hi => sliceFact facts p hi
  | .mk (.arr _ _) args => some (.ofNat args.length)
  | .letIn _ bound body =>
    let bFact := factOf facts bound
    let kept := if body.keeps [bFact] then bFact else none
    factOf (kept :: Facts.after facts bound) body
  | .seq first second => factOf (Facts.after facts first) second
  | .ite _ th el =>
    match factOf facts th, factOf facts el with
    | some a, some b => some (SizeLin.join a b)
    | _, _ => none
  | _ => none

/-- The guard that starts the body of a loop `for i in lo...<min e n`: leave the loop when the
snapshot of `e`, variable `snapshot` outside the loop, is at most the counter. -/
@[expose] public def guardTerm (ty : Scalar) (snapshot : Nat) : Exp :=
  .letIn (.scalar .bool) (.bin .le ty (.var (snapshot + 1)) (.var 0))
    (.ite (.var 0) .brk (.atom .unit))

/-- The snapshot a loop body's guard compares the counter with, when the body starts with
`guardTerm` at an unsigned type. -/
@[expose] public def guardSnapshot? : Exp → Option Nat
  |
  .seq
      (.letIn (.scalar .bool) (.bin .le ty (.var (snapshot + 1)) (.var 0))
        (.ite (.var 0) .brk (.atom .unit)))
      _ =>
    if ty.signed then none else some snapshot
  | _ => none

/-- What bounds a loop's upper bound `hi`, when `hi` is a known variable. -/
@[expose] public def knownBound (facts : Facts) : Atom → Option SizeLin
  | .var j => facts.getD j none
  | .lit .. | .unit => none

/-- What bounds the snapshot at which a loop's body leaves, when the body starts with `guardTerm`
at a known snapshot and keeps the facts, so that the snapshot keeps its fact at every iteration. -/
@[expose] public def guardedBound (facts : Facts) (body : Exp) : Option SizeLin :=
  (guardSnapshot? body).bind fun snapshot =>
    if body.keeps (none :: facts) then facts.getD snapshot none else none

/-- The bound on the steps of a loop with upper bound `hi`, static bound `limit` and body `body`,
whose body's steps are within `bodyBound`: the argument's size times the body when `hi` is a known
variable or the body starts by leaving at a known snapshot and the body's bound does not grow with
the sizes, and the static bound times the body otherwise. -/
@[expose] public def loopSized (facts : Facts) (hi : Atom) (limit : Nat) (body : Exp) (bodyBound : SizeLin) :
    SizeLin :=
  match bodyBound.isConst, knownBound facts hi, guardedBound facts body with
  | true, some b, _ => .plus 1 (.scale bodyBound.const b)
  | true, none, some b => .plus (1 + bodyBound.const) (.scale bodyBound.const b)
  | _, _, _ => .plus 1 (.scale limit bodyBound)

/-- The fact of the variable a `let` binds to `bound` for its body: `factOf`, when the body keeps
it, so that a variable the body assigns is not known and its assignments keep the other facts. -/
@[expose] public def letFact (facts : Facts) (bound body : Exp) : Option SizeLin :=
  if body.keeps [factOf facts bound] then factOf facts bound else none

mutual
/-- The bound on the steps of a run of a term, as a linear function in the sizes of the arguments,
from a store of which `facts` holds. -/
@[expose] public def Exp.sized (facts : Facts) : Exp → SizeLin
  | .letIn _ bound body =>
    .plus 1
      (.add (bound.sized facts) (body.sized (letFact facts bound body :: Facts.after facts bound)))
  | .assign _ rhs => .plus 1 (rhs.sized facts)
  | .seq first second => .plus 1 (.add (first.sized facts) (second.sized (Facts.after facts first)))
  | .ite _ thenBranch elseBranch =>
    .plus 1 (.join (thenBranch.sized facts) (elseBranch.sized facts))
  | .matchEnum _ arms => .plus 1 (arms.sized (none :: facts))
  | .switch _ _ arms dflt => .plus 1 (.join (arms.sized facts) (dflt.sized facts))
  | .loop _ _ hi limit body =>
    loopSized facts hi limit body (body.sized (Facts.after (none :: facts) body))
  | .atom _ | .bin .. | .checked .. | .un .. | .read _ | .borrow .. | .borrow2 .. | .slice .. |
    .len _ | .mk .. | .ctor .. | .call .. | .brk | .cont | .ret _ => .ofNat 1
/-- The largest bound of the arms of a list. -/
@[expose] public def ExpList.sized (facts : Facts) : ExpList → SizeLin
  | .nil => .ofNat 0
  | .cons arm rest => .join (arm.sized facts) (rest.sized facts)
end

/-- The facts at a function's entry: each parameter's cell is no larger than its argument. The
last parameter is variable 0. -/
@[expose] public def entryFacts (params : Nat) : Facts :=
  (List.range params).reverse.map fun k => some (.single k 1)

/-- The bound on the steps of a run of a function's body, as a linear function in the sizes of its
arguments. -/
@[expose] public def Fn.sized (f : Fn) : SizeLin :=
  f.body.sized (entryFacts f.sig.params.length)

end Millipede.Core
