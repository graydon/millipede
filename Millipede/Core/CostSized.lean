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
size or their structure fields' sizes, which `FieldFacts` records (with `Facts` as the leaf-only
projection). A parameter's cell is no larger than its argument. A variable bound to a literal is
no larger than the literal; one bound to a known variable, a field read, a length, a slice, an
array or structure constructor, an unsigned arithmetic or conversion operation, a nested `let`, a
sequence, or a conditional inherits a sound bound. A loop whose upper bound is a known variable
runs at most that many times, and so does a loop whose body starts by leaving when its counter
reaches a known variable, which is how `for i in 0...<min s.len n` is written. A variable bound to
a known one drops whichever fields or leaf bound its scope overwrites, so that its assignments
keep the other facts. Otherwise a loop counts its static bound, as `Exp.stepBound` does. A loop
whose body itself grows with the sizes still uses a known constant iteration bound when smaller
than the static bound, and counts its static bound otherwise so the bound stays linear.

`RefInfos` tracks which variables hold safe references or slices (pointing to entry target cells,
unknown cells, known-leaf elements, or local arrays) and which hold local arrays. A fact about a
variable survives a term that never overwrites that variable or its tracked fields, which
`Exp.keepsField` checks (and `Exp.keeps` for leaf-only `Facts`): exclusive call arguments must be
safe references or slices, and assignments must target safe places or elements/fields when only
leaf facts are held. `afterPair` retains whichever facts and reference info survive a term.

`Exp.eval_keeps_facts` proves that a term passing `Exp.keeps` keeps `Facts`, and
`Fn.steps_le_sized` proves that a function body's steps from its entry cells stay within
`Fn.sized`.
-/

namespace Millipede.Core

/-! ## Linear functions in the sizes of the arguments -/

/-- The sum of the products of two lists of numbers, element by element. -/
@[expose]
public def dotNat : List Nat → List Nat → Nat
  | c :: cs, s :: ss => c * s + dotNat cs ss
  | _, _ => 0

/-- Two lists of numbers joined element by element, the longer list's tail kept as it is. -/
@[expose]
public def zipNat (f : Nat → Nat → Nat) : List Nat → List Nat → List Nat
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
  deriving @[expose]DecidableEq, Repr, Inhabited

namespace SizeLin

/-- The value of the function at the sizes `sizes` of the arguments. -/
@[expose]
public def eval (b : SizeLin) (sizes : List Nat) : Nat :=
  b.const + dotNat b.perArg sizes

/-- The constant function. -/
@[expose]
public def ofNat (n : Nat) : SizeLin :=
  ⟨n, []⟩

/-- The function `n` more than `b`. -/
@[expose]
public def plus (n : Nat) (b : SizeLin) : SizeLin :=
  { b with const := n + b.const }

/-- The sum of two functions. -/
@[expose]
public def add (a b : SizeLin) : SizeLin :=
  ⟨a.const + b.const, zipNat (· + ·) a.perArg b.perArg⟩

/-- A function at least each of two, coefficient by coefficient. -/
@[expose]
public def join (a b : SizeLin) : SizeLin :=
  ⟨max a.const b.const, zipNat max a.perArg b.perArg⟩

/-- A function times a number. -/
@[expose]
public def scale (n : Nat) (b : SizeLin) : SizeLin :=
  ⟨n * b.const, b.perArg.map (n * ·)⟩

/-- The function `c` times the size of argument `k`. -/
@[expose]
public def single (k c : Nat) : SizeLin :=
  ⟨0, List.replicate k 0 ++ [c]⟩

/-- Whether the function does not depend on the sizes. -/
@[expose]
public def isConst (b : SizeLin) : Bool :=
  b.perArg.all (· == 0)

end SizeLin

private theorem dotNat_zipNat_add :
    ∀ (a b s : List Nat), dotNat (zipNat (· + ·) a b) s = dotNat a s + dotNat b s
  | a :: as, b :: bs, x :: xs => by
    simp only [zipNat, dotNat, dotNat_zipNat_add as bs xs, Nat.add_mul]
    omega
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
    simp only [zipNat, dotNat]
    omega
  | [], b, s => by cases b <;> simp [zipNat, dotNat]
  | a :: as, [], s => by simp [zipNat, dotNat]
  | a :: as, b :: bs, [] => by simp [zipNat, dotNat]

private theorem dotNat_map_mul (n : Nat) :
    ∀ (a s : List Nat), dotNat (a.map (n * ·)) s = n * dotNat a s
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
public theorem eval_ofNat (n : Nat) (s : List Nat) : (ofNat n).eval s = n := by
  simp [eval, ofNat, dotNat]

@[simp]
public theorem eval_plus (n : Nat) (b : SizeLin) (s : List Nat) :
    (plus n b).eval s = n + b.eval s := by
  simp only [eval, plus]
  omega

@[simp]
public theorem eval_add (a b : SizeLin) (s : List Nat) :
    (add a b).eval s = a.eval s + b.eval s := by
  simp only [eval, add, dotNat_zipNat_add]
  omega

public theorem le_eval_join (a b : SizeLin) (s : List Nat) :
    a.eval s ≤ (join a b).eval s ∧ b.eval s ≤ (join a b).eval s := by
  have := dotNat_le_zipNat_max a.perArg b.perArg s
  simp only [eval, join]
  omega

@[simp]
public theorem eval_scale (n : Nat) (b : SizeLin) (s : List Nat) :
    (scale n b).eval s = n * b.eval s := by simp [eval, scale, dotNat_map_mul, Nat.mul_add]

@[simp]
public theorem eval_single (k c : Nat) (s : List Nat) : (single k c).eval s = c * s.getD k 0 := by
  simp [eval, single, dotNat_replicate_append]

public theorem eval_isConst {b : SizeLin} (h : b.isConst = true) (s : List Nat) :
    b.eval s = b.const := by simp [eval, dotNat_const _ _ h]

end SizeLin

/-! ## Sizes and facts -/

/-- The size of a value: its number when it is a scalar, its length when it is an array, a
structure or a slice, and zero otherwise. -/
@[expose]
public def Val.size : Val → Nat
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
@[expose]
public def FactsHold (ok : SizeLin → Val → Prop) (facts : Facts) (cells : List Val) : Prop :=
  ∀ (i : Nat) (b : SizeLin) (v : Val), facts[i]? = some (some b) → cells[i]? = some v → ok b v

/-- What is known of the size of an atom's value: a known variable's fact and a literal's number. -/
@[expose]
public def atomFact (facts : Facts) : Atom → Option SizeLin
  | .var j => facts.getD j none
  | .lit _ n => some (.ofNat n)
  | .unit => none

/-- The fact on the length of the place `p` held in `facts`, when `p` is a variable. -/
@[expose]
public def placeFact (facts : Facts) : Place → Option SizeLin
  | .var j => facts.getD j none
  | _ => none

/-- The fact on a slice from its upper bound's atom fact and its base place's fact. -/
@[expose]
public def sliceBoundOf (hiFact baseFact : Option SizeLin) : Option SizeLin :=
  match hiFact, baseFact with
  | some a, some b => some (if !a.isConst && b.isConst then b else a)
  | some a, none => some a
  | none, b => b

/-- The fact on a slice taken from `p` up to `hi`: the upper bound's atom fact when constant
or when `p` has no constant fact, and otherwise `p`'s constant or fallback fact. -/
@[expose]
public def sliceFact (facts : Facts) (p : Place) (hi : Atom) : Option SizeLin :=
  sliceBoundOf (atomFact facts hi) (placeFact facts p)

/-- What the analysis knows of a cell's size or its fields' sizes: either a bound on the
value's size, or a list of facts for the fields of a structure. This is data. -/
public inductive FieldFact where
  /-- a bound on the value's size, or `none` when unknown -/
  | leaf (bound : Option SizeLin)
  /-- bounds on the fields of a structure, in field order -/
  | fields (fs : List FieldFact)
  deriving Repr, Inhabited

/-- The facts on the fields of the cells of a store, innermost first. -/
public abbrev FieldFacts :=
  List FieldFact

/-- What the analysis knows about the reference or array shape of a cell. This is data. -/
public inductive RefInfo where
  /-- arbitrary value, safe to overwrite when its `FieldFact` allows -/
  | unknown
  /-- a `.ref` or `.slice` whose target is a safe path; survives any `FieldFact` push -/
  | safeRef
  /-- a local `.agg` array, safe to slice exclusively -/
  | localArr
  deriving @[expose]DecidableEq, Repr, Inhabited

/-- Per-cell reference and array shape facts, innermost first. -/
public abbrev RefInfos :=
  List RefInfo

namespace FieldFact

/-- The scalar or length bound at the root of a `FieldFact`, if it is a leaf. -/
@[expose]
public def bound? : FieldFact → Option SizeLin
  | .leaf b => b
  | .fields _ => none

/-- Whether a `FieldFact` is a leaf rather than a structure's fields. -/
@[expose]
public def isLeaf : FieldFact → Bool
  | .leaf _ => true
  | .fields _ => false

/-- The `FieldFact` of field `k` of a structure, or `.leaf none` when unknown. -/
@[expose]
public def proj (k : Nat) : FieldFact → FieldFact
  | .fields fs => fs.getD k (.leaf none)
  | .leaf _ => .leaf none

mutual
/-- A `FieldFact` at least each of two, field by field. -/
@[expose]
public def join : FieldFact → FieldFact → FieldFact
  | .leaf (some a), .leaf (some b) => .leaf (some (SizeLin.join a b))
  | .fields as, .fields bs => .fields (joinList as bs)
  | _, _ => .leaf none
/-- Join two lists of field facts, field by field. -/
@[expose]
public def joinList : List FieldFact → List FieldFact → List FieldFact
  | a :: as, b :: bs => join a b :: joinList as bs
  | _, _ => []
end

/-- Whether a `FieldFact` asserts nothing. -/
@[expose]
public def isNone : FieldFact → Bool
  | .leaf none => true
  | _ => false

/-- Whether writing a value at selector `sel` preserves what this `FieldFact` asserts. -/
@[expose]
public def keepsAt : FieldFact → List Nat → Bool
  | .leaf none, _ => true
  | .leaf (some _), _ :: _ => true
  | .leaf (some _), [] => false
  | .fields fs, k :: rest => (fs.getD k (.leaf none)).keepsAt rest
  | .fields _, [] => false

end FieldFact

/-- The `FieldFact` of a place `p` held in `ff`, following field projections. -/
@[expose]
public def placeFieldFact (ff : FieldFacts) : Place → FieldFact
  | .var j => ff.getD j (.leaf none)
  | .field base k => (placeFieldFact ff base).proj k
  | _ => .leaf none

/-- The `FieldFact` of an atom's value: a known variable's fact and a literal's number. -/
@[expose]
public def atomFieldFact (ff : FieldFacts) : Atom → FieldFact
  | .var j => ff.getD j (.leaf none)
  | .lit _ n => .leaf (some (.ofNat n))
  | .unit => .leaf none

/-- The root variable and field selector of a place made only of `.var` and `.field`. -/
@[expose]
public def placeRootSel? : Place → Option (Nat × List Nat)
  | .var j => some (j, [])
  | .field base k => (placeRootSel? base).map fun (j, sel) => (j, sel ++ [k])
  | _ => none

/-- Whether a place always resolves to a safe path that survives any `FieldFact` push. -/
@[expose]
public def placeCleanSafe (info : RefInfos) (ff : FieldFacts) : Place → Bool
  | .var i => (ff.getD i (.leaf none)).keepsAt [] && info.getD i .unknown == .unknown
  | .field base k =>
    placeCleanSafe info ff base ||
      match placeRootSel? (.field base k) with
      | some (i, sel) => (ff.getD i (.leaf none)).keepsAt sel && info.getD i .unknown != .safeRef
      | none => false
  | .index (.var i) _ =>
    match info.getD i .unknown with
    | .safeRef => true
    | .localArr => (ff.getD i (.leaf none)).isLeaf
    | .unknown => false
  | .index _ _ => false
  | .deref (.var i) => info.getD i .unknown == .safeRef
  | .deref _ => false

/-- Whether an assignment of a place leaves every known `FieldFact` and `.safeRef` cell intact. -/
@[expose]
public def placeKeepsField (info : RefInfos) (ff : FieldFacts) (p : Place) : Bool :=
  placeCleanSafe info ff p ||
    match p with
    | .field _ _ | .index _ _ => ff.all (·.isLeaf)
    | _ => false

/-- Whether a call's exclusive parameters are all passed variables marked `.safeRef`. -/
@[expose]
public def callKeeps (info : RefInfos) : List Ty → List Atom → Bool
  | ty :: tys, a :: as =>
    (!ty.isExclusive ||
        match a with
        | .var j => info.getD j .unknown == .safeRef
        | _ => false) &&
      callKeeps info tys as
  | _, _ => true

/-- The `RefInfo` of a value produced by a `let`-bound expression. -/
@[expose]
public def letRefInfo (info : RefInfos) (ff : FieldFacts) : Exp → RefInfo
  | .borrow _ p => if placeCleanSafe info ff p then .safeRef else .unknown
  | .slice _ (.var j) _ _ =>
    match info.getD j .unknown with
    | .safeRef => .safeRef
    | .localArr => if (ff.getD j (.leaf none)).keepsAt [] then .safeRef else .unknown
    | .unknown => .unknown
  | .atom (.var j) => info.getD j .unknown
  | .mk (.arr _ _) _ => .localArr
  | _ => .unknown

mutual
/-- Whether a run of a term keeps the field facts: every exclusive call argument is `.safeRef`,
and no assignment overwrites a known cell, known struct field, or `.safeRef` cell. -/
@[expose]
public def Exp.keepsField (info : RefInfos) (ff : FieldFacts) : Exp → Bool
  | .call _ sig args => callKeeps info sig.params args
  | .assign p rhs => placeKeepsField info ff p && rhs.keepsField info ff
  | .letIn _ bound body =>
    bound.keepsField info ff &&
      body.keepsField (letRefInfo info ff bound :: info) (.leaf none :: ff)
  | .seq first second => first.keepsField info ff && second.keepsField info ff
  | .ite _ thenBranch elseBranch => thenBranch.keepsField info ff && elseBranch.keepsField info ff
  | .matchEnum _ arms => arms.keepsField (.unknown :: info) (.leaf none :: ff)
  | .switch _ _ arms dflt => arms.keepsField info ff && dflt.keepsField info ff
  | .loop _ _ _ _ body => body.keepsField (.unknown :: info) (.leaf none :: ff)
  | .atom _ | .bin .. | .checked .. | .un .. | .read _ | .borrow .. | .borrow2 .. | .slice .. |
    .len _ | .mk .. | .ctor .. | .brk | .cont | .ret _ => true
/-- Whether a run of every arm keeps the field facts. -/
@[expose]
public def ExpList.keepsField (info : RefInfos) (ff : FieldFacts) : ExpList → Bool
  | .nil => true
  | .cons arm rest => arm.keepsField info ff && rest.keepsField info ff
end

/-- Whether a run of a term keeps the facts: it passes no call anything exclusive, so that no
call writes a cell back, and replaces no known cell's value as a whole. -/
@[expose]
public def Exp.keeps (facts : Facts) (e : Exp) : Bool :=
  e.keepsField [] (facts.map FieldFact.leaf)

/-- The `RefInfos` and `FieldFacts` kept across a term `e`. When `e` keeps all of `(info, ff)`,
both are returned unchanged; otherwise each entry of `ff` that `e` preserves is kept, together
with `info` when `e` keeps it. -/
@[expose]
public def afterPair (info : RefInfos) (ff : FieldFacts) (e : Exp) : RefInfos × FieldFacts :=
  if e.keepsField info ff then (info, ff)
  else
    let ff' :=
      ff.mapIdx fun k fk =>
        if fk.isNone then .leaf none
        else if e.keepsField info (List.replicate k (.leaf none) ++ [fk]) then fk else .leaf none
    if e.keepsField info ff' then (info, ff')
    else if e.keepsField [] ff' then ([], ff') else ([], [])

/-- The facts that hold after a term that may not keep them: all of them when it keeps them, and
none otherwise. -/
@[expose]
public def Facts.after (facts : Facts) (e : Exp) : Facts :=
  if e.keeps facts then facts else []

/-- The fact a variable bound to a term starts with: what is known of an atom, of `x` for the
length of `x`, of a slice from its upper end or base place, of an array's constructor, through
nested `let` or sequential blocks, or of the join of both branches of a conditional. -/
@[expose]
public def factOf (facts : Facts) : Exp → Option SizeLin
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

/-- Bound on the value of an unsigned binary operation from bounds on its operands. -/
@[expose]
public def binFact (op : BinOp) (ty : Scalar) (lhs rhs : Option SizeLin) : Option SizeLin :=
  if ty.signed then none
  else
    match op with
    | .sub | .div | .shr => lhs
    | .mod | .band => sliceBoundOf lhs rhs
    | .add | .addW =>
      match lhs, rhs with
      | some a, some b => some (SizeLin.add a b)
      | _, _ => none
    | .mul | .mulW =>
      match lhs, rhs with
      | some a, some b =>
        if a.isConst then some (SizeLin.scale a.const b)
        else if b.isConst then some (SizeLin.scale b.const a) else none
      | _, _ => none
    | _ => none

/-- Bound on the value of an unsigned unary conversion from a bound on its operand. -/
@[expose]
public def unFact (op : UnOp) (ty : Scalar) (arg : Option SizeLin) : Option SizeLin :=
  match op with
  | .toU64 | .toU8 | .toUsize => arg
  | .toU8W =>
    match arg with
    | some a => some (if a.isConst && a.const ≤ 255 then a else .ofNat 255)
    | none => some (.ofNat 255)
  | .conv target => if !ty.signed && !target.signed then arg else none
  | _ => none

/-- Keep the parts of `bf` (newly bound variable 0) that `body` preserves under `s1`. -/
@[expose]
public def keepBoundFact (s1 : RefInfos) (body : Exp) (bf : FieldFact) : FieldFact :=
  if body.keepsField s1 [bf] then bf
  else
    match bf with
    | .fields fs =>
      let fs' :=
        fs.mapIdx fun k fk =>
          if fk.isNone then .leaf none
          else
            let probe := FieldFact.fields (List.replicate k (.leaf none) ++ [fk])
            if body.keepsField s1 [probe] then fk else .leaf none
      if fs'.all (·.isNone) then .leaf none
      else if body.keepsField s1 [.fields fs'] then .fields fs' else .leaf none
    | .leaf _ => .leaf none

/-- The `FieldFact` a variable bound to a term starts with, propagating bounds through structure
constructors, field reads, lengths, slices, unsigned arithmetic and conversions, `let`s,
sequences, and conditionals. -/
@[expose]
public def fieldFactOf (info : RefInfos) (ff : FieldFacts) : Exp → FieldFact
  | .atom a => atomFieldFact ff a
  | .bin op ty lhs rhs =>
    .leaf (binFact op ty (atomFieldFact ff lhs).bound? (atomFieldFact ff rhs).bound?)
  | .un op ty arg => .leaf (unFact op ty (atomFieldFact ff arg).bound?)
  | .read p => placeFieldFact ff p
  | .len p => .leaf (placeFieldFact ff p).bound?
  | .slice _ p _ hi =>
    .leaf (sliceBoundOf (atomFieldFact ff hi).bound? (placeFieldFact ff p).bound?)
  | .mk (.arr _ _) args => .leaf (some (.ofNat args.length))
  | .mk (.struct _ _) args => .fields (args.map (atomFieldFact ff))
  | .letIn _ bound body =>
    let bf := fieldFactOf info ff bound
    let p := afterPair info ff bound
    let info2 := letRefInfo info ff bound :: p.1
    let kept := keepBoundFact info2 body bf
    fieldFactOf info2 (kept :: p.2) body
  | .seq first second =>
    let p := afterPair info ff first
    fieldFactOf p.1 p.2 second
  | .ite _ th el => FieldFact.join (fieldFactOf info ff th) (fieldFactOf info ff el)
  | _ => .leaf none

/-- The guard that starts the body of a loop `for i in lo...<min e n`: leave the loop when the
snapshot of `e`, variable `snapshot` outside the loop, is at most the counter. -/
@[expose]
public def guardTerm (ty : Scalar) (snapshot : Nat) : Exp :=
  .letIn (.scalar .bool) (.bin .le ty (.var (snapshot + 1)) (.var 0))
    (.ite (.var 0) .brk (.atom .unit))

/-- The snapshot a loop body's guard compares the counter with, when the body starts with
`guardTerm` at an unsigned type. -/
@[expose]
public def guardSnapshot? : Exp → Option Nat
  |
  .seq
      (.letIn (.scalar .bool) (.bin .le ty (.var (snapshot + 1)) (.var 0))
        (.ite (.var 0) .brk (.atom .unit)))
      _ =>
    if ty.signed then none else some snapshot
  | _ => none

/-- `FieldFacts` that track only variable `snapshot` with bound `b`. -/
@[expose]
public def onlyFieldFact (snapshot : Nat) (b : SizeLin) : FieldFacts :=
  List.replicate snapshot (.leaf none) ++ [.leaf (some b)]

/-- What bounds the snapshot at which a loop's body leaves, when the body starts with `guardTerm`
at a known snapshot and keeps that snapshot's fact at every iteration. -/
@[expose]
public def guardedBoundField (info : RefInfos) (ff : FieldFacts) (body : Exp) : Option SizeLin :=
  (guardSnapshot? body).bind fun snapshot =>
    ((ff.getD snapshot (.leaf none)).bound?).bind fun b =>
      if body.keepsField (.unknown :: info) (.leaf none :: onlyFieldFact snapshot b) then some b
      else none

/-- The bound on the steps of a loop from an optional variable upper bound, optional guarded
snapshot bound, static bound `limit`, and body bound `bodyBound`. -/
@[expose]
public def loopBoundOf (hiBound guarded : Option SizeLin) (limit : Nat) (bodyBound : SizeLin) :
    SizeLin :=
  match bodyBound.isConst, hiBound, guarded with
  | true, some b, _ => .plus 1 (.scale bodyBound.const b)
  | true, none, some b => .plus (1 + bodyBound.const) (.scale bodyBound.const b)
  | false, some b, _ =>
    if b.isConst && b.const < limit then .plus 1 (.scale b.const bodyBound)
    else .plus 1 (.scale limit bodyBound)
  | false, none, some b =>
    if b.isConst && b.const + 1 < limit then .plus 1 (.scale (b.const + 1) bodyBound)
    else .plus 1 (.scale limit bodyBound)
  | _, _, _ => .plus 1 (.scale limit bodyBound)

/-- The fact of the variable a `let` binds to `bound` for its body: `factOf`, when the body keeps
it, so that a variable the body assigns is not known and its assignments keep the other facts. -/
@[expose]
public def letFact (facts : Facts) (bound body : Exp) : Option SizeLin :=
  if body.keeps [factOf facts bound] then factOf facts bound else none

/-- The `FieldFact` of the variable a `let` binds to `bound` for its body. -/
@[expose]
public def letFieldFact (info : RefInfos) (ff : FieldFacts) (bound body : Exp) : FieldFact :=
  keepBoundFact (letRefInfo info ff bound :: (afterPair info ff bound).1) body
    (fieldFactOf info ff bound)

mutual
/-- The bound on the steps of a run of a term, as a linear function in the sizes of the arguments,
from a store of which `ff` and `info` hold. -/
@[expose]
public def Exp.sizedField (info : RefInfos) (ff : FieldFacts) : Exp → SizeLin
  | .letIn _ bound body =>
    let lf := letFieldFact info ff bound body
    let p := afterPair info ff bound
    .plus 1
      (.add (bound.sizedField info ff)
        (body.sizedField (letRefInfo info ff bound :: p.1) (lf :: p.2)))
  | .assign _ rhs => .plus 1 (rhs.sizedField info ff)
  | .seq first second =>
    let p := afterPair info ff first
    .plus 1 (.add (first.sizedField info ff) (second.sizedField p.1 p.2))
  | .ite _ thenBranch elseBranch =>
    .plus 1 (.join (thenBranch.sizedField info ff) (elseBranch.sizedField info ff))
  | .matchEnum _ arms => .plus 1 (arms.sizedField (.unknown :: info) (.leaf none :: ff))
  | .switch _ _ arms dflt => .plus 1 (.join (arms.sizedField info ff) (dflt.sizedField info ff))
  | .loop _ _ hi limit body =>
    let hiBound :=
      match hi with
      | .var j => (ff.getD j (.leaf none)).bound?
      | _ => none
    let p := afterPair (.unknown :: info) (.leaf none :: ff) body
    loopBoundOf hiBound (guardedBoundField info ff body) limit (body.sizedField p.1 p.2)
  | .atom _ | .bin .. | .checked .. | .un .. | .read _ | .borrow .. | .borrow2 .. | .slice .. |
    .len _ | .mk .. | .ctor .. | .call .. | .brk | .cont | .ret _ => .ofNat 1
/-- The largest bound of the arms of a list. -/
@[expose]
public def ExpList.sizedField (info : RefInfos) (ff : FieldFacts) : ExpList → SizeLin
  | .nil => .ofNat 0
  | .cons arm rest => .join (arm.sizedField info ff) (rest.sizedField info ff)
end

/-- The bound on the steps of a run of a term, as a linear function in the sizes of the arguments,
from a store of which `facts` holds. -/
@[expose]
public def Exp.sized (facts : Facts) (e : Exp) : SizeLin :=
  e.sizedField [] (facts.map FieldFact.leaf)

/-- The facts at a function's entry: each parameter's cell is no larger than its argument. The
last parameter is variable 0. -/
@[expose]
public def entryFacts (params : Nat) : Facts :=
  (List.range params).reverse.map fun k => some (.single k 1)

/-- The `RefInfos` at a function's entry: each reference or slice parameter points to its target
cell, disjoint from all parameter and local cells. -/
@[expose]
public def entryRefInfos (tys : List Ty) : RefInfos :=
  tys.reverse.map fun ty => if ty.isByRef then .safeRef else .unknown

/-- The bound on the steps of a run of a function's body, as a linear function in the sizes of its
arguments. -/
@[expose]
public def Fn.sized (f : Fn) : SizeLin :=
  f.body.sizedField (entryRefInfos f.sig.params)
    ((entryFacts f.sig.params.length).map FieldFact.leaf)

end Millipede.Core
