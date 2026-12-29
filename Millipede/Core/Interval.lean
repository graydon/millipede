module

public import Millipede.Core.Contract

/-!
# Interval analysis

An interval analysis over Core terms, which proves a function safe when the facts it needs are
ranges of numbers known from the term itself, such as an index that stays below an array's length
in a loop with constant bounds. Its soundness, `Exp.check_sound`, is proved once for every term,
and `Fn.safe_of_check` turns a successful analysis of a function into a proof of `Fn.Safe`.

The analysis gives each variable an abstract value, which is a range of numbers of a scalar type,
an array of known length or nothing known. It runs over a term once, and it succeeds only when it
can show that every obligation of the term holds. A variable that the term assigns keeps the
whole range of its type, so a range never needs to be widened around a loop. The analysis covers
atoms, arithmetic, conversions, reads and writes of variables and of array elements, `let`,
sequences, `if`, loops, `break`, `continue` and `return`, and fails on any other term, among them
calls, references and `match`.

The ranges do not depend on the width of a word: a `usize` operation is accepted only when its
result is below `2^32`, the size on every target, and a conversion to `usize` only when its
operand is at most `2^32 - 1`. A range of a signed type is a range of two's-complement patterns, so
a signed operation or conversion is analysed only on numbers below `Scalar.natBound`, which stand
for themselves.
-/

namespace Millipede.Core

/-- What the analysis knows of a value. This is data the analysis computes with. -/
public inductive AVal where
  /-- nothing -/
  | top
  /-- a scalar of type `ty` whose number lies between `lo` and `hi` -/
  | range (ty : Scalar) (lo hi : Nat)
  /-- an aggregate of `len` fields or elements, each a scalar of type `elem` when that is given -/
  | arr (elem : Option Scalar) (len : Nat)
  deriving @[expose]DecidableEq, Repr, Inhabited

/-- The size of a scalar type on every target: `2^32` for a `usize`, the smaller of its sizes. -/
@[expose]
public def Scalar.minSize : Scalar → Nat
  | .u64 | .i64 => 2 ^ 64
  | .u8 => 256
  | .bool => 2
  | .usize | .u32 | .i32 => 2 ^ 32

/-- The largest number of a scalar type on any target. -/
@[expose]
public def Scalar.maxAll : Scalar → Nat
  | .u64 => 2 ^ 64 - 1
  | .u8 => 255
  | .bool => 1
  | .usize | .i64 => 2 ^ 64 - 1
  | .u32 | .i32 => 2 ^ 32 - 1

/-- The bound below which a number of a scalar type stands for itself as an integer on every
target: half the size of a signed type, and the size on every target of an unsigned one. -/
@[expose]
public def Scalar.natBound : Scalar → Nat
  | .i64 => 9223372036854775808
  | .i32 => 2147483648
  | s => s.minSize

/-- The size of a scalar type on every target is at most its size on any one. -/
private theorem Scalar.minSize_le (width : Width) (s : Scalar) : s.minSize ≤ s.size width := by
  cases s <;> try exact Nat.le_refl _
  rcases width.valid with h | h <;> simp only [Scalar.minSize, Scalar.size, h, Nat.le_refl]
  decide

/-- A number below the size of its type on some target is at most the type's largest number. -/
private theorem Scalar.lt_size_le_maxAll (width : Width) (s : Scalar) (n : Nat)
    (h : n < s.size width) : n ≤ s.maxAll := by
  rcases width.valid with hw | hw <;> cases s <;>
    simp only [Scalar.maxAll, Scalar.size, hw] at h ⊢ <;>
    omega

/-- A number below a type's `natBound` is below its size. -/
private theorem Scalar.lt_size_of_lt (width : Width) {s : Scalar} {n : Nat} (h : n < s.natBound) :
    n < s.size width := by
  have := Scalar.minSize_le width s
  cases s <;> simp only [Scalar.natBound, Scalar.minSize] at * <;> omega

/-- A number below a type's `natBound` stands for itself. -/
private theorem Scalar.toInt_of_lt (width : Width) {s : Scalar} {n : Nat} (h : n < s.natBound) :
    s.toInt width n = n := by
  cases s <;>
    simp only [Scalar.toInt, Scalar.signed, Scalar.size, Scalar.natBound, Bool.false_and,
      Bool.true_and, Bool.false_eq_true, ↓reduceIte] at h ⊢
  all_goals
    rw [ite_eq_right_iff]
    intro c
    have := of_decide_eq_true c
    simp only [Nat.reducePow] at h this
    omega

/-- An integer that is a number below a type's `natBound` fits the type, as that number. -/
private theorem Scalar.fits_ofInt_of_lt (width : Width) {s : Scalar} {n : Nat}
    (h : n < s.natBound) : s.fits width n = true ∧ s.ofInt width n = n := by
  have lt := Scalar.lt_size_of_lt width h
  refine ⟨?_, ?_⟩
  · cases hs : s.signed
    · simp only [Scalar.fits, Scalar.minInt, Scalar.maxInt, hs, Bool.false_eq_true, ↓reduceIte,
        decide_eq_true_eq]
      omega
    · rcases Scalar.signed_cases hs with rfl | rfl <;>
        simp only [Scalar.fits_i64, Scalar.fits_i32, Scalar.natBound, decide_eq_true_eq] at h ⊢ <;>
        omega
  · simp only [Scalar.ofInt]
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast lt)]
    rfl

/-- Whether an element is a scalar of a type, when a type is given. -/
@[expose]
public def AVal.ElemHolds (width : Width) : Option Scalar → Val → Prop
  | some s, v => ∃ n, v = .scalar s n ∧ n < s.size width
  | none, _ => True

/-- A value is described by an abstract value. -/
@[expose]
public def AVal.Holds (width : Width) : AVal → Val → Prop
  | .top, _ => True
  | .range ty lo hi, v => ∃ n, v = .scalar ty n ∧ lo ≤ n ∧ n ≤ hi ∧ n < ty.size width
  | .arr elem len, v =>
    ∃ elems, v = .agg elems ∧ elems.length = len ∧ ∀ x ∈ elems, AVal.ElemHolds width elem x

/-- The abstract value of an element of an array whose elements are of type `elem`. -/
@[expose]
public def AVal.ofElem : Option Scalar → AVal
  | some s => .range s 0 s.maxAll
  | none => .top

/-- Whether everything one abstract value describes is described by another. -/
@[expose]
public def AVal.le : AVal → AVal → Bool
  | _, .top => true
  | .range s lo hi, .range s' lo' hi' => s == s' && lo' ≤ lo && hi ≤ hi'
  | .arr elem len, .arr elem' len' => elem == elem' && len == len'
  | _, _ => false

/-- An abstract value that describes everything either of two describes. -/
@[expose]
public def AVal.join : AVal → AVal → AVal
  | .range s lo hi, .range s' lo' hi' => if s = s' then .range s (min lo lo') (max hi hi') else .top
  | .arr elem len, .arr elem' len' => if elem = elem' ∧ len = len' then .arr elem len else .top
  | _, _ => .top

/-- The abstract value of a variable that the term assigns: the whole range of its type. -/
@[expose]
public def AVal.widen : AVal → AVal
  | .range s _ _ => .range s 0 s.maxAll
  | v => v

/-- What the analysis knows of the variables, innermost first. -/
public abbrev AEnv :=
  List AVal

/-- Each variable's value is described by its abstract value. -/
@[expose]
public def AEnv.Sound (width : Width) : AEnv → List Val → Prop
  | [], [] => True
  | a :: as, v :: vs => a.Holds width v ∧ AEnv.Sound width as vs
  | [], _ :: _ | _ :: _, [] => False

/-! ## The analysis -/

/-- The abstract value of an atom, and whether the atom has a value at all: a variable that
exists, a literal that fits, or unit. -/
@[expose]
public def Atom.check (env : AEnv) : Atom → Option AVal
  | .var idx => env[idx]?
  | .lit ty value => if value < ty.minSize then some (.range ty value value) else none
  | .unit => some .top

/-- The range of an atom that is a scalar of type `ty`. -/
@[expose]
public def Atom.checkRange (env : AEnv) (ty : Scalar) (a : Atom) : Option (Nat × Nat) :=
  match a.check env with
  | some (.range ty' lo hi) => if ty' = ty then some (lo, hi) else none
  | _ => none

/-- The abstract value of a signed operation on ranges of numbers below the type's `natBound`,
which stand for themselves, so the operation is the unsigned one. -/
@[expose]
public def BinOp.checkSigned (op : BinOp) (ty : Scalar) (a b : Nat × Nat) : Option AVal :=
  match op with
  | .add => if a.2 + b.2 < ty.natBound then some (.range ty (a.1 + b.1) (a.2 + b.2)) else none
  | .sub => if b.2 ≤ a.1 then some (.range ty (a.1 - b.2) (a.2 - b.1)) else none
  | .mul => if a.2 * b.2 < ty.natBound then some (.range ty (a.1 * b.1) (a.2 * b.2)) else none
  | .div | .mod => if 0 < b.1 then some (.range ty 0 a.2) else none
  | .shr => if b.2 < ty.shiftBits then some (.range ty 0 a.2) else none
  | _ => none

/-- The abstract value of a binary operation on ranges, when its obligation holds on them. -/
@[expose]
public def BinOp.check (op : BinOp) (ty : Scalar) (a b : Nat × Nat) : Option AVal :=
  let whole := AVal.range ty 0 ty.maxAll
  -- a signed operation is analysed on numbers that stand for themselves, and a negative number
  -- is left to the other tactics
  if ty.signed && op.isSigned && op != .lt && op != .le then
    if a.2 < ty.natBound ∧ b.2 < ty.natBound then op.checkSigned ty a b else none
  else
    match op with
    | .add =>
      if ty.hasArith ∧ a.2 + b.2 < ty.minSize then some (.range ty (a.1 + b.1) (a.2 + b.2))
      else none
    | .sub => if ty.hasArith ∧ b.2 ≤ a.1 then some (.range ty (a.1 - b.2) (a.2 - b.1)) else none
    | .mul =>
      if ty.hasArith ∧ a.2 * b.2 < ty.minSize then some (.range ty (a.1 * b.1) (a.2 * b.2))
      else none
    | .div => if ty.hasArith ∧ 0 < b.1 then some (.range ty 0 a.2) else none
    | .mod => if ty.hasArith ∧ 0 < b.1 then some (.range ty 0 a.2) else none
    | .addW | .subW | .mulW => if ty.hasWrap then some whole else none
    | .mulHi =>
      if ty = .u64 then some (.range .u64 (a.1 * b.1 / 2 ^ 64) (a.2 * b.2 / 2 ^ 64)) else none
    | .band | .bor | .bxor => if ty.hasBits then some whole else none
    | .shl | .shr => if ty.hasWrap ∧ b.2 < ty.shiftBits then some whole else none
    | .eq | .ne | .lt | .le => some (.range .bool 0 1)

/-- The abstract value of a unary operation on a range, when its obligation holds on it. -/
@[expose]
public def UnOp.check (op : UnOp) (ty : Scalar) (a : Nat × Nat) : Option AVal :=
  match op with
  | .not => if ty.hasWrap ∨ ty = .bool then some (.range ty 0 ty.maxAll) else none
  | .toU64 => some (.range .u64 a.1 a.2)
  | .toU8 => if a.2 < 256 then some (.range .u8 a.1 a.2) else none
  | .toU8W => some (.range .u8 0 255)
  | .toUsize => if a.2 < 2 ^ 32 then some (.range .usize a.1 a.2) else none
  | .conv t =>
    if ty != .bool && t != .bool && a.2 < ty.natBound && a.2 < t.natBound then
      some (.range t a.1 a.2)
    else none
  | .convW t => if ty.hasWrap && t.hasWrap then some (.range t 0 t.maxAll) else none

/-- The variable a place is part of, when the place does not go through a reference. -/
@[expose]
public def Place.root? : Place → Option Nat
  | .var idx => some idx
  | .field base _ => base.root?
  | .index base _ => base.root?
  | .deref _ => none

mutual
/-- Whether a term assigns the variable `idx`, directly as a whole or as an array element. -/
@[expose]
public def Exp.assigns (idx : Nat) : Exp → Bool
  | .letIn _ bound body => bound.assigns idx || body.assigns (idx + 1)
  | .assign p rhs => p.root? == some idx || rhs.assigns idx
  | .seq first second => first.assigns idx || second.assigns idx
  | .ite _ thenBranch elseBranch => thenBranch.assigns idx || elseBranch.assigns idx
  | .matchEnum _ arms => arms.assigns (idx + 1)
  | .switch _ _ arms dflt => arms.assigns idx || dflt.assigns idx
  | .loop _ _ _ _ body => body.assigns (idx + 1)
  | _ => false
/-- Whether some arm of a list assigns the variable `idx`. -/
@[expose]
public def ExpList.assigns (idx : Nat) : ExpList → Bool
  | .nil => false
  | .cons arm rest => arm.assigns idx || rest.assigns idx
end

/-- The abstract value of a read of a place, when the analysis can show that the read is
defined: a variable, or an element of an array variable at an index below its length. -/
@[expose]
public def Place.checkRead (env : AEnv) : Place → Option AVal
  | .var idx => env[idx]?
  | .index (.var idx) a =>
    match env[idx]?, a.checkRange env .usize with
    | some (.arr elem len), some (_, hi) => if hi < len then some (AVal.ofElem elem) else none
    | _, _ => none
  | _ => none

/-- Whether a write of a value described by `rhs` to a place keeps every variable described by
its abstract value, and the write is defined: a variable whose abstract value describes `rhs`,
or an element of an array variable at an index below its length. -/
@[expose]
public def Place.checkWrite (env : AEnv) (rhs : AVal) : Place → Bool
  | .var idx =>
    match env[idx]? with
    | some a => rhs.le a
    | none => false
  | .index (.var idx) a =>
    match env[idx]?, a.checkRange env .usize with
    | some (.arr elem len), some (_, hi) => decide (hi < len) && rhs.le (AVal.ofElem elem)
    | _, _ => false
  | _ => false

/-- The abstract value of an aggregate built from atoms with these abstract values: an array of
scalars of type `s` when the type says so and every atom is such a scalar. -/
@[expose]
public def AVal.ofMk (ty : Ty) (avs : List AVal) : AVal :=
  match ty with
  | .arr (.scalar s) _ =>
    if
        avs.all
          (fun av =>
            match av with
            | .range s' _ _ => s' == s
            | _ => false) then
      .arr (some s) avs.length
    else .arr none avs.length
  | _ => .arr none avs.length

/-- The analysis of a term: the abstract value of its value when it finishes normally, given the
abstract values of the variables, or `none` when the analysis cannot show that every obligation
of the term holds. `inLoop` says whether the term is inside a loop, where `break` and `continue`
are allowed. -/
@[expose]
public def Exp.check (env : AEnv) (inLoop : Bool) : Exp → Option AVal
  | .atom a => a.check env
  | .bin op ty lhs rhs =>
    match lhs.checkRange env ty, rhs.checkRange env ty with
    | some a, some b => op.check ty a b
    | _, _ => none
  | .checked _ ty lhs rhs =>
    match lhs.checkRange env ty, rhs.checkRange env ty with
    | some _, some _ => if ty.hasChecked then some .top else none
    | _, _ => none
  | .un op ty arg =>
    match arg.checkRange env ty with
    | some a => op.check ty a
    | none => none
  | .read p => p.checkRead env
  | .mk ty args => (args.mapM (Atom.check env)).map (AVal.ofMk ty)
  | .ctor _ _ payload => (payload.check env).map fun _ => .top
  | .letIn _ bound body =>
    match bound.check env inLoop with
    | some b => body.check ((if body.assigns 0 then b.widen else b) :: env) inLoop
    | none => none
  | .assign p rhs =>
    match rhs.check env inLoop with
    | some r => if p.checkWrite env r then some .top else none
    | none => none
  | .seq first second =>
    match first.check env inLoop with
    | some _ => second.check env inLoop
    | none => none
  | .ite cond thenBranch elseBranch =>
    match cond.checkRange env .bool, thenBranch.check env inLoop, elseBranch.check env inLoop with
    | some _, some a, some b => some (a.join b)
    | _, _, _ => none
  | .loop ty lo hi limit body =>
    match lo.checkRange env ty, hi.checkRange env ty with
    | some (l, _), some (_, h) =>
      if h - l ≤ limit then (body.check (.range ty l (h - 1) :: env) true).map fun _ => .top
      else none
    | _, _ => none
  | .brk | .cont => if inLoop then some .top else none
  | .ret a => (a.check env).map fun _ => .top
  | _ => none

/-! ## Soundness of the abstract values -/

/-- Described variables are as many as their abstract values. -/
private theorem AEnv.Sound.length_eq {width : Width} :
    ∀ {env : AEnv} {cells : List Val}, AEnv.Sound width env cells → env.length = cells.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp [AEnv.Sound.length_eq h.2]

/-- The variable at an index has a value, which its abstract value describes. -/
private theorem AEnv.Sound.get {width : Width} :
    ∀ {env : AEnv} {cells : List Val} {i : Nat} {a : AVal},
      AEnv.Sound width env cells → env[i]? = some a → ∃ v, cells[i]? = some v ∧ a.Holds width v
  | _ :: _, v :: _, 0, _, h, ha => by
    cases ha
    exact ⟨v, rfl, h.1⟩
  | _ :: _, _ :: _, _ + 1, _, h, ha => by
    simp only [List.getElem?_cons_succ] at ha ⊢
    exact AEnv.Sound.get h.2 ha
  | [], _, _, _, _, ha => by cases ha

/-- Replacing a variable's value by one its abstract value describes keeps every variable
described. -/
private theorem AEnv.Sound.set {width : Width} :
    ∀ {env : AEnv} {cells : List Val} {i : Nat} {a : AVal} {v : Val},
      AEnv.Sound width env cells →
        env[i]? = some a → a.Holds width v → AEnv.Sound width env (cells.set i v)
  | _ :: _, _ :: _, 0, _, _, h, ha, hv => by
    cases ha
    exact ⟨hv, h.2⟩
  | _ :: _, _ :: _, _ + 1, _, _, h, ha, hv => by
    simp only [List.getElem?_cons_succ] at ha
    exact ⟨h.1, AEnv.Sound.set h.2 ha hv⟩
  | [], _, _, _, _, _, ha, _ => by cases ha

/-- What an abstract value describes, a larger one describes too. -/
private theorem AVal.holds_of_le {width : Width} {a b : AVal} {v : Val} (hle : a.le b = true)
    (h : a.Holds width v) : b.Holds width v := by
  cases a <;> cases b <;>
    simp only [AVal.le, AVal.Holds, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      Bool.false_eq_true] at hle h ⊢
  · obtain ⟨n, eq, bounds⟩ := h
    obtain ⟨⟨rfl, _⟩, _⟩ := hle
    exact ⟨n, eq, by omega, by omega, bounds.2.2⟩
  · obtain ⟨rfl, rfl⟩ := hle
    exact h

/-- The join of two abstract values describes what either of them describes. -/
private theorem AVal.holds_join {width : Width} {a b : AVal} {v : Val}
    (h : a.Holds width v ∨ b.Holds width v) : (a.join b).Holds width v := by
  cases a <;> cases b <;> simp only [AVal.join] <;> try exact trivial
  · split <;> try exact trivial
    subst ‹_ = _›
    rcases h with ⟨n, rfl, _, _, h3⟩ | ⟨n, rfl, _, _, h3⟩ <;> exact ⟨n, rfl, by omega, by omega, h3⟩
  · split <;> try exact trivial
    obtain ⟨rfl, rfl⟩ := ‹_ ∧ _›
    exact h.elim id id

/-- A number below the size of its type is described by the whole range of the type. -/
private theorem AVal.holds_whole {width : Width} {ty : Scalar} {n : Nat} (h : n < ty.size width) :
    (AVal.range ty 0 ty.maxAll).Holds width (.scalar ty n) :=
  ⟨n, rfl, Nat.zero_le _, Scalar.lt_size_le_maxAll width ty n h, h⟩

/-- Widening an abstract value keeps every value it describes. -/
private theorem AVal.holds_widen {width : Width} {a : AVal} {v : Val} (h : a.Holds width v) :
    a.widen.Holds width v := by
  cases a with
  | top
  | arr _ _ => exact h
  | range ty lo hi =>
    obtain ⟨n, rfl, bounds⟩ := h
    exact AVal.holds_whole bounds.2.2

/-- A value is described by the abstract value of an array's elements exactly when it is such an
element. -/
private theorem AVal.holds_ofElem {width : Width} {elem : Option Scalar} {v : Val} :
    (AVal.ofElem elem).Holds width v ↔ AVal.ElemHolds width elem v := by
  cases elem <;> simp only [AVal.ofElem, AVal.Holds, AVal.ElemHolds]
  exact
    ⟨fun ⟨n, h1, _, _, h3⟩ => ⟨n, h1, h3⟩, fun ⟨n, h1, h3⟩ =>
      ⟨n, h1, Nat.zero_le _, Scalar.lt_size_le_maxAll width _ n h3, h3⟩⟩

/-- The variables of a run as the analysis sees them: what it knows of each variable, the state
of the run, and the fact that the abstract values describe the state's cells. This is a mix:
`env` and `state` are data, `sound` is proof. -/
public structure Described (width : Width) where
  /-- what the analysis knows of each variable, innermost first -/
  env : AEnv
  /-- the state of the run, whose cells hold the variables' values -/
  state : State
  /-- each variable's value is described by its abstract value -/
  sound : AEnv.Sound width env state.cells

/-- A number of scalar type `ty` with the range the analysis gives it. This is a mix: `range` and
`num` are data, the other fields are proof. -/
structure Ranged (width : Width) (ty : Scalar) where
  /-- the lowest and the highest number the analysis allows -/
  range : Nat × Nat
  /-- the number itself -/
  num : Nat
  /-- the number is at least the range's lowest -/
  lower : range.1 ≤ num
  /-- the number is at most the range's highest -/
  upper : num ≤ range.2
  /-- the number is below the size of its type -/
  fits : num < ty.size width

/-- A range `AVal.Holds` fact yields a `Ranged` witness. -/
private theorem Ranged.ofHolds {width : Width} {ty : Scalar} {lo hi : Nat} {v : Val}
    (h : (AVal.range ty lo hi).Holds width v) :
    ∃ arg : Ranged width ty, arg.range = (lo, hi) ∧ v = .scalar ty arg.num := by
  obtain ⟨n, eq, bounds⟩ := h
  exact ⟨⟨(lo, hi), n, bounds.1, bounds.2.1, bounds.2.2⟩, rfl, eq⟩

/-- An atom that the analysis accepts has a value, which its abstract value describes. -/
private theorem Atom.check_sound {width : Width} (vars : Described width) {a : Atom} {av : AVal}
    (h : a.check vars.env = some av) :
    ∃ v, a.eval width vars.state.cells = some v ∧ av.Holds width v := by
  cases a with
  | var idx => exact vars.sound.get h
  | lit ty value =>
    have := Scalar.minSize_le width ty
    simp only [Atom.check] at h
    split at h <;> cases h
    exact
      ⟨_, by simp only [Atom.eval, ite_eq_left (by omega : value < ty.size width)], value, rfl, by
        omega, by omega, by omega⟩
  | unit =>
    cases h
    exact ⟨.unit, rfl, trivial⟩

/-- An atom that the analysis gives a range is a scalar of its type whose number lies in the
range. -/
private theorem Atom.checkRange_sound {width : Width} (vars : Described width) {a : Atom}
    {ty : Scalar} {range : Nat × Nat} (h : a.checkRange vars.env ty = some range) :
    ∃ arg : Ranged width ty,
      arg.range = range ∧ a.evalScalar width vars.state.cells ty = some arg.num := by
  unfold Atom.checkRange at h
  split at h <;> (try split at h) <;> cases h
  rename_i lo hi hc _
  subst ty
  obtain ⟨v, hv, holds⟩ := Atom.check_sound vars hc
  obtain ⟨arg, argRange, rfl⟩ := Ranged.ofHolds holds
  exact ⟨arg, argRange, by simp only [Atom.evalScalar, hv, ↓reduceIte]⟩

/-- A result that is a number below its type's `natBound` is that number, which a range around it
describes. -/
private theorem Scalar.result_of_lt {width : Width} {ty : Scalar} {n lo hi : Nat} {ok : Bool}
    (h : n < ty.natBound ∧ ok = true) (hrange : lo ≤ n ∧ n ≤ hi) :
    ∃ v, ty.result ok (ty.ofInt width n) = some v ∧ (AVal.range ty lo hi).Holds width v := by
  rw [(Scalar.fits_ofInt_of_lt width h.1).2, h.2]
  exact ⟨_, rfl, n, rfl, hrange.1, hrange.2, Scalar.lt_size_of_lt width h.1⟩

/-- A ranged scalar whose upper bound lies below `ty.natBound`. This is a mix: `arg` holds data
and proof, and `belowBound` is proof. -/
private structure SignedRanged (width : Width) (ty : Scalar) where
  /-- the underlying ranged scalar -/
  arg : Ranged width ty
  /-- the range upper bound is strictly below `ty.natBound` -/
  belowBound : arg.range.2 < ty.natBound

/-- A signed operation that the analysis accepts on ranges of numbers below the type's
`natBound` is defined on every two numbers in them, and its abstract value describes the
result. -/
private theorem BinOp.checkSigned_sound {width : Width} {ty : Scalar}
    (lhs rhs : SignedRanged width ty) {op : BinOp} {av : AVal}
    (h : op.checkSigned ty lhs.arg.range rhs.arg.range = some av) :
    ∃ v, op.applySigned width ty lhs.arg.num rhs.arg.num = some v ∧ av.Holds width v := by
  have ha1 := lhs.arg.lower
  have ha2 := lhs.arg.upper
  have hb1 := rhs.arg.lower
  have hb2 := rhs.arg.upper
  have aBound := lhs.belowBound
  have bBound := rhs.belowBound
  have x := Scalar.toInt_of_lt width (Nat.lt_of_le_of_lt ha2 aBound)
  have y := Scalar.toInt_of_lt width (Nat.lt_of_le_of_lt hb2 bBound)
  have res (n lo hi : Nat) (hn : n < ty.natBound) (hlo : lo ≤ n) (hhi : n ≤ hi) :
    ∃ v,
      ty.result (ty.fits width (n : Int)) (ty.ofInt width n) = some v ∧
        (AVal.range ty lo hi).Holds width v :=
    Scalar.result_of_lt ⟨hn, (Scalar.fits_ofInt_of_lt width hn).1⟩ ⟨hlo, hhi⟩
  simp only [BinOp.checkSigned] at h
  split at h <;> (try split at h) <;> cases h <;> simp only [BinOp.applySigned, x, y]
  · rw [← Int.natCast_add]
    exact res _ _ _ (by omega) (by omega) (by omega)
  · rw [← Int.ofNat_sub (by omega)]
    exact res _ _ _ (by omega) (by omega) (by omega)
  · have := Nat.mul_le_mul ha2 hb2
    have := Nat.mul_le_mul ha1 hb1
    rw [← Int.natCast_mul]
    exact res _ _ _ (by omega) (by omega) (by omega)
  · have := Nat.div_le_self lhs.arg.num rhs.arg.num
    rw [show (lhs.arg.num : Int).tdiv rhs.arg.num = ↑(lhs.arg.num / rhs.arg.num) by
        simp only [Int.tdiv_eq_ediv, Int.natCast_nonneg, true_or, ↓reduceIte, Int.add_zero,
          Int.natCast_ediv]]
    refine
      Scalar.result_of_lt (ty := ty) (n := lhs.arg.num / rhs.arg.num) ⟨by omega, ?_⟩
        ⟨Nat.zero_le _, by omega⟩
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', Bool.and_eq_false_iff,
      beq_eq_false_iff_ne]
    exact ⟨by omega, .inr (by omega)⟩
  · have := Nat.mod_le lhs.arg.num rhs.arg.num
    refine
      Scalar.result_of_lt (ty := ty) (n := lhs.arg.num % rhs.arg.num) ⟨by omega, ?_⟩
        ⟨Nat.zero_le _, by omega⟩
    simp only [bne_iff_ne, ne_eq]
    omega
  · have := Nat.shiftRight_le lhs.arg.num rhs.arg.num
    refine
      Scalar.result_of_lt (ty := ty) (n := lhs.arg.num >>> rhs.arg.num) ⟨by omega, ?_⟩
        ⟨Nat.zero_le _, Nat.le_trans this ha2⟩
    simp only [decide_eq_true_eq]
    omega

private theorem Scalar.size_pow2 (width : Width) {ty : Scalar} (h : ty.hasBits = true) :
    ∃ k, ty.size width = 2 ^ k := by
  cases ty <;> simp only [Scalar.hasBits, Bool.false_eq_true] at h <;>
    first
    | exact ⟨64, rfl⟩
    | exact ⟨32, rfl⟩
    | exact ⟨8, rfl⟩
    | exact ⟨1, rfl⟩

/-- Every boolean value lies in the range `0 .. 1`. -/
private theorem AVal.holds_bool (width : Width) (flag : Bool) :
    (AVal.range .bool 0 1).Holds width (.bool flag) := by
  cases flag <;>
    exact
      ⟨_, rfl, by decide, by decide, by
        simp only [Scalar.size]
        decide⟩

/-- Bitwise and shift operations accepted by `BinOp.check` produce a value described by `av`. -/
private theorem BinOp.checkNat_bits {width : Width} {ty : Scalar} (lhs rhs : Ranged width ty)
    {op : BinOp} {av : AVal}
    (h :
      (op.check ty lhs.range rhs.range = some av ∧
          (ty.signed && op.isSigned && op != .lt && op != .le) = false) ∧
        (op = .band ∨ op = .bor ∨ op = .bxor ∨ op = .shl ∨ op = .shr)) :
    ∃ v, op.applyNat width ty lhs.num rhs.num = some v ∧ av.Holds width v := by
  have ha := lhs.fits
  have hb := rhs.fits
  have hb2 := rhs.upper
  have hpos : 0 < ty.size width := Nat.pos_of_dvd_of_pos (Scalar.size_dvd width ty) (by decide)
  have hchk := h.1.1
  simp only [BinOp.check, h.1.2, Bool.false_eq_true, ↓reduceIte] at hchk
  rcases h.2 with rfl | rfl | rfl | rfl | rfl <;> dsimp only at hchk <;>
    dsimp only [BinOp.applyNat, Scalar.result] <;>
    (split at hchk <;> cases hchk) <;>
    rename_i hc
  · obtain ⟨k, hk⟩ := Scalar.size_pow2 width hc
    refine ⟨_, ite_eq_left hc, AVal.holds_whole ?_⟩
    rw [hk] at ha hb ⊢
    exact Nat.and_lt_two_pow _ hb
  · obtain ⟨k, hk⟩ := Scalar.size_pow2 width hc
    refine ⟨_, ite_eq_left hc, AVal.holds_whole ?_⟩
    rw [hk] at ha hb ⊢
    exact Nat.or_lt_two_pow ha hb
  · obtain ⟨k, hk⟩ := Scalar.size_pow2 width hc
    refine ⟨_, ite_eq_left hc, AVal.holds_whole ?_⟩
    rw [hk] at ha hb ⊢
    exact Nat.xor_lt_two_pow ha hb
  · refine ⟨_, ite_eq_left ?_, AVal.holds_whole (Nat.mod_lt _ hpos)⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hc.1, by omega⟩
  · refine ⟨_, ite_eq_left ?_, AVal.holds_whole (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) ha)⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hc.1, by omega⟩

/-- An unsigned or bitwise binary operation accepted by `BinOp.check` succeeds and produces a
value described by the resulting abstract value. -/
private theorem BinOp.checkNat_sound {width : Width} {ty : Scalar} (lhs rhs : Ranged width ty)
    {op : BinOp} {av : AVal}
    (h :
      op.check ty lhs.range rhs.range = some av ∧
        (ty.signed && op.isSigned && op != .lt && op != .le) = false) :
    ∃ v, op.applyNat width ty lhs.num rhs.num = some v ∧ av.Holds width v := by
  have ha1 := lhs.lower
  have ha2 := lhs.upper
  have ha := lhs.fits
  have hb1 := rhs.lower
  have hb2 := rhs.upper
  have hb := rhs.fits
  have hmin := Scalar.minSize_le width ty
  have hpos : 0 < ty.size width := Nat.pos_of_dvd_of_pos (Scalar.size_dvd width ty) (by decide)
  have hchk := h.1
  simp only [BinOp.check, h.2, Bool.false_eq_true, ↓reduceIte] at hchk
  cases op <;> dsimp only at hchk <;> dsimp only [BinOp.applyNat, Scalar.result]
  case eq | ne | lt | le =>
    cases hchk
    exact ⟨_, rfl, AVal.holds_bool width _⟩
  case add | sub =>
    split at hchk <;> cases hchk
    rename_i hc
    refine ⟨_, ite_eq_left ?_, _, rfl, by omega, by omega, by omega⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hc.1, by omega⟩
  case mul =>
    have := Nat.mul_le_mul ha2 hb2
    have := Nat.mul_le_mul ha1 hb1
    split at hchk <;> cases hchk
    rename_i hc
    refine ⟨_, ite_eq_left ?_, _, rfl, by omega, by omega, by omega⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hc.1, by omega⟩
  case div | mod =>
    have := Nat.div_le_self lhs.num rhs.num
    have := Nat.mod_le lhs.num rhs.num
    split at hchk <;> cases hchk
    rename_i hc
    refine ⟨_, ite_eq_left ?_, _, rfl, Nat.zero_le _, by omega, by omega⟩
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
    exact ⟨hc.1, by omega⟩
  case addW | subW | mulW =>
    split at hchk <;> cases hchk
    exact ⟨_, ite_eq_left ‹_›, AVal.holds_whole (Nat.mod_lt _ hpos)⟩
  case mulHi =>
    split at hchk <;> cases hchk
    subst ty
    simp only [Scalar.size] at ha hb
    exact
      ⟨_, rfl, _, rfl, Nat.div_le_div_right (Nat.mul_le_mul ha1 hb1),
        Nat.div_le_div_right (Nat.mul_le_mul ha2 hb2),
        (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 64)).2 (Nat.mul_lt_mul_of_lt_of_lt ha hb)⟩
  case band => exact BinOp.checkNat_bits lhs rhs ⟨h, .inl rfl⟩
  case bor => exact BinOp.checkNat_bits lhs rhs ⟨h, .inr (.inl rfl)⟩
  case bxor => exact BinOp.checkNat_bits lhs rhs ⟨h, .inr (.inr (.inl rfl))⟩
  case shl => exact BinOp.checkNat_bits lhs rhs ⟨h, .inr (.inr (.inr (.inl rfl)))⟩
  case shr => exact BinOp.checkNat_bits lhs rhs ⟨h, .inr (.inr (.inr (.inr rfl)))⟩

/-- A binary operation that the analysis accepts on two ranges is defined on every two numbers
in them, and its abstract value describes the result. -/
private theorem BinOp.check_sound {width : Width} {ty : Scalar} (lhs rhs : Ranged width ty)
    {op : BinOp} {av : AVal} (h : op.check ty lhs.range rhs.range = some av) :
    ∃ v, op.apply width ty lhs.num rhs.num = some v ∧ av.Holds width v := by
  by_cases cmp : op = .lt ∨ op = .le
  · rcases cmp with rfl | rfl <;>
      simp only [BinOp.check, BinOp.isSigned, Bool.and_true, bne_self_eq_false, Bool.and_false,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h <;>
      subst h <;>
      simp only [BinOp.apply, BinOp.applySigned, BinOp.applyNat] <;>
      split <;>
      exact ⟨_, rfl, AVal.holds_bool width _⟩
  cases hsig : (ty.signed && op.isSigned && op != .lt && op != .le) with
  | true =>
    simp only [BinOp.check, hsig, ↓reduceIte] at h
    split at h <;> try cases h
    rename_i inBounds
    simp only [Bool.and_eq_true] at hsig
    simp only [BinOp.apply, hsig.1.1.1, hsig.1.1.2, Bool.and_self, ↓reduceIte]
    exact BinOp.checkSigned_sound ⟨lhs, inBounds.1⟩ ⟨rhs, inBounds.2⟩ h
  | false =>
    have hnot : (ty.signed && op.isSigned) = false := by
      simpa [bne_iff_ne.mpr fun e => cmp (.inl e), bne_iff_ne.mpr fun e => cmp (.inr e)] using hsig
    rw [BinOp.apply_of_nat hnot]
    exact BinOp.checkNat_sound lhs rhs ⟨h, hsig⟩

/-- A unary operation that the analysis accepts on a range is defined on every number in it, and
its abstract value describes the result. -/
private theorem UnOp.check_sound {width : Width} {ty : Scalar} (arg : Ranged width ty) {op : UnOp}
    {av : AVal} (h : op.check ty arg.range = some av) :
    ∃ v, op.apply width ty arg.num = some v ∧ av.Holds width v := by
  have ha1 := arg.lower
  have ha2 := arg.upper
  have ha := arg.fits
  have : 2 ^ 32 - 1 ≤ width.max := by rcases width.valid with h | h <;> simp [Width.max, h]
  cases op <;> simp only [UnOp.check] at h <;> (try split at h) <;> cases h <;>
    simp only [UnOp.apply]
  · cases ty <;> simp only [Scalar.hasWrap, Bool.false_eq_true, reduceCtorEq, false_or] at * <;>
      exact
        ⟨_, rfl,
          AVal.holds_whole
            (by
              simp only [Scalar.size] at ha ⊢
              omega)⟩
  · refine ⟨_, rfl, _, rfl, ha1, ha2, ?_⟩
    have := Nat.le_of_dvd (by decide) (Scalar.size_dvd width ty)
    simp only [Scalar.size]
    omega
  · refine ⟨_, ite_eq_left (by omega), _, rfl, ha1, ha2, ?_⟩
    simp only [Scalar.size]
    omega
  · refine ⟨_, rfl, AVal.holds_whole ?_⟩
    simp only [Scalar.size]
    omega
  · refine ⟨_, ite_eq_left (by omega), _, rfl, ha1, ha2, ?_⟩
    rcases width.valid with hw | hw <;> simp only [Scalar.size, hw] <;> omega
  · rename_i t hc
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hc
    obtain ⟨fits, ofInt⟩ := Scalar.fits_ofInt_of_lt width (s := t) (n := arg.num) (by omega)
    simp only [Scalar.toInt_of_lt width (s := ty) (by omega : arg.num < ty.natBound), fits,
      Bool.and_true, ofInt, show (ty != .bool && t != .bool) = true by simp [hc.1.1.1, hc.1.1.2],
      ↓reduceIte]
    exact ⟨_, rfl, arg.num, rfl, ha1, ha2, Scalar.lt_size_of_lt width (by omega)⟩
  · rename_i t hc
    simp only [hc, ↓reduceIte, Scalar.ofInt_toInt]
    exact
      ⟨_, rfl,
        AVal.holds_whole
          (Nat.mod_lt _ (Nat.pos_of_dvd_of_pos (Scalar.size_dvd width t) (by decide)))⟩

/-! ## Reads and writes of variables -/

/-- The cell at the level of variable `idx` is that variable's cell. -/
private theorem State.cellAt_var {st : State} {idx : Nat} (h : idx < st.cells.length) :
    st.cellAt (st.cells.length - 1 - idx) = st.cells[idx]? := by
  simp only [State.cellAt]
  rw [ite_eq_left (by omega), show st.cells.length - 1 - (st.cells.length - 1 - idx) = idx by omega]

/-- The static checks that justify indexing array variable `idx` by atom `a`. This is a mix:
`lo` and `hi` are data, and the remaining fields are proof. -/
private structure IndexCheck (env : AEnv) (idx : Nat) (elem : Option Scalar) (len : Nat)
    (a : Atom) where
  /-- lower bound of the index range -/
  lo : Nat
  /-- upper bound of the index range -/
  hi : Nat
  /-- variable `idx` has abstract array type `(elem, len)` -/
  atEnv : env[idx]? = some (.arr elem len)
  /-- atom `a` has `usize` range `(lo, hi)` -/
  rangeOk : a.checkRange env .usize = some (lo, hi)
  /-- the upper bound lies strictly below `len` -/
  inBounds : hi < len

/-- The resolved runtime state of indexing array variable `idx` by atom `a`. This is a mix:
`elems` and `index` are data, and the remaining fields are proof. -/
private structure IndexedVar {width : Width} (vars : Described width) (idx : Nat)
    (elem : Option Scalar) (len : Nat) (a : Atom) where
  /-- the array elements stored in variable `idx` -/
  elems : List Val
  /-- the runtime index value -/
  index : Nat
  /-- variable `idx` lies within `vars.state.cells` -/
  inCells : idx < vars.state.cells.length
  /-- variable `idx` holds `.agg elems` -/
  atCell : vars.state.cells[idx]? = some (.agg elems)
  /-- the array has length `len` -/
  lenEq : elems.length = len
  /-- the index is below `elems.length` -/
  inBounds : index < elems.length
  /-- every element satisfies the array's element invariant -/
  elemsOk : ∀ x ∈ elems, AVal.ElemHolds width elem x
  /-- the indexed place resolves to element `index` of variable `idx` -/
  resolves :
    (Place.index (.var idx) a).resolve width vars.state =
      some ⟨vars.state.cells.length - 1 - idx, [index]⟩

/-- Indexing an array variable whose static range lies below its length resolves in bounds. -/
private theorem resolve_index_var {width : Width} (vars : Described width) {idx len : Nat}
    {elem : Option Scalar} {a : Atom} (chk : IndexCheck vars.env idx elem len a) :
    Nonempty (IndexedVar vars idx elem len a) := by
  obtain ⟨cell, hcell, harr⟩ := vars.sound.get chk.atEnv
  obtain ⟨elems, rfl, hElems⟩ := harr
  obtain ⟨hi', _⟩ := List.getElem?_eq_some_iff.mp hcell
  obtain ⟨arg, argRange, hi''⟩ := Atom.checkRange_sound vars chk.rangeOk
  have hhi : arg.num ≤ chk.hi := by
    have := arg.upper
    rw [argRange] at this
    exact this
  have hk : arg.num < elems.length := by
    have := hElems.1
    have := chk.inBounds
    omega
  exact
    ⟨⟨elems, arg.num, hi', hcell, hElems.1, hk, hElems.2, by
        simp only [Place.resolve, hi', ↓reduceIte, hi'', State.get, State.cellAt_var hi', hcell,
          Val.get, hk, List.nil_append]⟩⟩

/-- A successful read of a place `p` from `vars`, carrying the resolved path, the value read, and
proof that `av` describes it. This is a mix: `path` and `val` are data, and the other fields are
proof. -/
private structure Place.ReadResult {width : Width} (vars : Described width) (p : Place)
    (av : AVal) where
  /-- the path `p` resolves to -/
  path : Path
  /-- the value read at `path` -/
  val : Val
  /-- `p` resolves to `path` -/
  resolves : p.resolve width vars.state = some path
  /-- reading `path` yields `val` -/
  reads : vars.state.get path = some val
  /-- `av` describes `val` -/
  holds : av.Holds width val

/-- A read that the analysis accepts resolves to a path holding a value its abstract value
describes. -/
private theorem Place.checkRead_sound {width : Width} (vars : Described width) {p : Place}
    {av : AVal} (h : p.checkRead vars.env = some av) : Nonempty (Place.ReadResult vars p av) := by
  match p, h with
  | .var idx, h =>
    obtain ⟨v, hv, hh⟩ := vars.sound.get h
    have hi := (List.getElem?_eq_some_iff.mp hv).1
    exact
      ⟨⟨_, v, Place.resolve_var width vars.state idx hi, by
          simp only [State.get, State.cellAt_var hi, hv, Val.get], hh⟩⟩
  | .index (.var idx) a, h =>
    simp only [Place.checkRead] at h
    split at h <;> (try split at h) <;> cases h
    rename_i elem len lo hi hidx hrange hlt
    obtain ⟨iv⟩ := resolve_index_var vars ⟨lo, hi, hidx, hrange, hlt⟩
    exact
      ⟨⟨_, iv.elems[iv.index]'iv.inBounds, iv.resolves, by
          simp only [State.get, State.cellAt_var iv.inCells, iv.atCell, Val.get,
            List.getElem?_eq_getElem iv.inBounds],
          AVal.holds_ofElem.mpr (iv.elemsOk _ (List.getElem_mem iv.inBounds))⟩⟩

/-- A value with an abstract value that describes it. This is a mix: `abstract` and `val` are
data, `holds` is proof. -/
structure DescribedVal (width : Width) where
  /-- what the analysis knows of the value -/
  abstract : AVal
  /-- the value itself -/
  val : Val
  /-- the abstract value describes the value -/
  holds : abstract.Holds width val

/-- A write of `v` to the place `p` from the state of `vars` that is defined and keeps every
variable described: the path the place resolves to, the state after the write, and the facts.
This is a mix: `path` and `after` are data, the other fields are proof. -/
structure Place.Written {width : Width} (vars : Described width) (p : Place) (v : Val) where
  /-- the path the place resolves to -/
  path : Path
  /-- the state after the write -/
  after : State
  /-- the place resolves to `path` -/
  resolves : p.resolve width vars.state = some path
  /-- writing `v` at `path` gives `after` -/
  writes : vars.state.set path v = some after
  /-- every variable of `after` is described by its abstract value -/
  sound : AEnv.Sound width vars.env after.cells
  /-- the write leaves the world as it was -/
  world : after.world = vars.state.world

private theorem State.set_at_var {st : State} {idx : Nat} {sel : List Nat} {cell v new : Val}
    (atCell : idx < st.cells.length ∧ st.cells[idx]? = some cell)
    (hset : cell.set sel new = some v) :
    st.set ⟨st.cells.length - 1 - idx, sel⟩ new = some { st with cells := st.cells.set idx v } := by
  have hi := atCell.1
  simp only [State.set, State.cellAt_var hi, atCell.2, hset,
    Nat.sub_sub_self (by omega : idx ≤ st.cells.length - 1)]

/-- A write that the analysis accepts resolves to a path that can be written, and the state after
the write keeps every variable described by its abstract value. -/
private theorem Place.checkWrite_sound {width : Width} (vars : Described width) {p : Place}
    (value : DescribedVal width) (h : p.checkWrite vars.env value.abstract = true) :
    Nonempty (Place.Written vars p value.val) := by
  match p, h with
  | .var idx, h =>
    simp only [Place.checkWrite] at h
    split at h <;> try contradiction
    rename_i a ha
    obtain ⟨_, hcell, _⟩ := vars.sound.get ha
    have hi := (List.getElem?_eq_some_iff.mp hcell).1
    exact
      ⟨⟨_, _, Place.resolve_var width vars.state idx hi, State.set_at_var ⟨hi, hcell⟩ rfl,
          vars.sound.set ha (AVal.holds_of_le h value.holds), rfl⟩⟩
  | .index (.var idx) a, h =>
    simp only [Place.checkWrite] at h
    split at h <;> try contradiction
    rename_i elem len lo hi hidx hrange
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨iv⟩ := resolve_index_var vars ⟨lo, hi, hidx, hrange, h.1⟩
    refine
      ⟨⟨_, _, iv.resolves,
          State.set_at_var ⟨iv.inCells, iv.atCell⟩ (v := .agg (iv.elems.set iv.index value.val))
            (by simp only [Val.set, List.getElem?_eq_getElem iv.inBounds]),
          vars.sound.set hidx ⟨_, rfl, by simp only [List.length_set, iv.lenEq], fun x hx => ?_⟩,
          rfl⟩⟩
    rcases List.mem_or_eq_of_mem_set hx with hmem | rfl
    · exact iv.elemsOk x hmem
    · exact AVal.holds_ofElem.mp (AVal.holds_of_le h.2 value.holds)

/-- Dropping the innermost variable keeps the others described. -/
private theorem AEnv.Sound.tail {width : Width} {a : AVal} {env : AEnv} {cells : List Val}
    (h : AEnv.Sound width (a :: env) cells) : AEnv.Sound width env cells.tail := by
  cases cells with
  | nil => exact h.elim
  | cons _ _ => exact h.2

/-- The atoms of an aggregate that the analysis accepts have values, each described by its
abstract value. -/
private theorem Atom.mapM_check_sound {width : Width} (vars : Described width) :
    ∀ {args : List Atom} {avs : List AVal},
      args.mapM (Atom.check vars.env) = some avs →
        ∃ vs, args.mapM (Atom.eval width vars.state.cells) = some vs ∧ AEnv.Sound width avs vs
  | [], _, h => by
    cases h
    exact ⟨[], rfl, trivial⟩
  | a :: args, _, h => by
    simp only [List.mapM_cons, bind, Option.bind] at h
    cases ha : a.check vars.env with
    | none => simp [ha] at h
    | some av =>
      simp only [ha] at h
      cases hrest : args.mapM (Atom.check vars.env) with
      | none => simp [hrest] at h
      | some avs' =>
        simp only [hrest, pure, Option.some.injEq] at h
        subst h
        obtain ⟨v, hv, hh⟩ := Atom.check_sound vars ha
        obtain ⟨vs, hvs, hsound⟩ := Atom.mapM_check_sound vars hrest
        exact
          ⟨v :: vs, by simp only [List.mapM_cons, bind, pure, hv, hvs, Option.bind_some], hh,
            hsound⟩

/-- Values described by the abstract values of their atoms form an aggregate described by
`AVal.ofMk`. -/
private theorem AVal.holds_ofMk {width : Width} (ty : Ty) {avs : List AVal} {vs : List Val}
    (h : AEnv.Sound width avs vs) : (AVal.ofMk ty avs).Holds width (.agg vs) := by
  have hlen := h.length_eq
  unfold AVal.ofMk
  split <;> (try split) <;> try exact ⟨vs, rfl, hlen.symm, fun _ _ => trivial⟩
  rename_i hall
  refine ⟨vs, rfl, hlen.symm, fun x hx => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨v, hv, hh⟩ := h.get (List.getElem?_eq_getElem (by omega : i < avs.length))
  have hav := List.all_eq_true.mp hall _ (List.getElem_mem (by omega : i < avs.length))
  simp only [List.getElem?_eq_getElem hi, Option.some.injEq] at hv
  subst hv
  cases hvi : avs[i] <;>
    simp only [hvi, AVal.Holds, AVal.ElemHolds, beq_iff_eq, Bool.false_eq_true] at hh hav
  obtain ⟨n, h1, bounds⟩ := hh
  rw [hav] at h1 bounds
  exact ⟨n, h1, bounds.2.2⟩

/-- A loop body with a property of the state that every iteration keeps without getting stuck, for
every counter from `start` up to below `stop`. This is a mix: `body`, `start`, `stop` and the
property `holds` are data, `kept` is proof. -/
structure Exp.LoopInvariant where
  /-- one iteration of the loop, from its counter and state -/
  body : Nat → State → Option Outcome
  /-- the first counter -/
  start : Nat
  /-- the counter the loop stops at -/
  stop : Nat
  /-- the property of the state -/
  holds : State → Prop
  /-- an iteration from a state with the property finishes in a state with it -/
  kept :
    ∀ (i : Nat) (st : State),
      start ≤ i → i < stop → holds st → ∃ out, body i st = some out ∧ holds out.state

/-- How a run of `iterate` under the invariant `inv` ends: in a state with the property, and
neither with `break` nor with `continue`. This is proof-only evidence. -/
structure Exp.IterateExit (inv : Exp.LoopInvariant) (out : Outcome) : Prop where
  /-- the final state has the property -/
  holds : inv.holds out.state
  /-- the run does not end with `break` -/
  notBreak : out.signal ≠ .brk
  /-- the run does not end with `continue` -/
  notContinue : out.signal ≠ .cont

/-- A run of `iterate` over a loop body that keeps the invariant `inv`, with counters between the
invariant's `start` and `stop`, is not stuck, keeps the invariant, and finishes neither with
`break` nor with `continue`. -/
private theorem Exp.iterate_ok (inv : Exp.LoopInvariant) :
    ∀ (count counter : Nat) (st : State),
      inv.start ≤ counter →
        counter + count ≤ inv.stop →
        inv.holds st →
        ∃ out, Exp.iterate inv.body count counter st = some out ∧ Exp.IterateExit inv out
  | 0, _, _, _, _, hp => ⟨_, rfl, hp, nofun, nofun⟩
  | count + 1, counter, st, h1, h2, hp => by
    obtain ⟨out, hout, hp'⟩ := inv.kept counter st h1 (by omega) hp
    obtain ⟨signal, st'⟩ := out
    simp only [Exp.iterate, hout]
    cases signal <;>
      first
      | exact Exp.iterate_ok inv count (counter + 1) st' (by omega) (by omega) hp'
      | exact ⟨_, rfl, hp', nofun, nofun⟩

/-! ## Soundness of the analysis -/

/-- What the soundness of the analysis says of a run of a term: every variable is still described
by its abstract value, a normal finish has a value the term's abstract value describes, and
outside a loop the term finishes neither with `break` nor with `continue`. This is proof-only
evidence. -/
public structure Exp.CheckedRun (width : Width) (env : AEnv) (inLoop : Bool) (av : AVal)
    (out : Outcome) : Prop where
  /-- every variable is described by its abstract value -/
  sound : AEnv.Sound width env out.state.cells
  /-- a normal finish has a value that `av` describes -/
  value : ∀ v, out.signal = .normal v → av.Holds width v
  /-- outside a loop, no `break` or `continue` escapes -/
  noEscape : inLoop = false → out.signal ≠ .brk ∧ out.signal ≠ .cont

/-- A normal finish with a described value in a sound state is a checked run. -/
private theorem Exp.CheckedRun.ofValue {width : Width} (vars : Described width) {inLoop : Bool}
    {av : AVal} {v : Val} (hv : av.Holds width v) :
    Exp.CheckedRun width vars.env inLoop av (.value v vars.state) :=
  ⟨vars.sound, fun _ h => by
    cases h
    exact hv, fun _ => ⟨nofun, nofun⟩⟩

/-- The evaluation site for an interval-analysis soundness lemma. This is a mix: `ctx`, `vars`,
and `inLoop` bundle data with `vars.sound`. -/
private structure CheckSite where
  /-- the evaluation context -/
  ctx : Ctx
  /-- the abstract environment, state, and soundness witness -/
  vars : Described ctx.width
  /-- whether evaluation is inside a loop -/
  inLoop : Bool

/-- The fields of an `Exp.loop` node grouped for interval soundness. This is data. -/
private structure CheckedLoopNode where
  /-- the loop counter scalar type -/
  ty : Scalar
  /-- the lower-bound atom -/
  lo : Atom
  /-- the upper-bound atom -/
  hi : Atom
  /-- the static iteration limit -/
  limit : Nat
  /-- the loop body expression -/
  body : Exp

/-- A checked loop expression evaluates without getting stuck and preserves the abstract
environment. -/
private theorem Exp.check_sound_loop (site : CheckSite) {lp : CheckedLoopNode} {av : AVal}
    (ih :
      ∀ (env' : AEnv) (st' : State) (bav : AVal),
        AEnv.Sound site.ctx.width env' st'.cells →
          lp.body.check env' true = some bav →
          ∃ out,
            lp.body.eval site.ctx st' = some out ∧ Exp.CheckedRun site.ctx.width env' true bav out)
    (h : (Exp.loop lp.ty lp.lo lp.hi lp.limit lp.body).check site.vars.env site.inLoop = some av) :
    ∃ out,
      (Exp.loop lp.ty lp.lo lp.hi lp.limit lp.body).eval site.ctx site.vars.state = some out ∧
        Exp.CheckedRun site.ctx.width site.vars.env site.inLoop av out := by
  simp only [Exp.check] at h
  split at h <;> try contradiction
  rename_i l _ _ hiMax hlo hhi
  split at h <;> try contradiction
  obtain ⟨bav, hbody, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨loArg, loEq, hlv⟩ := Atom.checkRange_sound site.vars hlo
  obtain ⟨hiArg, hiEq, hhv⟩ := Atom.checkRange_sound site.vars hhi
  have hl1 : l ≤ loArg.num := by
    have := loArg.lower
    rw [loEq] at this
    exact this
  have hh2 : hiArg.num ≤ hiMax := by
    have := hiArg.upper
    rw [hiEq] at this
    exact this
  obtain ⟨out, hout, exit⟩ :=
    Exp.iterate_ok
      ⟨fun i s => (lp.body.eval site.ctx (s.push (.scalar lp.ty i))).map Outcome.pop, loArg.num,
        loArg.num + (hiArg.num - loArg.num), fun s =>
        AEnv.Sound site.ctx.width site.vars.env s.cells, fun i s h1 h2 hs' => by
        have hfits : i < lp.ty.size site.ctx.width := Nat.lt_of_lt_of_le (by omega) hiArg.fits
        have harg : (AVal.range lp.ty l (hiMax - 1)).Holds site.ctx.width (.scalar lp.ty i) :=
          ⟨i, rfl, by omega, by omega, hfits⟩
        obtain ⟨out, hout, run⟩ :=
          ih (AVal.range lp.ty l (hiMax - 1) :: site.vars.env) (s.push (.scalar lp.ty i)) bav
            ⟨harg, hs'⟩ hbody
        exact ⟨out.pop, by simp only [hout, Option.map_some], run.sound.tail⟩⟩
      (hiArg.num - loArg.num) loArg.num site.vars.state.tick (Nat.le_refl _) (Nat.le_refl _)
      site.vars.sound
  exact
    ⟨out, by
      simp only [Exp.eval, hlv, hhv, show hiArg.num - loArg.num ≤ lp.limit by omega, ↓reduceIte,
        hout],
      exit.holds, fun _ _ => trivial, fun _ => ⟨exit.notBreak, exit.notContinue⟩⟩

/-- The fields of an `Exp.ite` node grouped for interval soundness. This is data. -/
private structure CheckedIteNode where
  /-- the boolean condition atom -/
  cond : Atom
  /-- the true branch expression -/
  thenBranch : Exp
  /-- the false branch expression -/
  elseBranch : Exp

/-- A checked conditional expression evaluates without getting stuck and satisfies the joined
branch abstract value. -/
private theorem Exp.check_sound_ite (site : CheckSite) {node : CheckedIteNode} {av : AVal}
    (ihThen :
      ∀ a,
        node.thenBranch.check site.vars.env site.inLoop = some a →
          ∃ out,
            node.thenBranch.eval site.ctx site.vars.state.tick = some out ∧
              Exp.CheckedRun site.ctx.width site.vars.env site.inLoop a out)
    (ihElse :
      ∀ b,
        node.elseBranch.check site.vars.env site.inLoop = some b →
          ∃ out,
            node.elseBranch.eval site.ctx site.vars.state.tick = some out ∧
              Exp.CheckedRun site.ctx.width site.vars.env site.inLoop b out)
    (h :
      (Exp.ite node.cond node.thenBranch node.elseBranch).check site.vars.env site.inLoop =
        some av) :
    ∃ out,
      (Exp.ite node.cond node.thenBranch node.elseBranch).eval site.ctx site.vars.state = some out ∧
        Exp.CheckedRun site.ctx.width site.vars.env site.inLoop av out := by
  simp only [Exp.check] at h
  split at h <;> cases h
  rename_i hc ht he
  obtain ⟨condArg, _, hn⟩ := Atom.checkRange_sound site.vars hc
  have hn3 := condArg.fits
  simp only [Scalar.size] at hn3
  rcases (by omega : condArg.num = 0 ∨ condArg.num = 1) with hz | ho
  · rw [hz] at hn
    obtain ⟨out, h2, run⟩ := ihElse _ he
    exact
      ⟨out, by simp only [Exp.eval, hn, h2], run.sound, fun v hv =>
        AVal.holds_join (.inr (run.value v hv)), run.noEscape⟩
  · rw [ho] at hn
    obtain ⟨out, h2, run⟩ := ihThen _ ht
    exact
      ⟨out, by simp only [Exp.eval, hn, h2], run.sound, fun v hv =>
        AVal.holds_join (.inl (run.value v hv)), run.noEscape⟩

/-- The fields of an `Exp.letIn` node grouped for interval soundness. This is data. -/
private structure CheckedLetNode where
  /-- the bound variable's type -/
  ty : Ty
  /-- the bound expression -/
  bound : Exp
  /-- the body expression -/
  body : Exp

/-- A checked `letIn` expression evaluates without getting stuck and produces a checked run. -/
private theorem Exp.check_sound_letIn (site : CheckSite) {node : CheckedLetNode} {av : AVal}
    (ihBound :
      ∀ b,
        node.bound.check site.vars.env site.inLoop = some b →
          ∃ out,
            node.bound.eval site.ctx site.vars.state.tick = some out ∧
              Exp.CheckedRun site.ctx.width site.vars.env site.inLoop b out)
    (ihBody :
      ∀ (env' : AEnv) (st' : State),
        AEnv.Sound site.ctx.width env' st'.cells →
          node.body.check env' site.inLoop = some av →
          ∃ out,
            node.body.eval site.ctx st' = some out ∧
              Exp.CheckedRun site.ctx.width env' site.inLoop av out)
    (h : (Exp.letIn node.ty node.bound node.body).check site.vars.env site.inLoop = some av) :
    ∃ out,
      (Exp.letIn node.ty node.bound node.body).eval site.ctx site.vars.state = some out ∧
        Exp.CheckedRun site.ctx.width site.vars.env site.inLoop av out := by
  simp only [Exp.check] at h
  split at h <;> try contradiction
  rename_i b hb
  obtain ⟨out1, h1, run1⟩ := ihBound b hb
  obtain ⟨signal, st1⟩ := out1
  cases signal with
  | normal
    v =>
    have hb' : (if node.body.assigns 0 then b.widen else b).Holds site.ctx.width v := by
      split
      · exact AVal.holds_widen (run1.value v rfl)
      · exact run1.value v rfl
    obtain ⟨out2, h2, run2⟩ :=
      ihBody ((if node.body.assigns 0 then b.widen else b) :: site.vars.env) (st1.push v)
        ⟨hb', run1.sound⟩ h
    exact
      ⟨out2.pop, by simp only [Exp.eval, h1, h2, Option.map_some], run2.sound.tail, run2.value,
        run2.noEscape⟩
  | _ => exact ⟨_, by simp only [Exp.eval, h1], run1.sound, nofun, run1.noEscape⟩

/-- The fields of an `Exp.assign` node grouped for interval soundness. This is data. -/
private structure CheckedAssignNode where
  /-- the target place being assigned -/
  place : Place
  /-- the right-hand side expression -/
  rhs : Exp

/-- A checked assignment evaluates without getting stuck and preserves the abstract environment. -/
private theorem Exp.check_sound_assign (site : CheckSite) {node : CheckedAssignNode} {av : AVal}
    (ihRhs :
      ∀ r,
        node.rhs.check site.vars.env site.inLoop = some r →
          ∃ out,
            node.rhs.eval site.ctx site.vars.state.tick = some out ∧
              Exp.CheckedRun site.ctx.width site.vars.env site.inLoop r out)
    (h : (Exp.assign node.place node.rhs).check site.vars.env site.inLoop = some av) :
    ∃ out,
      (Exp.assign node.place node.rhs).eval site.ctx site.vars.state = some out ∧
        Exp.CheckedRun site.ctx.width site.vars.env site.inLoop av out := by
  simp only [Exp.check] at h
  split at h <;> try contradiction
  rename_i r hr
  split at h <;> cases h
  rename_i hw
  obtain ⟨out1, h1, run1⟩ := ihRhs r hr
  obtain ⟨signal, st1⟩ := out1
  cases signal with
  | normal
    v =>
    obtain ⟨w⟩ :=
      Place.checkWrite_sound ⟨site.vars.env, st1, run1.sound⟩ ⟨r, v, run1.value v rfl⟩ hw
    exact
      ⟨.value .unit w.after, by simp only [Exp.eval, h1, w.resolves, w.writes, Option.map_some],
        .ofValue ⟨site.vars.env, w.after, w.sound⟩ trivial⟩
  | _ => exact ⟨_, by simp only [Exp.eval, h1], run1.sound, nofun, run1.noEscape⟩

/-- The fields of an `Exp.checked` node grouped for interval soundness. This is data. -/
private structure CheckedArithNode where
  /-- the checked arithmetic operation -/
  op : CheckedOp
  /-- the scalar type of the operands -/
  ty : Scalar
  /-- the left operand atom -/
  lhs : Atom
  /-- the right operand atom -/
  rhs : Atom

/-- A checked arithmetic expression evaluates without getting stuck and yields a value within its
abstract range. -/
private theorem Exp.check_sound_checked (site : CheckSite) {node : CheckedArithNode} {av : AVal}
    (h :
      (Exp.checked node.op node.ty node.lhs node.rhs).check site.vars.env site.inLoop = some av) :
    ∃ out,
      (Exp.checked node.op node.ty node.lhs node.rhs).eval site.ctx site.vars.state = some out ∧
        Exp.CheckedRun site.ctx.width site.vars.env site.inLoop av out := by
  simp only [Exp.check] at h
  split at h <;> try contradiction
  rename_i hl hr
  split at h <;> cases h
  rename_i harith
  obtain ⟨lArg, _, ha⟩ := Atom.checkRange_sound site.vars hl
  obtain ⟨rArg, _, hb⟩ := Atom.checkRange_sound site.vars hr
  obtain ⟨v, hv⟩ : ∃ v, node.op.apply site.ctx.width node.ty lArg.num rArg.num = some v := by
    cases node.op <;> simp [CheckedOp.apply, harith]
  exact
    ⟨.value v site.vars.state.tick, by simp only [Exp.eval, ha, hb, hv, Option.map_some],
      .ofValue ⟨site.vars.env, site.vars.state.tick, site.vars.sound⟩ trivial⟩

/-- The fields of an `Exp.bin` node grouped for interval soundness. This is data. -/
private structure CheckedBinNode where
  /-- the binary operation -/
  op : BinOp
  /-- the scalar type of the operands -/
  ty : Scalar
  /-- the left operand atom -/
  lhs : Atom
  /-- the right operand atom -/
  rhs : Atom

/-- A checked binary operation evaluates without getting stuck and yields a value within its
abstract range. -/
private theorem Exp.check_sound_bin (site : CheckSite) {node : CheckedBinNode} {av : AVal}
    (h : (Exp.bin node.op node.ty node.lhs node.rhs).check site.vars.env site.inLoop = some av) :
    ∃ out,
      (Exp.bin node.op node.ty node.lhs node.rhs).eval site.ctx site.vars.state = some out ∧
        Exp.CheckedRun site.ctx.width site.vars.env site.inLoop av out := by
  simp only [Exp.check] at h
  split at h <;> try contradiction
  rename_i hl hr
  obtain ⟨l, rfl, ha⟩ := Atom.checkRange_sound site.vars hl
  obtain ⟨r, rfl, hb⟩ := Atom.checkRange_sound site.vars hr
  obtain ⟨v, hv, hh⟩ := BinOp.check_sound l r h
  exact
    ⟨_, by simp only [Exp.eval, ha, hb, hv, Option.map_some],
      .ofValue ⟨site.vars.env, site.vars.state.tick, site.vars.sound⟩ hh⟩

/-- The fields of an `Exp.seq` node grouped for interval soundness. This is data. -/
private structure CheckedSeqNode where
  /-- the first expression -/
  first : Exp
  /-- the second expression -/
  second : Exp

/-- A checked sequence evaluates without getting stuck and produces a checked run. -/
private theorem Exp.check_sound_seq (site : CheckSite) {node : CheckedSeqNode} {av : AVal}
    (ihFirst :
      ∀ a,
        node.first.check site.vars.env site.inLoop = some a →
          ∃ out,
            node.first.eval site.ctx site.vars.state.tick = some out ∧
              Exp.CheckedRun site.ctx.width site.vars.env site.inLoop a out)
    (ihSecond :
      ∀ st',
        AEnv.Sound site.ctx.width site.vars.env st'.cells →
          node.second.check site.vars.env site.inLoop = some av →
          ∃ out,
            node.second.eval site.ctx st' = some out ∧
              Exp.CheckedRun site.ctx.width site.vars.env site.inLoop av out)
    (h : (Exp.seq node.first node.second).check site.vars.env site.inLoop = some av) :
    ∃ out,
      (Exp.seq node.first node.second).eval site.ctx site.vars.state = some out ∧
        Exp.CheckedRun site.ctx.width site.vars.env site.inLoop av out := by
  simp only [Exp.check] at h
  split at h <;> try contradiction
  rename_i a ha
  obtain ⟨out1, h1, run1⟩ := ihFirst a ha
  obtain ⟨signal, st1⟩ := out1
  cases signal with
  | normal _ =>
    obtain ⟨out2, h2, run2⟩ := ihSecond st1 run1.sound h
    exact ⟨out2, by simp only [Exp.eval, h1, h2], run2⟩
  | _ => exact ⟨_, by simp only [Exp.eval, h1], run1.sound, nofun, run1.noEscape⟩

/-- A checked unary operation evaluates without getting stuck and yields a value within its
abstract range. -/
private theorem Exp.check_sound_un (site : CheckSite) {op : UnOp} {ty : Scalar} {arg : Atom}
    {av : AVal} (h : (Exp.un op ty arg).check site.vars.env site.inLoop = some av) :
    ∃ out,
      (Exp.un op ty arg).eval site.ctx site.vars.state = some out ∧
        Exp.CheckedRun site.ctx.width site.vars.env site.inLoop av out := by
  simp only [Exp.check] at h
  split at h <;> try contradiction
  rename_i hr
  obtain ⟨arg', rfl, ha⟩ := Atom.checkRange_sound site.vars hr
  obtain ⟨v, hv, hh⟩ := UnOp.check_sound arg' h
  exact
    ⟨_, by simp only [Exp.eval, ha, hv, Option.map_some],
      .ofValue ⟨site.vars.env, site.vars.state.tick, site.vars.sound⟩ hh⟩

/-- A checked aggregate constructor evaluates without getting stuck and yields a value matching
the constructed abstract value. -/
private theorem Exp.check_sound_mk (site : CheckSite) {ty : Ty} {args : List Atom} {av : AVal}
    (h : (Exp.mk ty args).check site.vars.env site.inLoop = some av) :
    ∃ out,
      (Exp.mk ty args).eval site.ctx site.vars.state = some out ∧
        Exp.CheckedRun site.ctx.width site.vars.env site.inLoop av out := by
  obtain ⟨avs, havs, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨vs, hvs, hsound⟩ := Atom.mapM_check_sound site.vars havs
  exact
    ⟨_, by simp only [Exp.eval, hvs, Option.map_some],
      .ofValue ⟨site.vars.env, site.vars.state.tick, site.vars.sound⟩ (AVal.holds_ofMk ty hsound)⟩

/-- A checked enum constructor evaluates without getting stuck and yields a checked run. -/
private theorem Exp.check_sound_ctor (site : CheckSite) {ty : Ty} {tag : Nat} {payload : Atom}
    {av : AVal} (h : (Exp.ctor ty tag payload).check site.vars.env site.inLoop = some av) :
    ∃ out,
      (Exp.ctor ty tag payload).eval site.ctx site.vars.state = some out ∧
        Exp.CheckedRun site.ctx.width site.vars.env site.inLoop av out := by
  obtain ⟨_, hp, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨v, hv, -⟩ := Atom.check_sound site.vars hp
  exact
    ⟨.value (.enum tag v) site.vars.state.tick, by simp only [Exp.eval, hv, Option.map_some],
      .ofValue ⟨site.vars.env, site.vars.state.tick, site.vars.sound⟩ trivial⟩

/-- The analysis is sound: a term that the analysis accepts, run in a state whose variables its
abstract values describe, is not stuck, and its run is a checked run. The proof follows
`Exp.check` and `Exp.eval` arm by arm: each obligation the semantics tests is one the analysis
checked on the ranges, which contain the actual numbers, and a loop's iterations are covered by
`Exp.iterate_ok`. -/
public theorem Exp.check_sound (ctx : Ctx) (vars : Described ctx.width) {inLoop : Bool} (e : Exp)
    {av : AVal} (h : e.check vars.env inLoop = some av) :
    ∃ out, e.eval ctx vars.state = some out ∧ Exp.CheckedRun ctx.width vars.env inLoop av out := by
  cases e with
  | atom a =>
    obtain ⟨v, hv, hh⟩ := Atom.check_sound vars h
    exact
      ⟨_, by simp only [Exp.eval, hv, Option.map_some],
        .ofValue ⟨vars.env, vars.state.tick, vars.sound⟩ hh⟩
  | bin op ty lhs rhs =>
    exact Exp.check_sound_bin ⟨ctx, vars, inLoop⟩ (node := ⟨op, ty, lhs, rhs⟩) h
  | checked op ty lhs rhs =>
    exact Exp.check_sound_checked ⟨ctx, vars, inLoop⟩ (node := ⟨op, ty, lhs, rhs⟩) h
  | un op ty arg => exact Exp.check_sound_un ⟨ctx, vars, inLoop⟩ h
  | read p =>
    obtain ⟨rd⟩ := Place.checkRead_sound vars h
    exact
      ⟨_, by simp only [Exp.eval, rd.resolves, rd.reads, Option.map_some],
        .ofValue ⟨vars.env, vars.state.tick, vars.sound⟩ rd.holds⟩
  | mk ty args => exact Exp.check_sound_mk ⟨ctx, vars, inLoop⟩ h
  | ctor ty tag payload => exact Exp.check_sound_ctor ⟨ctx, vars, inLoop⟩ h
  | ret a =>
    obtain ⟨_, hp, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨v, hv, -⟩ := Atom.check_sound vars hp
    exact
      ⟨⟨.ret v, vars.state.tick⟩, by simp only [Exp.eval, hv, Option.map_some], vars.sound, nofun,
        fun _ => ⟨nofun, nofun⟩⟩
  | brk
  | cont =>
    simp only [Exp.check] at h
    split at h <;> cases h
    exact ⟨_, rfl, vars.sound, nofun, fun hl => by simp [hl] at *⟩
  | letIn ty bound body =>
    exact
      Exp.check_sound_letIn ⟨ctx, vars, inLoop⟩ (node := ⟨ty, bound, body⟩)
        (fun b hb => Exp.check_sound ctx ⟨vars.env, vars.state.tick, vars.sound⟩ bound hb)
        (fun env' st' hs' hb => Exp.check_sound ctx ⟨env', st', hs'⟩ body hb) h
  | assign p rhs =>
    exact
      Exp.check_sound_assign ⟨ctx, vars, inLoop⟩ (node := ⟨p, rhs⟩)
        (fun r hr => Exp.check_sound ctx ⟨vars.env, vars.state.tick, vars.sound⟩ rhs hr) h
  | seq first second =>
    exact
      Exp.check_sound_seq ⟨ctx, vars, inLoop⟩ (node := ⟨first, second⟩)
        (fun a ha => Exp.check_sound ctx ⟨vars.env, vars.state.tick, vars.sound⟩ first ha)
        (fun st' hs' hb => Exp.check_sound ctx ⟨vars.env, st', hs'⟩ second hb) h
  | ite cond thenBranch elseBranch =>
    exact
      Exp.check_sound_ite ⟨ctx, vars, inLoop⟩ (node := ⟨cond, thenBranch, elseBranch⟩)
        (fun a ha => Exp.check_sound ctx ⟨vars.env, vars.state.tick, vars.sound⟩ thenBranch ha)
        (fun b hb => Exp.check_sound ctx ⟨vars.env, vars.state.tick, vars.sound⟩ elseBranch hb) h
  | loop ty lo hi limit body =>
    exact
      Exp.check_sound_loop ⟨ctx, vars, inLoop⟩ (lp := ⟨ty, lo, hi, limit, body⟩)
        (fun env' st' bav hs' hb => Exp.check_sound ctx ⟨env', st', hs'⟩ body hb) h
  | _ => cases h

/-! ## Functions -/

/-- The abstract value of a parameter of a type: the whole range of a scalar, an array of scalars
of its length, and nothing known of any other value. The analysis does not cover reference and
slice parameters, for which this is `none`. -/
@[expose]
public def AVal.ofParam : Ty → Option AVal
  | .scalar s => some (.range s 0 s.maxAll)
  | .arr (.scalar s) len => some (.arr (some s) len)
  | .ref _ _ | .slice _ _ => none
  | _ => some .top

/-- The analysis of a function: its body is analysed with each parameter's abstract value, outside
any loop. It fails for a function with a reference or slice parameter. -/
@[expose]
public def Fn.check (f : Fn) : Bool :=
  match f.sig.params.mapM AVal.ofParam with
  | some avs => (f.body.check avs.reverse false).isSome
  | none => false

private theorem scalar_admits {width : Width} {s : Scalar} {v : Val}
    (hv : Ty.admits width (.scalar s) v = true) : ∃ n, v = .scalar s n ∧ n < s.size width := by
  cases v <;>
    simp only [Ty.admits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.false_eq_true] at hv
  exact ⟨_, by rw [hv.1], hv.2⟩

/-- An argument that fits its parameter's type is described by the parameter's abstract value. -/
private theorem AVal.holds_ofParam {width : Width} {ty : Ty} {av : AVal} {v : Val}
    (h : AVal.ofParam ty = some av) (hv : ty.admitsPassed width v = true) : av.Holds width v := by
  cases ty with
  | scalar s =>
    cases h
    obtain ⟨n, rfl, hn⟩ := scalar_admits hv
    exact AVal.holds_whole hn
  | arr elem _ =>
    cases elem <;> cases h <;> try exact trivial
    cases v <;>
      simp only [Ty.admitsPassed, Ty.admits, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at hv
    exact ⟨_, rfl, hv.1, fun x hx => scalar_admits (List.all_eq_true.mp hv.2 x hx)⟩
  | ref _ _
  | slice _ _ => cases h
  | _ =>
    cases h
    trivial

/-- Described variables appended to described variables are described. -/
private theorem AEnv.Sound.append {width : Width} {env' : AEnv} {cells' : List Val}
    (h' : AEnv.Sound width env' cells') :
    ∀ {env : AEnv} {cells : List Val},
      AEnv.Sound width env cells → AEnv.Sound width (env ++ env') (cells ++ cells')
  | [], [], _ => h'
  | _ :: _, _ :: _, h => ⟨h.1, AEnv.Sound.append h' h.2⟩

/-- Reversing described variables keeps them described. -/
private theorem AEnv.Sound.reverse {width : Width} :
    ∀ {env : AEnv} {cells : List Val},
      AEnv.Sound width env cells → AEnv.Sound width env.reverse cells.reverse
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => by
    rw [List.reverse_cons, List.reverse_cons]
    exact AEnv.Sound.append (env' := [_]) (cells' := [_]) ⟨h.1, trivial⟩ h.2.reverse

/-- Remaining parameters and argument values for an `entryCells` step. This is data. -/
private structure EntryTail where
  /-- the remaining parameter types -/
  tys : List Ty
  /-- the remaining argument values -/
  vs : List Val
  /-- the next target cell index -/
  next : Nat

/-- A parameter accepted by `AVal.ofParam` is passed by value and prepends directly to `entryCells`. -/
private theorem entryCells_nonref_of_param {ty : Ty} {av : AVal} (h : AVal.ofParam ty = some av)
    (v : Val) (tail : EntryTail) :
    ty.isByRef = false ∧
      entryCells (ty :: tail.tys) (v :: tail.vs) tail.next =
        (entryCells tail.tys tail.vs tail.next).map fun l =>
          { params := v :: l.params, targets := l.targets } := by
  cases ty with
  | ref _ _
  | slice _ _ => cases h
  | _ => exact ⟨rfl, by simp only [entryCells]⟩

/-- Arguments of parameters that the analysis covers are the parameters' entry cells as they
are, with no target cells, each is described by its parameter's abstract value, and the
parameters have no final values to give back. -/
private theorem entryCells_ofParam {width : Width} :
    ∀ {params : List Ty} {args : List Val} {avs : List AVal} (next : Nat),
      params.mapM AVal.ofParam = some avs →
        admitsArgList width params args = true →
        entryCells params args next = some ⟨args, []⟩ ∧
          AEnv.Sound width avs args ∧ ∀ st : State, finalValues st params next = some []
  | [], [], _, _, h, _ => by
    cases h
    exact ⟨rfl, trivial, fun _ => rfl⟩
  | ty :: tys, v :: vs, _, next, h, hargs => by
    simp only [List.mapM_cons, bind, Option.bind] at h
    cases ha : AVal.ofParam ty with
    | none => simp [ha] at h
    | some av =>
      simp only [ha] at h
      cases hrest : tys.mapM AVal.ofParam with
      | none => simp [hrest] at h
      | some avs' =>
        simp only [hrest, pure, Option.some.injEq] at h
        subst h
        simp only [admitsArgList, Bool.and_eq_true] at hargs
        obtain ⟨hentry, hsound, hfinal⟩ := entryCells_ofParam (width := width) next hrest hargs.2
        obtain ⟨hByRef, hStep⟩ := entryCells_nonref_of_param ha v ⟨tys, vs, next⟩
        exact
          ⟨by rw [hStep, hentry, Option.map_some], ⟨AVal.holds_ofParam ha hargs.1, hsound⟩,
            fun st => by simp only [finalValues, hByRef, Bool.false_eq_true, ↓reduceIte, hfinal st]⟩
  | [], _ :: _, _, _, _, hargs | _ :: _, [], _, _, _, hargs => by cases hargs

/-- A function that the analysis accepts is safe, for every spec with the function's signature.
The arguments fill the entry cells as the parameters' abstract values describe, so the soundness
of the analysis shows that the body is not stuck and does not finish with `break` or
`continue`. -/
public theorem Fn.safe_of_check {f : Fn} {width : Width} {specs : Specs} {spec : Spec}
    (hsig : spec.sig = f.sig) (h : f.check = true) : f.Safe width specs spec := by
  intro setting
  unfold Fn.check at h
  split at h <;> try contradiction
  obtain ⟨av, hav⟩ := Option.isSome_iff_exists.mp h
  have hadmits : admitsArgList width f.sig.params setting.args = true := by
    have := setting.admits
    rw [hsig] at this
    exact this
  obtain ⟨hentry, hsound, hfinal⟩ := entryCells_ofParam 0 ‹_› hadmits
  obtain ⟨out, hout, run⟩ :=
    Exp.check_sound setting.ctx
      ⟨_, { cells := setting.args.reverse, world := setting.world, steps := 0 }, hsound.reverse⟩
      f.body hav
  obtain ⟨hbrk, hcont⟩ := run.noEscape rfl
  dsimp only at hout
  cases hs : out.signal with
  | brk => exact absurd hs hbrk
  | cont => exact absurd hs hcont
  | normal _
  | ret
    _ =>
    simp only [Fn.meaning, hentry, List.reverse_nil, List.append_nil, hout, Signal.result, hs,
      hfinal]
    exact nofun

end Millipede.Core
