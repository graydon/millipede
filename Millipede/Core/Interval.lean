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

@[expose] public section

namespace Millipede.Core

/-- What the analysis knows of a value. This is data the analysis computes with. -/
inductive AVal where
  /-- nothing -/
  | top
  /-- a scalar of type `ty` whose number lies between `lo` and `hi` -/
  | range (ty : Scalar) (lo hi : Nat)
  /-- an aggregate of `len` fields or elements, each a scalar of type `elem` when that is given -/
  | arr (elem : Option Scalar) (len : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- The size of a scalar type on every target: `2^32` for a `usize`, the smaller of its sizes. -/
def Scalar.minSize : Scalar → Nat
  | .u64 | .i64 => 2 ^ 64
  | .u8 => 256
  | .bool => 2
  | .usize | .u32 | .i32 => 2 ^ 32

/-- The largest number of a scalar type on any target. -/
def Scalar.maxAll : Scalar → Nat
  | .u64 => 2 ^ 64 - 1
  | .u8 => 255
  | .bool => 1
  | .usize | .i64 => 2 ^ 64 - 1
  | .u32 | .i32 => 2 ^ 32 - 1

/-- The bound below which a number of a scalar type stands for itself as an integer on every
target: half the size of a signed type, and the size on every target of an unsigned one. -/
def Scalar.natBound : Scalar → Nat
  | .i64 => 9223372036854775808
  | .i32 => 2147483648
  | s => s.minSize

/-- The size of a scalar type on every target is at most its size on any one. -/
theorem Scalar.minSize_le (width : Width) (s : Scalar) : s.minSize ≤ s.size width := by
  cases s <;> simp only [Scalar.minSize, Scalar.size, Nat.le_refl]
  rcases width.valid with h | h <;> simp [h]

/-- A number below the size of its type on some target is at most the type's largest number. -/
theorem Scalar.lt_size_le_maxAll (width : Width) (s : Scalar) (n : Nat) (h : n < s.size width) :
    n ≤ s.maxAll := by
  cases s <;> simp only [Scalar.maxAll, Scalar.size] at h ⊢ <;> try omega
  rcases width.valid with hw | hw <;> simp only [hw] at h <;> omega

/-- A number below a type's `natBound` is below its size. -/
theorem Scalar.lt_size_of_lt (width : Width) {s : Scalar} {n : Nat} (h : n < s.natBound) :
    n < s.size width := by
  have := Scalar.minSize_le width s
  have : s.natBound ≤ s.minSize := by cases s <;> simp [Scalar.natBound, Scalar.minSize]
  omega

/-- A number below a type's `natBound` stands for itself. -/
theorem Scalar.toInt_of_lt (width : Width) {s : Scalar} {n : Nat} (h : n < s.natBound) :
    s.toInt width n = n := by
  unfold Scalar.toInt
  cases hs : s.signed
  · simp
  · rcases Scalar.signed_cases hs with rfl | rfl <;> simp only [Scalar.natBound] at h
    · have size : Scalar.size width .i64 = 18446744073709551616 := rfl
      rw [ite_eq_right_iff.mpr (fun c => by
        simp only [Bool.true_and, decide_eq_true_eq, size] at c; omega)]
    · have size : Scalar.size width .i32 = 4294967296 := rfl
      rw [ite_eq_right_iff.mpr (fun c => by
        simp only [Bool.true_and, decide_eq_true_eq, size] at c; omega)]

/-- An integer that is a number below a type's `natBound` fits the type, as that number. -/
theorem Scalar.fits_ofInt_of_lt (width : Width) {s : Scalar} {n : Nat} (h : n < s.natBound) :
    s.fits width n = true ∧ s.ofInt width n = n := by
  have lt := Scalar.lt_size_of_lt width h
  refine ⟨?_, by
    simp only [Scalar.ofInt]
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast lt)]; rfl⟩
  cases hs : s.signed
  · simp only [Scalar.fits, Scalar.minInt, Scalar.maxInt, hs, Bool.false_eq_true, ↓reduceIte,
      decide_eq_true_eq]
    omega
  · rcases Scalar.signed_cases hs with rfl | rfl <;> simp only [Scalar.natBound] at h
    · rw [Scalar.fits_i64]; simp only [decide_eq_true_eq]; omega
    · rw [Scalar.fits_i32]; simp only [decide_eq_true_eq]; omega

/-- Whether an element is a scalar of a type, when a type is given. -/
def AVal.ElemHolds (width : Width) : Option Scalar → Val → Prop
  | some s, v => ∃ n, v = .scalar s n ∧ n < s.size width
  | none, _ => True

/-- A value is described by an abstract value. -/
def AVal.Holds (width : Width) : AVal → Val → Prop
  | .top, _ => True
  | .range ty lo hi, v => ∃ n, v = .scalar ty n ∧ lo ≤ n ∧ n ≤ hi ∧ n < ty.size width
  | .arr elem len, v => ∃ elems, v = .agg elems ∧ elems.length = len ∧
      ∀ x ∈ elems, AVal.ElemHolds width elem x

/-- The abstract value of an element of an array whose elements are of type `elem`. -/
def AVal.ofElem : Option Scalar → AVal
  | some s => .range s 0 s.maxAll
  | none => .top

/-- Whether everything one abstract value describes is described by another. -/
def AVal.le : AVal → AVal → Bool
  | _, .top => true
  | .range s lo hi, .range s' lo' hi' => s == s' && lo' ≤ lo && hi ≤ hi'
  | .arr elem len, .arr elem' len' => elem == elem' && len == len'
  | _, _ => false

/-- An abstract value that describes everything either of two describes. -/
def AVal.join : AVal → AVal → AVal
  | .range s lo hi, .range s' lo' hi' => if s = s' then .range s (min lo lo') (max hi hi') else .top
  | .arr elem len, .arr elem' len' => if elem = elem' ∧ len = len' then .arr elem len else .top
  | _, _ => .top

/-- The abstract value of a variable that the term assigns: the whole range of its type. -/
def AVal.widen : AVal → AVal
  | .range s _ _ => .range s 0 s.maxAll
  | v => v

/-- What the analysis knows of the variables, innermost first. -/
abbrev AEnv := List AVal

/-- Each variable's value is described by its abstract value. -/
def AEnv.Sound (width : Width) : AEnv → List Val → Prop
  | [], [] => True
  | a :: as, v :: vs => a.Holds width v ∧ AEnv.Sound width as vs
  | [], _ :: _ | _ :: _, [] => False

/-! ## The analysis -/

/-- The abstract value of an atom, and whether the atom has a value at all: a variable that
exists, a literal that fits, or unit. -/
def Atom.check (env : AEnv) : Atom → Option AVal
  | .var idx => env[idx]?
  | .lit ty value => if value < ty.minSize then some (.range ty value value) else none
  | .unit => some .top

/-- The range of an atom that is a scalar of type `ty`. -/
def Atom.checkRange (env : AEnv) (ty : Scalar) (a : Atom) : Option (Nat × Nat) :=
  match a.check env with
  | some (.range ty' lo hi) => if ty' = ty then some (lo, hi) else none
  | _ => none

/-- The abstract value of a signed operation on ranges of numbers below the type's `natBound`,
which stand for themselves, so the operation is the unsigned one. -/
def BinOp.checkSigned (op : BinOp) (ty : Scalar) (a b : Nat × Nat) : Option AVal :=
  match op with
  | .add => if a.2 + b.2 < ty.natBound then some (.range ty (a.1 + b.1) (a.2 + b.2)) else none
  | .sub => if b.2 ≤ a.1 then some (.range ty (a.1 - b.2) (a.2 - b.1)) else none
  | .mul => if a.2 * b.2 < ty.natBound then some (.range ty (a.1 * b.1) (a.2 * b.2)) else none
  | .div | .mod => if 0 < b.1 then some (.range ty 0 a.2) else none
  | .shr => if b.2 < ty.shiftBits then some (.range ty 0 a.2) else none
  | _ => none

/-- The abstract value of a binary operation on ranges, when its obligation holds on them. -/
def BinOp.check (op : BinOp) (ty : Scalar) (a b : Nat × Nat) : Option AVal :=
  let whole := AVal.range ty 0 ty.maxAll
  -- a signed operation is analysed on numbers that stand for themselves, and a negative number
  -- is left to the other tactics
  if ty.signed && op.isSigned && op != .lt && op != .le then
    if a.2 < ty.natBound ∧ b.2 < ty.natBound then op.checkSigned ty a b else none
  else
  match op with
  | .add => if ty.hasArith ∧ a.2 + b.2 < ty.minSize then some (.range ty (a.1 + b.1) (a.2 + b.2))
    else none
  | .sub => if ty.hasArith ∧ b.2 ≤ a.1 then some (.range ty (a.1 - b.2) (a.2 - b.1)) else none
  | .mul => if ty.hasArith ∧ a.2 * b.2 < ty.minSize then some (.range ty (a.1 * b.1) (a.2 * b.2))
    else none
  | .div => if ty.hasArith ∧ 0 < b.1 then some (.range ty 0 a.2) else none
  | .mod => if ty.hasArith ∧ 0 < b.1 then some (.range ty 0 a.2) else none
  | .addW | .subW | .mulW => if ty.hasWrap then some whole else none
  | .mulHi => if ty = .u64 then some (.range .u64 (a.1 * b.1 / 2 ^ 64) (a.2 * b.2 / 2 ^ 64))
    else none
  | .band | .bor | .bxor => if ty.hasBits then some whole else none
  | .shl | .shr => if ty.hasWrap ∧ b.2 < ty.shiftBits then some whole else none
  | .eq | .ne | .lt | .le => some (.range .bool 0 1)

/-- The abstract value of a unary operation on a range, when its obligation holds on it. -/
def UnOp.check (op : UnOp) (ty : Scalar) (a : Nat × Nat) : Option AVal :=
  match op with
  | .not => if ty.hasWrap ∨ ty = .bool then some (.range ty 0 ty.maxAll) else none
  | .toU64 => some (.range .u64 a.1 a.2)
  | .toU8 => if a.2 < 256 then some (.range .u8 a.1 a.2) else none
  | .toU8W => some (.range .u8 0 255)
  | .toUsize => if a.2 < 2 ^ 32 then some (.range .usize a.1 a.2) else none
  | .conv t => if ty != .bool && t != .bool && a.2 < ty.natBound && a.2 < t.natBound then
      some (.range t a.1 a.2) else none
  | .convW t => if ty.hasWrap && t.hasWrap then some (.range t 0 t.maxAll) else none

/-- The variable a place is part of, when the place does not go through a reference. -/
def Place.root? : Place → Option Nat
  | .var idx => some idx
  | .field base _ => base.root?
  | .index base _ => base.root?
  | .deref _ => none

mutual
/-- Whether a term assigns the variable `idx`, directly as a whole or as an array element. -/
def Exp.assigns (idx : Nat) : Exp → Bool
  | .letIn _ bound body => bound.assigns idx || body.assigns (idx + 1)
  | .assign p rhs => p.root? == some idx || rhs.assigns idx
  | .seq first second => first.assigns idx || second.assigns idx
  | .ite _ thenBranch elseBranch => thenBranch.assigns idx || elseBranch.assigns idx
  | .matchEnum _ arms => arms.assigns (idx + 1)
  | .switch _ _ arms dflt => arms.assigns idx || dflt.assigns idx
  | .loop _ _ _ _ body => body.assigns (idx + 1)
  | _ => false
/-- Whether some arm of a list assigns the variable `idx`. -/
def ExpList.assigns (idx : Nat) : ExpList → Bool
  | .nil => false
  | .cons arm rest => arm.assigns idx || rest.assigns idx
end

/-- The abstract value of a read of a place, when the analysis can show that the read is
defined: a variable, or an element of an array variable at an index below its length. -/
def Place.checkRead (env : AEnv) : Place → Option AVal
  | .var idx => env[idx]?
  | .index (.var idx) a =>
    match env[idx]?, a.checkRange env .usize with
    | some (.arr elem len), some (_, hi) => if hi < len then some (AVal.ofElem elem) else none
    | _, _ => none
  | _ => none

/-- Whether a write of a value described by `rhs` to a place keeps every variable described by
its abstract value, and the write is defined: a variable whose abstract value describes `rhs`,
or an element of an array variable at an index below its length. -/
def Place.checkWrite (env : AEnv) (rhs : AVal) : Place → Bool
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
def AVal.ofMk (ty : Ty) (avs : List AVal) : AVal :=
  match ty with
  | .arr (.scalar s) _ =>
    if avs.all (fun av => match av with | .range s' _ _ => s' == s | _ => false)
    then .arr (some s) avs.length else .arr none avs.length
  | _ => .arr none avs.length

/-- The analysis of a term: the abstract value of its value when it finishes normally, given the
abstract values of the variables, or `none` when the analysis cannot show that every obligation
of the term holds. `inLoop` says whether the term is inside a loop, where `break` and `continue`
are allowed. -/
def Exp.check (env : AEnv) (inLoop : Bool) : Exp → Option AVal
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
theorem AEnv.Sound.length_eq {width : Width} :
    ∀ {env : AEnv} {cells : List Val}, AEnv.Sound width env cells → env.length = cells.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp [AEnv.Sound.length_eq h.2]

/-- The variable at an index has a value, which its abstract value describes. -/
theorem AEnv.Sound.get {width : Width} :
    ∀ {env : AEnv} {cells : List Val} {i : Nat} {a : AVal}, AEnv.Sound width env cells →
      env[i]? = some a → ∃ v, cells[i]? = some v ∧ a.Holds width v
  | _ :: _, v :: _, 0, _, h, ha => by simp at ha; subst ha; exact ⟨v, rfl, h.1⟩
  | _ :: _, _ :: _, _ + 1, _, h, ha => by simpa using AEnv.Sound.get h.2 (by simpa using ha)
  | [], _, _, _, _, ha => by simp at ha

/-- Replacing a variable's value by one its abstract value describes keeps every variable
described. -/
theorem AEnv.Sound.set {width : Width} :
    ∀ {env : AEnv} {cells : List Val} {i : Nat} {a : AVal} {v : Val}, AEnv.Sound width env cells →
      env[i]? = some a → a.Holds width v → AEnv.Sound width env (cells.set i v)
  | _ :: _, _ :: _, 0, _, _, h, ha, hv => by simp at ha; subst ha; exact ⟨hv, h.2⟩
  | _ :: _, _ :: _, _ + 1, _, _, h, ha, hv => ⟨h.1, AEnv.Sound.set h.2 (by simpa using ha) hv⟩
  | [], _, _, _, _, _, ha, _ => by simp at ha

/-- What an abstract value describes, a larger one describes too. -/
theorem AVal.holds_of_le {width : Width} {a b : AVal} {v : Val} (hle : a.le b = true)
    (h : a.Holds width v) : b.Holds width v := by
  cases a <;> cases b <;> simp [AVal.le, AVal.Holds] at hle h ⊢
  · obtain ⟨n, rfl, h1, h2, h3⟩ := h; obtain ⟨⟨rfl, h4⟩, h5⟩ := hle
    exact ⟨n, rfl, by omega, by omega, h3⟩
  · obtain ⟨rfl, rfl⟩ := hle; exact h

/-- The join of two abstract values describes what either of them describes. -/
theorem AVal.holds_join {width : Width} {a b : AVal} {v : Val}
    (h : a.Holds width v ∨ b.Holds width v) : (a.join b).Holds width v := by
  rcases h with h | h <;> cases a <;> cases b <;> simp only [AVal.join] <;>
    (try split) <;> try exact trivial
  all_goals simp only [AVal.Holds] at h ⊢
  all_goals first
    | exact h
    | (obtain ⟨rfl, rfl⟩ := ‹_ ∧ _›; exact h)
    | (obtain ⟨n, rfl, h1, h2, h3⟩ := h
       first | exact ⟨n, rfl, by omega, by omega, h3⟩ | (cases ‹_ = _›; exact ⟨n, rfl, by omega, by omega, h3⟩))

/-- A number below the size of its type is described by the whole range of the type. -/
theorem AVal.holds_whole {width : Width} {ty : Scalar} {n : Nat} (h : n < ty.size width) :
    (AVal.range ty 0 ty.maxAll).Holds width (.scalar ty n) :=
  ⟨n, rfl, Nat.zero_le _, Scalar.lt_size_le_maxAll width ty n h, h⟩

/-- Widening an abstract value keeps every value it describes. -/
theorem AVal.holds_widen {width : Width} {a : AVal} {v : Val} (h : a.Holds width v) :
    a.widen.Holds width v := by
  cases a <;> try exact h
  obtain ⟨n, rfl, -, -, h3⟩ := h; exact AVal.holds_whole h3

/-- A value is described by the abstract value of an array's elements exactly when it is such an
element. -/
theorem AVal.holds_ofElem {width : Width} {elem : Option Scalar} {v : Val} :
    (AVal.ofElem elem).Holds width v ↔ AVal.ElemHolds width elem v := by
  cases elem <;> simp [AVal.ofElem, AVal.Holds, AVal.ElemHolds]
  exact ⟨fun ⟨n, h1, _, h3⟩ => ⟨n, h1, h3⟩,
    fun ⟨n, h1, h3⟩ => ⟨n, h1, Scalar.lt_size_le_maxAll width _ n h3, h3⟩⟩

/-- The variables of a run as the analysis sees them: what it knows of each variable, the state
of the run, and the fact that the abstract values describe the state's cells. This is a mix:
`env` and `state` are data, `sound` is proof. -/
structure Described (width : Width) where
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

/-- An atom that the analysis accepts has a value, which its abstract value describes. -/
theorem Atom.check_sound {width : Width} (vars : Described width) {a : Atom} {av : AVal}
    (h : a.check vars.env = some av) :
    ∃ v, a.eval width vars.state.cells = some v ∧ av.Holds width v := by
  cases a with
  | var idx => exact vars.sound.get h
  | lit ty value =>
    have := Scalar.minSize_le width ty
    simp only [Atom.check] at h; split at h <;> cases h
    exact ⟨_, by simp [Atom.eval]; omega, value, rfl, by omega, by omega, by omega⟩
  | unit => cases h; exact ⟨.unit, rfl, trivial⟩

/-- An atom that the analysis gives a range is a scalar of its type whose number lies in the
range. -/
theorem Atom.checkRange_sound {width : Width} (vars : Described width) {a : Atom} {ty : Scalar}
    {range : Nat × Nat} (h : a.checkRange vars.env ty = some range) :
    ∃ arg : Ranged width ty, arg.range = range ∧
      a.evalScalar width vars.state.cells ty = some arg.num := by
  unfold Atom.checkRange at h
  split at h <;> (try split at h) <;> cases h
  rename_i lo hi hc _; subst ty
  obtain ⟨v, hv, n, rfl, h1, h2, h3⟩ := Atom.check_sound vars hc
  exact ⟨⟨(lo, hi), n, h1, h2, h3⟩, rfl, by simp [Atom.evalScalar, hv]⟩

/-- A result that is a number below its type's `natBound` is that number, which a range around it
describes. -/
theorem Scalar.result_of_lt {width : Width} {ty : Scalar} {n lo hi : Nat} {ok : Bool}
    (h : n < ty.natBound) (hok : ok = true) (hlo : lo ≤ n) (hhi : n ≤ hi) :
    ∃ v, ty.result ok (ty.ofInt width n) = some v ∧ (AVal.range ty lo hi).Holds width v := by
  rw [(Scalar.fits_ofInt_of_lt width h).2, hok]
  exact ⟨_, rfl, n, rfl, hlo, hhi, Scalar.lt_size_of_lt width h⟩

/-- A signed operation that the analysis accepts on ranges of numbers below the type's
`natBound` is defined on every two numbers in them, and its abstract value describes the
result. -/
theorem BinOp.checkSigned_sound {width : Width} {ty : Scalar} {op : BinOp} {a1 a2 b1 b2 a b : Nat}
    {av : AVal} (ha1 : a1 ≤ a) (ha2 : a ≤ a2) (hb1 : b1 ≤ b) (hb2 : b ≤ b2)
    (aBound : a2 < ty.natBound) (bBound : b2 < ty.natBound)
    (h : op.checkSigned ty (a1, a2) (b1, b2) = some av) :
    ∃ v, op.applySigned width ty a b = some v ∧ av.Holds width v := by
  have x := Scalar.toInt_of_lt width (Nat.lt_of_le_of_lt ha2 aBound)
  have y := Scalar.toInt_of_lt width (Nat.lt_of_le_of_lt hb2 bBound)
  have res (n lo hi : Nat) (hn : n < ty.natBound) : lo ≤ n → n ≤ hi →
      ∃ v, ty.result (ty.fits width (n : Int)) (ty.ofInt width n) = some v ∧
        (AVal.range ty lo hi).Holds width v :=
    Scalar.result_of_lt hn (Scalar.fits_ofInt_of_lt width hn).1
  simp only [BinOp.checkSigned] at h
  split at h <;> (try split at h) <;> cases h <;> simp only [BinOp.applySigned, x, y]
  · rename_i hc; rw [← Int.natCast_add]; exact res (a + b) _ _ (by omega) (by omega) (by omega)
  · rename_i hc; rw [← Int.ofNat_sub (by omega)]
    exact res (a - b) _ _ (by omega) (by omega) (by omega)
  · rename_i hc; have := Nat.mul_le_mul ha2 hb2; have := Nat.mul_le_mul ha1 hb1
    rw [← Int.natCast_mul]; exact res (a * b) _ _ (by omega) (by omega) (by omega)
  · rename_i hc; have := Nat.div_le_self a b
    refine Scalar.result_of_lt (ty := ty) (n := a / b) (by omega) ?_ (Nat.zero_le _) (by omega)
    have : (b : Int) ≠ 0 := by omega
    have : (b : Int) ≠ -1 := by omega
    simp [*]; omega
  · rename_i hc; have := Nat.mod_le a b
    exact Scalar.result_of_lt (ty := ty) (n := a % b) (by omega) (by simp only [bne_iff_ne, ne_eq]; omega) (Nat.zero_le _) (by omega)
  · rename_i hc; have := Nat.shiftRight_le a b
    exact Scalar.result_of_lt (ty := ty) (n := a >>> b) (by omega) (by simp only [decide_eq_true_eq]; omega) (Nat.zero_le _) (by omega)

/-- A binary operation that the analysis accepts on two ranges is defined on every two numbers
in them, and its abstract value describes the result. -/
theorem BinOp.check_sound {width : Width} {ty : Scalar} (lhs rhs : Ranged width ty) {op : BinOp}
    {av : AVal} (h : op.check ty lhs.range rhs.range = some av) :
    ∃ v, op.apply width ty lhs.num rhs.num = some v ∧ av.Holds width v := by
  -- the proof works on the numbers and the bounds of their ranges
  obtain ⟨⟨a1, a2⟩, a, ha1, ha2, ha⟩ := lhs
  obtain ⟨⟨b1, b2⟩, b, hb1, hb2, hb⟩ := rhs
  dsimp only at h ha1 ha2 hb1 hb2 ⊢
  have hmin := Scalar.minSize_le width ty
  have hpos : 0 < ty.size width := Nat.pos_of_dvd_of_pos (Scalar.size_dvd width ty) (by decide)
  have holdsBool : ∀ flag : Bool, (AVal.range .bool 0 1).Holds width (.bool flag) := fun flag => by
    unfold Val.bool; split <;> exact ⟨_, rfl, by omega, by omega, by simp [Scalar.size]⟩
  -- a comparison gives a `Bool`, signed or not
  by_cases cmp : op = .lt ∨ op = .le
  · simp only [BinOp.check] at h
    rcases cmp with rfl | rfl <;> simp only [BinOp.isSigned, Bool.and_true, bne_self_eq_false,
      Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h <;>
      subst h <;> simp only [BinOp.apply, BinOp.applySigned, BinOp.applyNat] <;> split <;>
      exact ⟨_, rfl, holdsBool _⟩
  -- any other operation the analysis accepts reads the numbers as natural numbers
  simp only [BinOp.check] at h
  split at h
  · rename_i signed; simp only [Bool.and_eq_true] at signed
    split at h
    · have cond : (ty.signed && op.isSigned) = true := by simp [signed.1.1.1, signed.1.1.2]
      simp only [BinOp.apply, cond, ↓reduceIte]
      exact BinOp.checkSigned_sound ha1 ha2 hb1 hb2 ‹_ ∧ _›.1 ‹_ ∧ _›.2 h
    · cases h
  rename_i unsigned
  simp only [bne_iff_ne.mpr fun e => cmp (.inl e), bne_iff_ne.mpr fun e => cmp (.inr e), Bool.and_true] at unsigned
  rw [BinOp.apply_of_nat (Bool.eq_false_iff.mpr unsigned)]
  clear unsigned
  cases op <;> dsimp only at h
  case eq | ne => cases h; exact ⟨_, rfl, holdsBool _⟩
  case lt | le => simp at cmp
  case add | sub | mul =>
    split at h <;> cases h; rename_i hc
    have := Nat.mul_le_mul ha2 hb2; have := Nat.mul_le_mul ha1 hb1; simp only [BinOp.applyNat, Scalar.result]
    exact ⟨_, ite_eq_left (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hc.1, by omega⟩), _, rfl, by omega, by omega, by omega⟩
  case div | mod =>
    split at h <;> cases h; rename_i hc
    have := Nat.div_le_self a b; have := Nat.mod_le a b; simp only [BinOp.applyNat, Scalar.result]
    exact ⟨_, ite_eq_left (by simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]; exact ⟨hc.1, by omega⟩), _, rfl, Nat.zero_le _, by omega, by omega⟩
  case addW | subW | mulW =>
    split at h <;> cases h; rename_i hc; simp only [BinOp.applyNat, Scalar.result]
    exact ⟨_, ite_eq_left hc, AVal.holds_whole (Nat.mod_lt _ hpos)⟩
  case mulHi =>
    split at h <;> cases h; subst ty
    have := Nat.mul_le_mul ha2 hb2; have := Nat.mul_le_mul ha1 hb1; simp only [Scalar.size] at ha hb
    exact ⟨_, rfl, _, rfl, Nat.div_le_div_right ‹a1 * b1 ≤ a * b›, Nat.div_le_div_right ‹a * b ≤ a2 * b2›,
      (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 64)).2 (Nat.mul_lt_mul_of_lt_of_lt ha hb)⟩
  case band | bor | bxor =>
    split at h <;> cases h; rename_i hc
    obtain ⟨k, hk⟩ : ∃ k, ty.size width = 2 ^ k := by
      cases ty <;> simp only [Scalar.hasBits, Bool.false_eq_true] at hc <;>
        first | exact ⟨64, rfl⟩ | exact ⟨32, rfl⟩ | exact ⟨8, rfl⟩ | exact ⟨1, rfl⟩
    simp only [BinOp.applyNat, Scalar.result]; refine ⟨_, ite_eq_left hc, AVal.holds_whole ?_⟩; rw [hk] at ha hb ⊢
    first | exact Nat.and_lt_two_pow _ hb | exact Nat.or_lt_two_pow ha hb | exact Nat.xor_lt_two_pow ha hb
  case shl | shr =>
    split at h <;> cases h; rename_i hc; have := Nat.shiftRight_le a b; simp only [BinOp.applyNat, Scalar.result]
    refine ⟨_, ite_eq_left (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hc.1, by omega⟩), AVal.holds_whole ?_⟩
    first | exact Nat.mod_lt _ hpos | omega

/-- A unary operation that the analysis accepts on a range is defined on every number in it, and
its abstract value describes the result. -/
theorem UnOp.check_sound {width : Width} {ty : Scalar} (arg : Ranged width ty) {op : UnOp}
    {av : AVal} (h : op.check ty arg.range = some av) :
    ∃ v, op.apply width ty arg.num = some v ∧ av.Holds width v := by
  -- the proof works on the number and the bounds of its range
  obtain ⟨⟨a1, a2⟩, a, ha1, ha2, ha⟩ := arg
  dsimp only at h ha1 ha2 ⊢
  have : 2 ^ 32 - 1 ≤ width.max := by rcases width.valid with h | h <;> simp [Width.max, h]
  cases op
  -- a conversion of numbers that stand for themselves keeps them
  case conv t =>
    simp only [UnOp.check] at h; split at h <;> cases h; rename_i hc
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hc
    obtain ⟨fits, ofInt⟩ := Scalar.fits_ofInt_of_lt width (s := t) (n := a) (by omega)
    simp only [UnOp.apply, Scalar.toInt_of_lt width (s := ty) (by omega : a < ty.natBound), fits,
      Bool.and_true, ofInt, show (ty != .bool && t != .bool) = true by simp [hc.1.1.1, hc.1.1.2], ↓reduceIte]
    exact ⟨_, rfl, a, rfl, ha1, ha2, Scalar.lt_size_of_lt width (by omega)⟩
  case convW t =>
    simp only [UnOp.check] at h; split at h <;> cases h; rename_i hc
    simp only [UnOp.apply, hc, ↓reduceIte, Scalar.ofInt_toInt]
    exact ⟨_, rfl, AVal.holds_whole (Nat.mod_lt _ (Nat.pos_of_dvd_of_pos (Scalar.size_dvd width t) (by decide)))⟩
  case not =>
    simp only [UnOp.check] at h; split at h <;> cases h; rename_i hc; simp only [UnOp.apply]
    cases ty <;> simp only [Scalar.hasWrap, Bool.false_eq_true, reduceCtorEq, false_or] at hc <;>
      exact ⟨_, rfl, AVal.holds_whole (by simp only [Scalar.size] at ha ⊢; omega)⟩
  case toU64 =>
    simp only [UnOp.check] at h; cases h; have := Nat.le_of_dvd (by decide) (Scalar.size_dvd width ty)
    exact ⟨_, rfl, _, rfl, ha1, ha2, by simp only [Scalar.size]; omega⟩
  case toU8 =>
    simp only [UnOp.check] at h; split at h <;> cases h; simp only [UnOp.apply]
    exact ⟨_, ite_eq_left (by omega), _, rfl, ha1, ha2, by simp only [Scalar.size]; omega⟩
  case toU8W =>
    simp only [UnOp.check] at h; cases h
    exact ⟨_, rfl, AVal.holds_whole (by simp only [Scalar.size]; omega)⟩
  case toUsize =>
    simp only [UnOp.check] at h; split at h <;> cases h; simp only [UnOp.apply]
    refine ⟨_, ite_eq_left (by omega), _, rfl, ha1, ha2, ?_⟩
    rcases width.valid with hw | hw <;> simp only [Scalar.size, hw] <;> omega

/-! ## Reads and writes of variables -/

/-- The cell at the level of variable `idx` is that variable's cell. -/
theorem State.cellAt_var {st : State} {idx : Nat} (h : idx < st.cells.length) :
    st.cellAt (st.cells.length - 1 - idx) = st.cells[idx]? := by
  simp only [State.cellAt]
  rw [ite_eq_left (by omega), show st.cells.length - 1 - (st.cells.length - 1 - idx) = idx by omega]

/-- A read that the analysis accepts resolves to a path holding a value its abstract value
describes. -/
theorem Place.checkRead_sound {width : Width} (vars : Described width) {p : Place} {av : AVal}
    (h : p.checkRead vars.env = some av) :
    ∃ path v, p.resolve width vars.state = some path ∧ vars.state.get path = some v ∧
      av.Holds width v := by
  -- the proof works on the parts of `vars`
  obtain ⟨env, st, hs⟩ := vars
  match p, h with
  | .var idx, h =>
    obtain ⟨v, hv, hh⟩ := hs.get h
    have hi := (List.getElem?_eq_some_iff.mp hv).1
    exact ⟨⟨st.cells.length - 1 - idx, []⟩, v,
      by simp only [Place.resolve, hi, ↓reduceIte],
      by simp only [State.get, State.cellAt_var hi, hv, Val.get], hh⟩
  | .index (.var idx) a, h =>
    simp only [Place.checkRead] at h
    split at h <;> (try split at h) <;> cases h
    rename_i elem len lo hi hidx hrange _
    obtain ⟨cell, hcell, elems, rfl, rfl, helems⟩ := hs.get hidx
    obtain ⟨hi, hcell'⟩ := List.getElem?_eq_some_iff.mp hcell
    obtain ⟨⟨_, i, _, hhi, _⟩, rfl, hi'⟩ := Atom.checkRange_sound ⟨env, st, hs⟩ hrange
    have hk : i < elems.length := by dsimp only at hhi; omega
    refine ⟨⟨st.cells.length - 1 - idx, [i]⟩, elems[i],
      by simp only [Place.resolve, hi, ↓reduceIte, hi', State.get, State.cellAt_var hi, hcell,
        Val.get, hk, List.nil_append],
      by simp only [State.get, State.cellAt_var hi, hcell, Val.get, List.getElem?_eq_getElem hk],
      AVal.holds_ofElem.mpr (helems _ (List.getElem_mem hk))⟩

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

/-- A write that the analysis accepts resolves to a path that can be written, and the state after
the write keeps every variable described by its abstract value. -/
theorem Place.checkWrite_sound {width : Width} (vars : Described width) {p : Place}
    (value : DescribedVal width) (h : p.checkWrite vars.env value.abstract = true) :
    Nonempty (Place.Written vars p value.val) := by
  -- the proof works on the parts of `vars` and `value`
  obtain ⟨env, st, hs⟩ := vars
  obtain ⟨rhs, v, hv⟩ := value
  dsimp only at h ⊢
  match p, h with
  | .var idx, h =>
    simp only [Place.checkWrite] at h
    split at h <;> try contradiction
    rename_i a ha
    obtain ⟨cell, hcell, _⟩ := hs.get ha
    have hi := (List.getElem?_eq_some_iff.mp hcell).1
    have hroot := Nat.sub_sub_self (by omega : idx ≤ st.cells.length - 1)
    exact ⟨⟨⟨st.cells.length - 1 - idx, []⟩, { st with cells := st.cells.set idx v },
      by simp only [Place.resolve, hi, ↓reduceIte],
      by simp only [State.set, State.cellAt_var hi, hcell, Val.set, hroot],
      hs.set ha (AVal.holds_of_le h hv), rfl⟩⟩
  | .index (.var idx) a, h =>
    simp only [Place.checkWrite] at h
    split at h <;> try contradiction
    rename_i elem len lo hi hidx hrange
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨cell, hcell, elems, rfl, rfl, helems⟩ := hs.get hidx
    obtain ⟨hi, hcell'⟩ := List.getElem?_eq_some_iff.mp hcell
    obtain ⟨⟨_, i, _, hhi, _⟩, rfl, hi'⟩ := Atom.checkRange_sound ⟨env, st, hs⟩ hrange
    have hk : i < elems.length := by dsimp only at hhi; omega
    have hroot := Nat.sub_sub_self (by omega : idx ≤ st.cells.length - 1)
    refine ⟨⟨⟨st.cells.length - 1 - idx, [i]⟩,
      { st with cells := st.cells.set idx (.agg (elems.set i v)) },
      by simp only [Place.resolve, hi, ↓reduceIte, hi', State.get, State.cellAt_var hi, hcell,
        Val.get, hk, List.nil_append],
      by simp only [State.set, State.cellAt_var hi, hcell, Val.set, List.getElem?_eq_getElem hk,
        hroot],
      hs.set hidx ⟨_, rfl, by simp only [List.length_set], fun x hx => ?_⟩, rfl⟩⟩
    rcases List.mem_or_eq_of_mem_set hx with hx | rfl
    · exact helems x hx
    · exact AVal.holds_ofElem.mp (AVal.holds_of_le h.2 hv)

/-- Dropping the innermost variable keeps the others described. -/
theorem AEnv.Sound.tail {width : Width} {a : AVal} {env : AEnv} {cells : List Val}
    (h : AEnv.Sound width (a :: env) cells) : AEnv.Sound width env cells.tail := by
  cases cells with
  | nil => exact h.elim
  | cons _ _ => exact h.2

/-- The atoms of an aggregate that the analysis accepts have values, each described by its
abstract value. -/
theorem Atom.mapM_check_sound {width : Width} (vars : Described width) :
    ∀ {args : List Atom} {avs : List AVal}, args.mapM (Atom.check vars.env) = some avs →
      ∃ vs, args.mapM (Atom.eval width vars.state.cells) = some vs ∧ AEnv.Sound width avs vs
  | [], avs, h => by simp at h; subst h; exact ⟨[], rfl, trivial⟩
  | a :: rest, avs, h => by
    simp [List.mapM_cons, Option.bind_eq_some_iff] at h
    obtain ⟨av, ha, avs', hrest, rfl⟩ := h
    obtain ⟨v, hv, hh⟩ := Atom.check_sound vars ha
    obtain ⟨vs, hvs, hsound⟩ := Atom.mapM_check_sound vars hrest
    exact ⟨v :: vs, by simp [hv, hvs], hh, hsound⟩

/-- Values described by the abstract values of their atoms form an aggregate described by
`AVal.ofMk`. -/
theorem AVal.holds_ofMk {width : Width} (ty : Ty) {avs : List AVal} {vs : List Val}
    (h : AEnv.Sound width avs vs) : (AVal.ofMk ty avs).Holds width (.agg vs) := by
  have hlen := h.length_eq
  unfold AVal.ofMk
  split <;> (try split) <;> try exact ⟨vs, rfl, hlen.symm, fun _ _ => trivial⟩
  -- every atom is a scalar of the element type, so every value is one too
  rename_i hall
  refine ⟨vs, rfl, hlen.symm, fun x hx => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hai : i < avs.length := by omega
  obtain ⟨v, hv, hh⟩ := h.get (List.getElem?_eq_getElem hai)
  have hav := List.all_eq_true.mp hall _ (List.getElem_mem hai)
  simp only [List.getElem?_eq_getElem hi, Option.some.injEq] at hv; subst hv
  revert hh hav; cases avs[i] <;> simp [AVal.Holds, AVal.ElemHolds]
  intro hts n hv _ _ h3; subst hts; exact ⟨n, hv, h3⟩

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
  kept : ∀ (i : Nat) (st : State), start ≤ i → i < stop → holds st →
    ∃ out, body i st = some out ∧ holds out.state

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
theorem Exp.iterate_ok (inv : Exp.LoopInvariant) :
    ∀ (count counter : Nat) (st : State), inv.start ≤ counter → counter + count ≤ inv.stop →
      inv.holds st → ∃ out, Exp.iterate inv.body count counter st = some out ∧
        Exp.IterateExit inv out := by
  intro count
  induction count with
  | zero => intro counter st _ _ hp; exact ⟨_, rfl, hp, nofun, nofun⟩
  | succ count ih =>
    intro counter st h1 h2 hp
    obtain ⟨out, hout, hp'⟩ := inv.kept counter st h1 (by omega) hp
    obtain ⟨signal, st'⟩ := out
    simp only [Exp.iterate, hout]
    cases signal <;> first
      | exact ih (counter + 1) st' (by omega) (by omega) hp' | exact ⟨_, rfl, hp', nofun, nofun⟩

/-! ## Soundness of the analysis -/

/-- What the soundness of the analysis says of a run of a term: every variable is still described
by its abstract value, a normal finish has a value the term's abstract value describes, and
outside a loop the term finishes neither with `break` nor with `continue`. This is proof-only
evidence. -/
structure Exp.CheckedRun (width : Width) (env : AEnv) (inLoop : Bool) (av : AVal) (out : Outcome) :
    Prop where
  /-- every variable is described by its abstract value -/
  sound : AEnv.Sound width env out.state.cells
  /-- a normal finish has a value that `av` describes -/
  value : ∀ v, out.signal = .normal v → av.Holds width v
  /-- outside a loop, no `break` or `continue` escapes -/
  noEscape : inLoop = false → out.signal ≠ .brk ∧ out.signal ≠ .cont

/-- A normal finish with a described value in a sound state is a checked run. -/
theorem Exp.CheckedRun.ofValue {width : Width} (vars : Described width) {inLoop : Bool} {av : AVal}
    {v : Val} (hv : av.Holds width v) :
    Exp.CheckedRun width vars.env inLoop av (.value v vars.state) :=
  ⟨vars.sound, fun _ h => by cases h; exact hv, fun _ => ⟨nofun, nofun⟩⟩

/-- The analysis is sound: a term that the analysis accepts, run in a state whose variables its
abstract values describe, is not stuck, and its run is a checked run. The proof follows
`Exp.check` and `Exp.eval` arm by arm: each obligation the semantics tests is one the analysis
checked on the ranges, which contain the actual numbers, and a loop's iterations are covered by
`Exp.iterate_ok`. -/
theorem Exp.check_sound (ctx : Ctx) (vars : Described ctx.width) (inLoop : Bool) (e : Exp)
    {av : AVal} (h : e.check vars.env inLoop = some av) :
    ∃ out, e.eval ctx vars.state = some out ∧ Exp.CheckedRun ctx.width vars.env inLoop av out := by
  -- the proof works on the parts of `vars`, and rebuilds the bundle for each atom and subterm
  obtain ⟨env, st, hs⟩ := vars
  cases e with
  | atom a =>
    obtain ⟨v, hv, hh⟩ := Atom.check_sound ⟨env, st, hs⟩ h
    exact ⟨_, by simp only [Exp.eval, hv, Option.map_some], .ofValue ⟨env, st.tick, hs⟩ hh⟩
  | bin op ty lhs rhs =>
    simp only [Exp.check] at h; split at h <;> try contradiction
    rename_i hl hr
    obtain ⟨lhsArg, rfl, ha⟩ := Atom.checkRange_sound ⟨env, st, hs⟩ hl
    obtain ⟨rhsArg, rfl, hb⟩ := Atom.checkRange_sound ⟨env, st, hs⟩ hr
    obtain ⟨v, hv, hh⟩ := BinOp.check_sound lhsArg rhsArg h
    exact ⟨_, by simp only [Exp.eval, ha, hb, hv, Option.map_some], .ofValue ⟨env, st.tick, hs⟩ hh⟩
  | checked op ty lhs rhs =>
    simp only [Exp.check] at h; split at h <;> try contradiction
    rename_i hl hr; split at h <;> cases h; rename_i harith
    obtain ⟨⟨_, a, _⟩, _, ha⟩ := Atom.checkRange_sound ⟨env, st, hs⟩ hl
    obtain ⟨⟨_, b, _⟩, _, hb⟩ := Atom.checkRange_sound ⟨env, st, hs⟩ hr
    obtain ⟨v, hv⟩ : ∃ v, op.apply ctx.width ty a b = some v := by cases op <;> simp [CheckedOp.apply, harith]
    exact ⟨.value v st.tick, by simp only [Exp.eval, ha, hb, hv, Option.map_some], .ofValue ⟨env, st.tick, hs⟩ trivial⟩
  | un op ty arg =>
    simp only [Exp.check] at h; split at h <;> try contradiction
    rename_i hr
    obtain ⟨arg', rfl, ha⟩ := Atom.checkRange_sound ⟨env, st, hs⟩ hr
    obtain ⟨v, hv, hh⟩ := UnOp.check_sound arg' h
    exact ⟨_, by simp only [Exp.eval, ha, hv, Option.map_some], .ofValue ⟨env, st.tick, hs⟩ hh⟩
  | read p =>
    obtain ⟨path, v, hp, hv, hh⟩ := Place.checkRead_sound ⟨env, st, hs⟩ h
    exact ⟨_, by simp only [Exp.eval, hp, hv, Option.map_some], .ofValue ⟨env, st.tick, hs⟩ hh⟩
  | mk ty args =>
    obtain ⟨avs, havs, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨vs, hvs, hsound⟩ := Atom.mapM_check_sound ⟨env, st, hs⟩ havs
    exact ⟨_, by simp only [Exp.eval, hvs, Option.map_some], .ofValue ⟨env, st.tick, hs⟩ (AVal.holds_ofMk ty hsound)⟩
  | ctor ty tag payload =>
    obtain ⟨_, hp, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨v, hv, -⟩ := Atom.check_sound ⟨env, st, hs⟩ hp
    exact ⟨.value (.enum tag v) st.tick, by simp only [Exp.eval, hv, Option.map_some], .ofValue ⟨env, st.tick, hs⟩ trivial⟩
  | ret a =>
    obtain ⟨_, hp, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨v, hv, -⟩ := Atom.check_sound ⟨env, st, hs⟩ hp
    exact ⟨⟨.ret v, st.tick⟩, by simp only [Exp.eval, hv, Option.map_some], hs, nofun, fun _ => ⟨nofun, nofun⟩⟩
  | brk | cont =>
    simp only [Exp.check] at h; split at h <;> cases h
    exact ⟨_, rfl, hs, nofun, fun hl => by simp [hl] at *⟩
  | letIn ty bound body =>
    simp only [Exp.check] at h; split at h <;> try contradiction
    rename_i b hb
    obtain ⟨⟨signal, st1⟩, h1, run1⟩ := Exp.check_sound ctx ⟨env, st.tick, hs⟩ inLoop bound hb
    cases signal
    case normal v =>
      have hb' : (if body.assigns 0 then b.widen else b).Holds ctx.width v := by
        split
        · exact AVal.holds_widen (run1.value v rfl)
        · exact run1.value v rfl
      obtain ⟨out2, h2, run2⟩ :=
        Exp.check_sound ctx ⟨_, st1.push v, by exact ⟨hb', run1.sound⟩⟩ inLoop body h
      exact ⟨out2.pop, by simp only [Exp.eval, h1, h2, Option.map_some],
        run2.sound.tail, run2.value, run2.noEscape⟩
    -- a `break`, `continue` or `return` ends the term with the facts of the first run
    all_goals exact ⟨_, by simp only [Exp.eval, h1], run1.sound, nofun, run1.noEscape⟩
  | assign p rhs =>
    simp only [Exp.check] at h; split at h <;> try contradiction
    rename_i r hr; split at h <;> cases h; rename_i hw
    obtain ⟨⟨signal, st1⟩, h1, run1⟩ := Exp.check_sound ctx ⟨env, st.tick, hs⟩ inLoop rhs hr
    cases signal
    case normal v =>
      obtain ⟨written⟩ := Place.checkWrite_sound ⟨env, st1, run1.sound⟩ ⟨r, v, run1.value v rfl⟩ hw
      exact ⟨.value .unit written.after, by simp only [Exp.eval, h1, written.resolves, written.writes, Option.map_some],
        .ofValue ⟨env, written.after, written.sound⟩ trivial⟩
    all_goals exact ⟨_, by simp only [Exp.eval, h1], run1.sound, nofun, run1.noEscape⟩
  | seq first second =>
    simp only [Exp.check] at h; split at h <;> try contradiction
    rename_i a ha
    obtain ⟨⟨signal, st1⟩, h1, run1⟩ := Exp.check_sound ctx ⟨env, st.tick, hs⟩ inLoop first ha
    cases signal
    case normal v =>
      obtain ⟨out2, h2, run2⟩ := Exp.check_sound ctx ⟨env, st1, run1.sound⟩ inLoop second h
      exact ⟨out2, by simp only [Exp.eval, h1, h2], run2⟩
    all_goals exact ⟨_, by simp only [Exp.eval, h1], run1.sound, nofun, run1.noEscape⟩
  | ite cond thenBranch elseBranch =>
    simp only [Exp.check] at h; split at h <;> cases h; rename_i rc a b hc ht he
    obtain ⟨⟨_, n, _, _, hn3⟩, _, hn⟩ := Atom.checkRange_sound ⟨env, st, hs⟩ hc
    have : n < 2 := by simpa [Scalar.size] using hn3
    rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
    · obtain ⟨out, h2, run⟩ := Exp.check_sound ctx ⟨env, st.tick, hs⟩ inLoop elseBranch he
      exact ⟨out, by simp only [Exp.eval, hn, h2], run.sound, fun v hv => AVal.holds_join (.inr (run.value v hv)), run.noEscape⟩
    · obtain ⟨out, h2, run⟩ := Exp.check_sound ctx ⟨env, st.tick, hs⟩ inLoop thenBranch ht
      exact ⟨out, by simp only [Exp.eval, hn, h2], run.sound, fun v hv => AVal.holds_join (.inl (run.value v hv)), run.noEscape⟩
  | loop ty lo hi limit body =>
    simp only [Exp.check] at h; split at h <;> try contradiction
    rename_i hlo hhi; split at h <;> try contradiction
    obtain ⟨bav, hbody, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨⟨_, lv, hl1, _, _⟩, rfl, hlv⟩ := Atom.checkRange_sound ⟨env, st, hs⟩ hlo
    obtain ⟨⟨_, hv, _, hh2, hh3⟩, rfl, hhv⟩ := Atom.checkRange_sound ⟨env, st, hs⟩ hhi
    dsimp only at hl1 hh2
    obtain ⟨out, hout, exit⟩ :=
      Exp.iterate_ok ⟨fun i s => (body.eval ctx (s.push (.scalar ty i))).map Outcome.pop,
          lv, lv + (hv - lv), fun s => AEnv.Sound ctx.width env s.cells, fun i s h1 h2 hs' => by
            obtain ⟨out, hout, run⟩ := Exp.check_sound ctx
              ⟨_, s.push (.scalar ty i), by exact ⟨⟨_, rfl, by omega, by omega, by omega⟩, hs'⟩⟩ true body hbody
            exact ⟨out.pop, by simp only [hout, Option.map_some], run.sound.tail⟩⟩
        (hv - lv) lv st.tick (Nat.le_refl _) (Nat.le_refl _) hs
    refine ⟨out, ?_, exit.holds, fun _ _ => trivial, fun _ => ⟨exit.notBreak, exit.notContinue⟩⟩
    simp only [Exp.eval, hlv, hhv, show hv - lv ≤ limit by omega, ↓reduceIte]; exact hout
  | borrow | borrow2 | slice | len | call | matchEnum | switch => cases h

/-! ## Functions -/

/-- The abstract value of a parameter of a type: the whole range of a scalar, an array of scalars
of its length, and nothing known of any other value. The analysis does not cover reference and
slice parameters, for which this is `none`. -/
def AVal.ofParam : Ty → Option AVal
  | .scalar s => some (.range s 0 s.maxAll)
  | .arr (.scalar s) len => some (.arr (some s) len)
  | .ref _ _ | .slice _ _ => none
  | _ => some .top

/-- The analysis of a function: its body is analysed with each parameter's abstract value, outside
any loop. It fails for a function with a reference or slice parameter. -/
def Fn.check (f : Fn) : Bool :=
  match f.sig.params.mapM AVal.ofParam with
  | some avs => (f.body.check avs.reverse false).isSome
  | none => false

private theorem scalar_admits {width : Width} {s : Scalar} {v : Val}
    (hv : Ty.admits width (.scalar s) v = true) : ∃ n, v = .scalar s n ∧ n < s.size width := by
  cases v with
  | scalar s' n =>
    simp only [Ty.admits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
    exact ⟨n, hv.1 ▸ rfl, hv.2⟩
  | _ => simp [Ty.admits] at hv

/-- An argument that fits its parameter's type is described by the parameter's abstract value. -/
theorem AVal.holds_ofParam {width : Width} {ty : Ty} {av : AVal} {v : Val}
    (h : AVal.ofParam ty = some av) (hv : ty.admitsPassed width v = true) : av.Holds width v := by
  cases ty with
  | scalar s => cases h; obtain ⟨n, rfl, hn⟩ := scalar_admits hv; exact AVal.holds_whole hn
  | arr elem len =>
    cases elem with
    | scalar s =>
      cases h; cases v with
      | agg elems =>
        simp only [Ty.admitsPassed, Ty.admits, Bool.and_eq_true, beq_iff_eq] at hv
        exact ⟨elems, rfl, hv.1, fun x hx => scalar_admits (List.all_eq_true.mp hv.2 x hx)⟩
      | _ => simp [Ty.admitsPassed, Ty.admits] at hv
    | _ => cases h; trivial
  | ref _ _ | slice _ _ => cases h
  | _ => cases h; trivial

/-- Described variables appended to described variables are described. -/
theorem AEnv.Sound.append {width : Width} {env' : AEnv} {cells' : List Val}
    (h' : AEnv.Sound width env' cells') :
    ∀ {env : AEnv} {cells : List Val}, AEnv.Sound width env cells →
      AEnv.Sound width (env ++ env') (cells ++ cells')
  | [], [], _ => h'
  | _ :: _, _ :: _, h => ⟨h.1, AEnv.Sound.append h' h.2⟩

/-- Reversing described variables keeps them described. -/
theorem AEnv.Sound.reverse {width : Width} :
    ∀ {env : AEnv} {cells : List Val}, AEnv.Sound width env cells →
      AEnv.Sound width env.reverse cells.reverse
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => by
    simpa using AEnv.Sound.append (env' := [_]) (cells' := [_]) ⟨h.1, trivial⟩ h.2.reverse

/-- Arguments of parameters that the analysis covers are the parameters' entry cells as they
are, with no target cells, each is described by its parameter's abstract value, and the
parameters have no final values to give back. -/
theorem entryCells_ofParam {width : Width} :
    ∀ {params : List Ty} {args : List Val} {avs : List AVal} (next : Nat),
      params.mapM AVal.ofParam = some avs → admitsArgList width params args = true →
        entryCells params args next = some ⟨args, []⟩ ∧ AEnv.Sound width avs args ∧
          ∀ st : State, finalValues st params next = some []
  | [], [], avs, _, h, _ => by simp at h; subst h; exact ⟨rfl, trivial, fun _ => rfl⟩
  | ty :: tys, v :: vs, avs, next, h, hargs => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨av, ha, avs', hrest, rfl⟩ := h
    simp only [admitsArgList, Bool.and_eq_true] at hargs
    obtain ⟨hentry, hsound, hfinal⟩ := entryCells_ofParam (width := width) next hrest hargs.2
    obtain ⟨hEntry, hByRef⟩ :
        entryCells (ty :: tys) (v :: vs) next = some ⟨v :: vs, []⟩ ∧ ty.isByRef = false := by
      cases ty <;> simp only [AVal.ofParam] at ha <;> (try cases ha) <;>
        exact ⟨by simp only [entryCells, hentry, Option.map_some], rfl⟩
    exact ⟨hEntry, ⟨AVal.holds_ofParam ha hargs.1, hsound⟩, fun st => by
      simp only [finalValues, hByRef, Bool.false_eq_true, ↓reduceIte, hfinal st]⟩
  | [], _ :: _, _, _, _, hargs | _ :: _, [], _, _, _, hargs => by simp [admitsArgList] at hargs

/-- A function that the analysis accepts is safe, for every spec with the function's signature.
The arguments fill the entry cells as the parameters' abstract values describe, so the soundness
of the analysis shows that the body is not stuck and does not finish with `break` or
`continue`. -/
theorem Fn.safe_of_check {f : Fn} {width : Width} {specs : Specs} {spec : Spec}
    (hsig : spec.sig = f.sig) (h : f.check = true) : f.Safe width specs spec := by
  intro setting
  unfold Fn.check at h
  split at h <;> try contradiction
  rename_i avs havs
  obtain ⟨av, hav⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨hentry, hsound, hfinal⟩ := entryCells_ofParam 0 havs (hsig ▸ setting.admits)
  -- the body starts with the arguments in its cells, described by the parameters' values
  obtain ⟨out, hout, run⟩ := Exp.check_sound setting.ctx
    ⟨avs.reverse, { cells := setting.args.reverse, world := setting.world, steps := 0 },
      hsound.reverse⟩ false f.body hav
  obtain ⟨hbrk, hcont⟩ := run.noEscape rfl
  cases hs : out.signal <;> simp_all [Fn.meaning, Signal.result]

end Millipede.Core
