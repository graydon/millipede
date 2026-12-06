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
operand is at most `2^32 - 1`.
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
  | .u64 => 2 ^ 64
  | .u8 => 256
  | .bool => 2
  | .usize => 2 ^ 32

/-- The largest number of a scalar type on any target. -/
def Scalar.maxAll : Scalar → Nat
  | .u64 => 2 ^ 64 - 1
  | .u8 => 255
  | .bool => 1
  | .usize => 2 ^ 64 - 1

/-- The size of a scalar type on every target is at most its size on any one. -/
theorem Scalar.minSize_le (width : Width) (s : Scalar) : s.minSize ≤ s.size width := by
  cases s <;> simp [Scalar.minSize, Scalar.size]
  rcases width.valid with h | h <;> simp [h]

/-- A number below the size of its type on some target is at most the type's largest number. -/
theorem Scalar.lt_size_le_maxAll (width : Width) (s : Scalar) (n : Nat) (h : n < s.size width) :
    n ≤ s.maxAll := by
  cases s <;> simp [Scalar.maxAll, Scalar.size] at h ⊢ <;> try omega
  rcases width.valid with hw | hw <;> simp [hw] at h <;> omega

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

/-- The abstract value of a binary operation on ranges, when its obligation holds on them. -/
def BinOp.check (op : BinOp) (ty : Scalar) (a b : Nat × Nat) : Option AVal :=
  let whole := AVal.range ty 0 ty.maxAll
  match op with
  | .add => if ty.hasArith ∧ a.2 + b.2 < ty.minSize then some (.range ty (a.1 + b.1) (a.2 + b.2))
    else none
  | .sub => if ty.hasArith ∧ b.2 ≤ a.1 then some (.range ty (a.1 - b.2) (a.2 - b.1)) else none
  | .mul => if ty.hasArith ∧ a.2 * b.2 < ty.minSize then some (.range ty (a.1 * b.1) (a.2 * b.2))
    else none
  | .div => if ty.hasArith ∧ 0 < b.1 then some (.range ty 0 a.2) else none
  | .mod => if ty.hasArith ∧ 0 < b.1 then some (.range ty 0 a.2) else none
  | .addW | .subW | .mulW => if ty.hasWrap then some whole else none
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
    | some _, some _ => if ty.hasArith then some .top else none
    | _, _ => none
  | .un op ty arg =>
    match arg.checkRange env ty with
    | some a => op.check ty a
    | none => none
  | .read p => p.checkRead env
  | .borrow _ _ => none
  | .borrow2 _ _ => none
  | .slice _ _ _ _ => none
  | .len _ => none
  | .mk ty args => (args.mapM (Atom.check env)).map (AVal.ofMk ty)
  | .ctor _ _ payload => (payload.check env).map fun _ => .top
  | .call _ _ _ => none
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
  | .matchEnum _ _ => none
  | .switch _ _ _ _ => none
  | .loop ty lo hi limit body =>
    match lo.checkRange env ty, hi.checkRange env ty with
    | some (l, _), some (_, h) =>
      if h - l ≤ limit then (body.check (.range ty l (h - 1) :: env) true).map fun _ => .top
      else none
    | _, _ => none
  | .brk => if inLoop then some .top else none
  | .cont => if inLoop then some .top else none
  | .ret a => (a.check env).map fun _ => .top

/-! ## Soundness of the abstract values -/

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
  · obtain ⟨n, rfl, h1, h2, h3⟩ := h
    obtain ⟨⟨rfl, h4⟩, h5⟩ := hle
    exact ⟨n, rfl, by omega, by omega, h3⟩
  · obtain ⟨rfl, rfl⟩ := hle
    exact h

/-- The join of two abstract values describes what the first describes. -/
theorem AVal.holds_join_left {width : Width} {a b : AVal} {v : Val} (h : a.Holds width v) :
    (a.join b).Holds width v := by
  cases a <;> cases b <;> simp only [AVal.join] <;> (try split) <;> simp_all [AVal.Holds]
  · obtain ⟨n, rfl, h1, h2, h3⟩ := h
    exact ⟨n, rfl, by omega, by omega, h3⟩

/-- The join of two abstract values describes what the second describes. -/
theorem AVal.holds_join_right {width : Width} {a b : AVal} {v : Val} (h : b.Holds width v) :
    (a.join b).Holds width v := by
  cases a <;> cases b <;> simp only [AVal.join] <;> (try split) <;> simp_all [AVal.Holds]
  · obtain ⟨n, rfl, h1, h2, h3⟩ := h
    exact ⟨n, rfl, by omega, by omega, h3⟩

/-- Widening an abstract value keeps every value it describes. -/
theorem AVal.holds_widen {width : Width} {a : AVal} {v : Val} (h : a.Holds width v) :
    a.widen.Holds width v := by
  cases a <;> simp [AVal.widen, AVal.Holds] at h ⊢
  · obtain ⟨n, rfl, _, _, h3⟩ := h
    exact ⟨n, rfl, Scalar.lt_size_le_maxAll width _ n h3, h3⟩
  · exact h

/-- An element of a scalar type is described by the abstract value of its type's elements. -/
theorem AVal.holds_ofElem {width : Width} {elem : Option Scalar} {v : Val}
    (h : AVal.ElemHolds width elem v) : (AVal.ofElem elem).Holds width v := by
  cases elem <;> simp [AVal.ofElem, AVal.Holds, AVal.ElemHolds] at h ⊢
  obtain ⟨n, rfl, h1⟩ := h
  exact ⟨n, rfl, Scalar.lt_size_le_maxAll width _ n h1, h1⟩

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
    simp only [Atom.check] at h
    split at h
    · cases h
      have := Scalar.minSize_le width ty
      exact ⟨_, by simp [Atom.eval]; omega, value, rfl, by omega, by omega, by omega⟩
    · cases h
  | unit => cases h; exact ⟨.unit, rfl, trivial⟩

/-- An atom that the analysis gives a range is a scalar of its type whose number lies in the
range. -/
theorem Atom.checkRange_sound {width : Width} (vars : Described width) {a : Atom} {ty : Scalar}
    {range : Nat × Nat} (h : a.checkRange vars.env ty = some range) :
    ∃ arg : Ranged width ty, arg.range = range ∧
      a.evalScalar width vars.state.cells ty = some arg.num := by
  unfold Atom.checkRange at h
  split at h
  · rename_i ty' lo' hi' hc
    split at h
    · cases h; subst ty'
      obtain ⟨v, hv, n, rfl, h1, h2, h3⟩ := Atom.check_sound vars hc
      exact ⟨⟨(lo', hi'), n, h1, h2, h3⟩, rfl, by simp [Atom.evalScalar, hv]⟩
    · cases h
  · cases h

/-- A number below the size of its type is described by the whole range of the type. -/
theorem AVal.holds_whole {width : Width} {ty : Scalar} {n : Nat} (h : n < ty.size width) :
    (AVal.range ty 0 ty.maxAll).Holds width (.scalar ty n) :=
  ⟨n, rfl, Nat.zero_le _, Scalar.lt_size_le_maxAll width ty n h, h⟩

/-- Every scalar type has a value. -/
theorem Scalar.size_pos (width : Width) (ty : Scalar) : 0 < ty.size width := by
  cases ty <;> simp [Scalar.size] <;> exact Nat.two_pow_pos _

/-- The size of a type with bitwise operations is a power of two. -/
theorem Scalar.size_eq_pow {width : Width} {ty : Scalar} (h : ty.hasBits = true) :
    ∃ k, ty.size width = 2 ^ k := by
  cases ty <;> simp [Scalar.hasBits] at h <;> simp [Scalar.size]
  · exact ⟨64, rfl⟩
  · exact ⟨8, rfl⟩
  · exact ⟨1, rfl⟩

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
  have hpos := Scalar.size_pos width ty
  cases op <;> simp only [BinOp.check] at h <;> (try split at h) <;> (try cases h) <;>
    simp only [BinOp.apply, Scalar.result]
  all_goals first
    | refine ⟨_, rfl, ?_⟩
    | (rename_i hc; refine ⟨_, ite_eq_left ?_, ?_⟩)
  -- add, sub, mul: the test of the operation holds, and the result lies in the range
  · simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hc.1, by omega⟩
  · exact ⟨_, rfl, by omega, by omega, by omega⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hc.1, by omega⟩
  · exact ⟨_, rfl, by omega, by omega, by omega⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hc.1, by have := Nat.mul_le_mul ha2 hb2; omega⟩
  · have := Nat.mul_le_mul ha2 hb2
    have := Nat.mul_le_mul ha1 hb1
    exact ⟨_, rfl, by omega, by omega, by omega⟩
  -- div, mod: the divisor is not zero, and the result is at most the dividend
  · simp only [Bool.and_eq_true, bne_iff_ne]; exact ⟨hc.1, by omega⟩
  · have := Nat.div_le_self a b
    exact ⟨_, rfl, Nat.zero_le _, by omega, by omega⟩
  · simp only [Bool.and_eq_true, bne_iff_ne]; exact ⟨hc.1, by omega⟩
  · have := Nat.mod_le a b
    exact ⟨_, rfl, Nat.zero_le _, by omega, by omega⟩
  -- the wrapping operations: the result is reduced modulo the size
  all_goals first
    | exact hc
    | exact hc.1
    | (simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hc)
    | exact AVal.holds_whole (Nat.mod_lt _ hpos)
    | skip
  -- the bitwise operations: the size is a power of two, which the result stays below
  · obtain ⟨k, hk⟩ := Scalar.size_eq_pow (width := width) hc
    exact AVal.holds_whole (by rw [hk] at hb ⊢; exact Nat.and_lt_two_pow a hb)
  · obtain ⟨k, hk⟩ := Scalar.size_eq_pow (width := width) hc
    exact AVal.holds_whole (by rw [hk] at ha hb ⊢; exact Nat.or_lt_two_pow ha hb)
  · obtain ⟨k, hk⟩ := Scalar.size_eq_pow (width := width) hc
    exact AVal.holds_whole (by rw [hk] at ha hb ⊢; exact Nat.xor_lt_two_pow ha hb)
  -- the shifts: the shift is below the width, and a right shift does not grow
  · simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hc.1, by omega⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hc.1, by omega⟩
  · exact AVal.holds_whole (Nat.lt_of_le_of_lt (Nat.shiftRight_le a b) ha)
  -- the comparisons: the result is 0 or 1
  all_goals
    unfold Val.bool
    split <;> exact ⟨_, rfl, by omega, by omega, by simp [Scalar.size]⟩

/-- No scalar type is larger than a `UInt64`. -/
theorem Scalar.size_le_u64 (width : Width) (ty : Scalar) : ty.size width ≤ 2 ^ 64 := by
  cases ty <;> simp [Scalar.size]
  rcases width.valid with h | h <;> simp [h]

/-- `Word.max` is at least `2^32 - 1` on every target. -/
theorem Width.le_max (width : Width) : 2 ^ 32 - 1 ≤ width.max := by
  rcases width.valid with h | h <;> simp [Width.max, h]

/-- A unary operation that the analysis accepts on a range is defined on every number in it, and
its abstract value describes the result. -/
theorem UnOp.check_sound {width : Width} {ty : Scalar} (arg : Ranged width ty) {op : UnOp}
    {av : AVal} (h : op.check ty arg.range = some av) :
    ∃ v, op.apply width ty arg.num = some v ∧ av.Holds width v := by
  -- the proof works on the number and the bounds of its range
  obtain ⟨⟨a1, a2⟩, a, ha1, ha2, ha⟩ := arg
  dsimp only at h ha1 ha2 ⊢
  have := Scalar.size_le_u64 width ty
  have := Width.le_max width
  cases op <;> simp only [UnOp.check] at h <;> (try split at h) <;> (try cases h) <;>
    simp only [UnOp.apply]
  · rename_i hc
    cases ty <;> simp [Scalar.hasWrap] at hc <;> simp only
    all_goals exact ⟨_, rfl, AVal.holds_whole (by simp [Scalar.size] at ha ⊢; omega)⟩
  · exact ⟨_, rfl, ⟨_, rfl, ha1, ha2, by simp [Scalar.size]; omega⟩⟩
  · rename_i hc
    exact ⟨_, ite_eq_left (by omega), ⟨_, rfl, ha1, ha2, by simp [Scalar.size]; omega⟩⟩
  · exact ⟨_, rfl, AVal.holds_whole (by simp [Scalar.size]; omega)⟩
  · rename_i hc
    refine ⟨_, ite_eq_left (by omega), ⟨_, rfl, ha1, ha2, ?_⟩⟩
    simp only [Scalar.size]
    rcases width.valid with hw | hw <;> simp [hw] <;> omega

/-- A value described by the abstract value of an array's elements is such an element. -/
theorem AVal.elemHolds_of_ofElem {width : Width} {elem : Option Scalar} {v : Val}
    (h : (AVal.ofElem elem).Holds width v) : AVal.ElemHolds width elem v := by
  cases elem <;> simp [AVal.ofElem, AVal.Holds, AVal.ElemHolds] at h ⊢
  obtain ⟨n, rfl, _, h3⟩ := h
  exact ⟨n, rfl, h3⟩

/-! ## Reads and writes of variables -/

theorem State.cellAt_var {st : State} {idx : Nat} (h : idx < st.cells.length) :
    st.cellAt (st.cells.length - 1 - idx) = st.cells[idx]? := by
  simp only [State.cellAt]
  rw [ite_eq_left (by omega), show st.cells.length - 1 - (st.cells.length - 1 - idx) = idx by omega]

/-- The value at a path that starts at variable `idx` is selected from that variable's cell. -/
theorem State.get_var {st : State} {idx : Nat} {sel : List Nat} (h : idx < st.cells.length) :
    st.get ⟨st.cells.length - 1 - idx, sel⟩ = (st.cells[idx]?).bind (·.get sel) := by
  simp only [State.get, State.cellAt_var h]
  cases st.cells[idx]? <;> rfl

/-- A write at a path that starts at variable `idx` replaces part of that variable's cell. -/
theorem State.set_var {st : State} {idx : Nat} {sel : List Nat} {v : Val}
    (h : idx < st.cells.length) :
    st.set ⟨st.cells.length - 1 - idx, sel⟩ v =
      match st.cells[idx]? with
      | some cell => (cell.set sel v).map fun cell' => { st with cells := st.cells.set idx cell' }
      | none => none := by
  simp only [State.set, State.cellAt_var h]
  rw [show st.cells.length - 1 - (st.cells.length - 1 - idx) = idx by omega]
  cases st.cells[idx]? with
  | none => rfl
  | some cell => dsimp only; cases cell.set sel v <;> rfl

/-- A variable that exists resolves to the path of its cell. -/
theorem Place.resolve_var {width : Width} {st : State} {idx : Nat} (h : idx < st.cells.length) :
    (Place.var idx).resolve width st = some ⟨st.cells.length - 1 - idx, []⟩ := by
  simp [Place.resolve, h]

/-- A read that the analysis accepts resolves to a path holding a value its abstract value
describes. -/
theorem Place.checkRead_sound {width : Width} (vars : Described width) {p : Place} {av : AVal}
    (h : p.checkRead vars.env = some av) :
    ∃ path v, p.resolve width vars.state = some path ∧ vars.state.get path = some v ∧
      av.Holds width v := by
  -- the proof works on the parts of `vars`
  obtain ⟨env, st, hs⟩ := vars
  have hlen := hs.length_eq
  match p, h with
  | .var idx, h =>
    obtain ⟨v, hv, hh⟩ := hs.get h
    have hi : idx < st.cells.length := by
      have := (List.getElem?_eq_some_iff.mp hv).1; exact this
    exact ⟨_, v, Place.resolve_var hi, by simp [State.get_var hi, hv, Val.get], hh⟩
  | .index (.var idx) a, h =>
    simp only [Place.checkRead] at h
    split at h
    · rename_i elem len lo hi hidx hrange
      split at h
      · cases h
        rename_i hlt
        obtain ⟨cell, hcell, elems, rfl, hlen', helems⟩ := hs.get hidx
        have hi : idx < st.cells.length := (List.getElem?_eq_some_iff.mp hcell).1
        obtain ⟨⟨r, i, lower, hhi, fits⟩, hr, hi'⟩ := Atom.checkRange_sound ⟨env, st, hs⟩ hrange
        subst hr
        have hk : i < elems.length := by dsimp only at hhi; omega
        refine ⟨⟨st.cells.length - 1 - idx, [i]⟩, elems[i], ?_, ?_,
          AVal.holds_ofElem (helems _ (List.getElem_mem hk))⟩
        · simp only [Place.resolve, ite_eq_left hi, hi']
          simp [State.get_var hi, hcell, Val.get, hk]
        · simp [State.get_var hi, hcell, Val.get, hk]
      · cases h
    · cases h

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
    split at h
    · rename_i a ha
      obtain ⟨cell, hcell, _⟩ := hs.get ha
      have hi : idx < st.cells.length := (List.getElem?_eq_some_iff.mp hcell).1
      refine ⟨⟨_, { st with cells := st.cells.set idx v }, Place.resolve_var hi,
        by simp [State.set_var hi, hcell, Val.set], ?_, rfl⟩⟩
      exact hs.set ha (AVal.holds_of_le h hv)
    · cases h
  | .index (.var idx) a, h =>
    simp only [Place.checkWrite] at h
    split at h
    · rename_i elem len lo hi hidx hrange
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hlt, hle⟩ := h
      obtain ⟨cell, hcell, elems, rfl, hlen', helems⟩ := hs.get hidx
      have hi : idx < st.cells.length := (List.getElem?_eq_some_iff.mp hcell).1
      obtain ⟨⟨r, i, lower, hhi, fits⟩, hr, hi'⟩ := Atom.checkRange_sound ⟨env, st, hs⟩ hrange
      subst hr
      have hk : i < elems.length := by dsimp only at hhi; omega
      refine ⟨⟨⟨st.cells.length - 1 - idx, [i]⟩,
        { st with cells := st.cells.set idx (.agg (elems.set i v)) }, ?_,
        by simp [State.set_var hi, hcell, Val.set, hk], ?_, rfl⟩⟩
      · simp only [Place.resolve, ite_eq_left hi, hi']
        simp [State.get_var hi, hcell, Val.get, hk]
      · refine hs.set hidx ⟨_, rfl, by simp [hlen'], fun x hx => ?_⟩
        rcases List.mem_or_eq_of_mem_set hx with hx | rfl
        · exact helems x hx
        · exact AVal.elemHolds_of_ofElem (AVal.holds_of_le hle hv)
    · cases h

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
    rw [List.mapM_cons] at h
    cases ha : a.check vars.env with
    | none => simp [ha] at h
    | some av =>
      cases hrest : rest.mapM (Atom.check vars.env) with
      | none => simp [ha, hrest] at h
      | some avs' =>
        simp [ha, hrest] at h
        subst h
        obtain ⟨v, hv, hh⟩ := Atom.check_sound vars ha
        obtain ⟨vs, hvs, hsound⟩ := Atom.mapM_check_sound vars hrest
        exact ⟨v :: vs, by simp [hv, hvs], hh, hsound⟩

/-- Values described by the abstract values of their atoms form an aggregate described by
`AVal.ofMk`. -/
theorem AVal.holds_ofMk {width : Width} (ty : Ty) {avs : List AVal} {vs : List Val}
    (h : AEnv.Sound width avs vs) : (AVal.ofMk ty avs).Holds width (.agg vs) := by
  have hlen := h.length_eq
  have hnone : (AVal.arr none avs.length).Holds width (.agg vs) :=
    ⟨vs, rfl, hlen.symm, fun _ _ => trivial⟩
  unfold AVal.ofMk
  split
  · rename_i s _
    split
    · rename_i hall
      refine ⟨vs, rfl, hlen.symm, fun x hx => ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      have hai : avs[i]? = some avs[i] := List.getElem?_eq_getElem (by omega)
      obtain ⟨v, hv, hh⟩ := h.get hai
      have hav := List.all_eq_true.mp hall avs[i] (List.getElem_mem (by omega))
      rw [List.getElem?_eq_getElem hi] at hv
      cases hv
      revert hh hav
      cases avs[i] <;> simp [AVal.Holds, AVal.ElemHolds]
      intro hts n hv _ _ h3; subst hts; exact ⟨n, hv, h3⟩
    · exact hnone
  · exact hnone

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
    cases signal with
    | normal v => exact ih (counter + 1) st' (by omega) (by omega) hp'
    | cont => exact ih (counter + 1) st' (by omega) (by omega) hp'
    | brk => exact ⟨_, rfl, hp', nofun, nofun⟩
    | ret v => exact ⟨_, rfl, hp', nofun, nofun⟩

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
    exact ⟨_, by simp [Exp.eval, hv], .ofValue ⟨env, st.tick, hs⟩ hh⟩
  | bin op ty lhs rhs =>
    simp only [Exp.check] at h
    split at h
    · rename_i ra rb hl hr
      obtain ⟨lhsArg, rfl, ha⟩ := Atom.checkRange_sound ⟨env, st, hs⟩ hl
      obtain ⟨rhsArg, rfl, hb⟩ := Atom.checkRange_sound ⟨env, st, hs⟩ hr
      obtain ⟨v, hv, hh⟩ := BinOp.check_sound lhsArg rhsArg h
      exact ⟨_, by simp [Exp.eval, ha, hb, hv], .ofValue ⟨env, st.tick, hs⟩ hh⟩
    · cases h
  | checked op ty lhs rhs =>
    simp only [Exp.check] at h
    split at h
    · rename_i ra rb hl hr
      split at h
      · rename_i harith
        cases h
        obtain ⟨⟨_, a, _⟩, _, ha⟩ := Atom.checkRange_sound ⟨env, st, hs⟩ hl
        obtain ⟨⟨_, b, _⟩, _, hb⟩ := Atom.checkRange_sound ⟨env, st, hs⟩ hr
        have hv : ∃ v, op.apply ctx.width ty a b = some v := by
          cases op <;> simp [CheckedOp.apply, harith]
        obtain ⟨v, hv⟩ := hv
        exact ⟨.value v st.tick, by simp [Exp.eval, ha, hb, hv],
          .ofValue ⟨env, st.tick, hs⟩ trivial⟩
      · cases h
    · cases h
  | un op ty arg =>
    simp only [Exp.check] at h
    split at h
    · rename_i ra hr
      obtain ⟨arg', rfl, ha⟩ := Atom.checkRange_sound ⟨env, st, hs⟩ hr
      obtain ⟨v, hv, hh⟩ := UnOp.check_sound arg' h
      exact ⟨_, by simp [Exp.eval, ha, hv], .ofValue ⟨env, st.tick, hs⟩ hh⟩
    · cases h
  | read p =>
    obtain ⟨path, v, hp, hv, hh⟩ := Place.checkRead_sound ⟨env, st, hs⟩ h
    exact ⟨_, by simp [Exp.eval, hp, hv], .ofValue ⟨env, st.tick, hs⟩ hh⟩
  | mk ty args =>
    simp only [Exp.check, Option.map_eq_some_iff] at h
    obtain ⟨avs, havs, rfl⟩ := h
    obtain ⟨vs, hvs, hsound⟩ := Atom.mapM_check_sound ⟨env, st, hs⟩ havs
    exact ⟨_, by simp [Exp.eval, hvs], .ofValue ⟨env, st.tick, hs⟩ (AVal.holds_ofMk ty hsound)⟩
  | ctor ty tag payload =>
    simp only [Exp.check, Option.map_eq_some_iff] at h
    obtain ⟨_, hp, rfl⟩ := h
    obtain ⟨v, hv, -⟩ := Atom.check_sound ⟨env, st, hs⟩ hp
    exact ⟨.value (.enum tag v) st.tick, by simp [Exp.eval, hv],
      .ofValue ⟨env, st.tick, hs⟩ trivial⟩
  | ret a =>
    simp only [Exp.check, Option.map_eq_some_iff] at h
    obtain ⟨_, hp, rfl⟩ := h
    obtain ⟨v, hv, -⟩ := Atom.check_sound ⟨env, st, hs⟩ hp
    exact ⟨⟨.ret v, st.tick⟩, by simp [Exp.eval, hv], hs, nofun, fun _ => ⟨nofun, nofun⟩⟩
  | brk =>
    simp only [Exp.check] at h
    split at h
    · exact ⟨_, rfl, hs, nofun, fun hl => by simp_all⟩
    · cases h
  | cont =>
    simp only [Exp.check] at h
    split at h
    · exact ⟨_, rfl, hs, nofun, fun hl => by simp_all⟩
    · cases h
  | letIn ty bound body =>
    simp only [Exp.check] at h
    split at h
    · rename_i b hb
      obtain ⟨⟨signal, st1⟩, h1, run1⟩ := Exp.check_sound ctx ⟨env, st.tick, hs⟩ inLoop bound hb
      cases signal
      case normal v =>
        have hb' : (if body.assigns 0 then b.widen else b).Holds ctx.width v := by
          split
          · exact AVal.holds_widen (run1.value v rfl)
          · exact run1.value v rfl
        obtain ⟨out2, h2, run2⟩ :=
          Exp.check_sound ctx ⟨_, st1.push v, by exact ⟨hb', run1.sound⟩⟩ inLoop body h
        exact ⟨out2.pop, by simp [Exp.eval, h1, h2], run2.sound.tail, run2.value, run2.noEscape⟩
      -- a `break`, `continue` or `return` ends the term with the facts of the first run
      all_goals exact ⟨_, by simp [Exp.eval, h1], run1.sound, nofun, run1.noEscape⟩
    · cases h
  | assign p rhs =>
    simp only [Exp.check] at h
    split at h
    · rename_i r hr
      split at h
      · rename_i hw
        cases h
        obtain ⟨⟨signal, st1⟩, h1, run1⟩ := Exp.check_sound ctx ⟨env, st.tick, hs⟩ inLoop rhs hr
        cases signal
        case normal v =>
          obtain ⟨written⟩ :=
            Place.checkWrite_sound ⟨env, st1, run1.sound⟩ ⟨r, v, run1.value v rfl⟩ hw
          exact ⟨.value .unit written.after,
            by simp [Exp.eval, h1, written.resolves, written.writes],
            .ofValue ⟨env, written.after, written.sound⟩ trivial⟩
        -- a `break`, `continue` or `return` ends the term with the facts of the first run
        all_goals exact ⟨_, by simp [Exp.eval, h1], run1.sound, nofun, run1.noEscape⟩
      · cases h
    · cases h
  | seq first second =>
    simp only [Exp.check] at h
    split at h
    · rename_i a ha
      obtain ⟨⟨signal, st1⟩, h1, run1⟩ := Exp.check_sound ctx ⟨env, st.tick, hs⟩ inLoop first ha
      cases signal
      case normal v =>
        obtain ⟨out2, h2, run2⟩ := Exp.check_sound ctx ⟨env, st1, run1.sound⟩ inLoop second h
        exact ⟨out2, by simp [Exp.eval, h1, h2], run2⟩
      -- a `break`, `continue` or `return` ends the term with the facts of the first run
      all_goals exact ⟨_, by simp [Exp.eval, h1], run1.sound, nofun, run1.noEscape⟩
    · cases h
  | ite cond thenBranch elseBranch =>
    simp only [Exp.check] at h
    split at h
    · rename_i rc a b hc ht he
      cases h
      obtain ⟨⟨_, n, _, _, hn3⟩, _, hn⟩ := Atom.checkRange_sound ⟨env, st, hs⟩ hc
      have : n < 2 := by simpa [Scalar.size] using hn3
      rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
      · obtain ⟨out, h2, run⟩ := Exp.check_sound ctx ⟨env, st.tick, hs⟩ inLoop elseBranch he
        exact ⟨out, by simp [Exp.eval, hn, h2], run.sound,
          fun v hv => AVal.holds_join_right (run.value v hv), run.noEscape⟩
      · obtain ⟨out, h2, run⟩ := Exp.check_sound ctx ⟨env, st.tick, hs⟩ inLoop thenBranch ht
        exact ⟨out, by simp [Exp.eval, hn, h2], run.sound,
          fun v hv => AVal.holds_join_left (run.value v hv), run.noEscape⟩
    · cases h
  | loop ty lo hi limit body =>
    simp only [Exp.check] at h
    split at h
    · rename_i l _ _ hmax hlo hhi
      split at h
      · rename_i hlimit
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨bav, hbody, rfl⟩ := h
        obtain ⟨⟨_, lv, hl1, _, _⟩, rfl, hlv⟩ := Atom.checkRange_sound ⟨env, st, hs⟩ hlo
        obtain ⟨⟨_, hv, _, hh2, hh3⟩, rfl, hhv⟩ := Atom.checkRange_sound ⟨env, st, hs⟩ hhi
        dsimp only at hl1 hh2
        -- each iteration runs the body with the counter in the range the analysis gave it
        have hstep : ∀ (i : Nat) (s : State), lv ≤ i → i < lv + (hv - lv) →
            AEnv.Sound ctx.width env s.cells →
            ∃ out, (fun i s => (body.eval ctx (s.push (.scalar ty i))).map Outcome.pop) i s =
              some out ∧ AEnv.Sound ctx.width env out.state.cells := by
          intro i s h1 h2 hs'
          obtain ⟨out, hout, run⟩ := Exp.check_sound ctx
            ⟨_, s.push (.scalar ty i), by exact ⟨⟨_, rfl, by omega, by omega, by omega⟩, hs'⟩⟩
            true body hbody
          exact ⟨out.pop, by simp [hout], run.sound.tail⟩
        -- the invariant of the loop is that every variable stays described
        obtain ⟨out, hout, exit⟩ :=
          Exp.iterate_ok ⟨fun i s => (body.eval ctx (s.push (.scalar ty i))).map Outcome.pop,
              lv, lv + (hv - lv), fun s => AEnv.Sound ctx.width env s.cells, hstep⟩ (hv - lv) lv
            st.tick (Nat.le_refl _) (Nat.le_refl _) hs
        refine ⟨out, ?_, exit.holds, fun _ _ => trivial, fun _ => ⟨exit.notBreak, exit.notContinue⟩⟩
        simp only [Exp.eval, hlv, hhv]
        rw [ite_eq_left (by omega)]
        exact hout
      · cases h
    · cases h
  | borrow | borrow2 | slice | len | call | matchEnum | switch => cases h

/-! ## Functions -/

/-- The abstract value of a parameter of a type: the whole range of a scalar, an array of scalars
of its length, and nothing known of any other value. The analysis does not cover reference and
slice parameters, for which this is `none`. -/
def AVal.ofParam : Ty → Option AVal
  | .unit => some .top
  | .scalar s => some (.range s 0 s.maxAll)
  | .arr elem len =>
    match elem with
    | .scalar s => some (.arr (some s) len)
    | _ => some .top
  | .struct _ _ => some .top
  | .enum _ _ => some .top
  | .ref _ _ => none
  | .slice _ _ => none
  | .slots _ _ => some .top

/-- The analysis of a function: its body is analysed with each parameter's abstract value, outside
any loop. It fails for a function with a reference or slice parameter. -/
def Fn.check (f : Fn) : Bool :=
  match f.sig.params.mapM AVal.ofParam with
  | some avs => (f.body.check avs.reverse false).isSome
  | none => false

/-- An argument that fits its parameter's type is described by the parameter's abstract value. -/
theorem AVal.holds_ofParam {width : Width} {ty : Ty} {av : AVal} {v : Val}
    (h : AVal.ofParam ty = some av) (hv : ty.admitsPassed width v = true) : av.Holds width v := by
  cases ty with
  | scalar s =>
    cases h
    simp only [Ty.admitsPassed, Ty.admits] at hv
    split at hv
    · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
      obtain ⟨rfl, hn⟩ := hv
      exact AVal.holds_whole hn
    · cases hv
  | arr elem len =>
    cases elem with
    | scalar s =>
      cases h
      simp only [Ty.admitsPassed, Ty.admits] at hv
      split at hv
      · rename_i elems
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hv
        refine ⟨elems, rfl, hv.1, fun x hx => ?_⟩
        have hx := hv.2 x hx
        split at hx
        · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hx
          obtain ⟨rfl, hn⟩ := hx
          exact ⟨_, rfl, hn⟩
        · cases hx
      · cases hv
    | _ => cases h; trivial
  | ref _ _ => cases h
  | slice _ _ => cases h
  | _ => cases h; trivial

/-- Described variables appended to described variables are described. -/
theorem AEnv.Sound.append {width : Width} {env' : AEnv} {cells' : List Val}
    (h' : AEnv.Sound width env' cells') :
    ∀ {env : AEnv} {cells : List Val}, AEnv.Sound width env cells →
      AEnv.Sound width (env ++ env') (cells ++ cells')
  | [], [], _ => h'
  | _ :: _, _ :: _, h => ⟨h.1, AEnv.Sound.append h' h.2⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

/-- Reversing described variables keeps them described. -/
theorem AEnv.Sound.reverse {width : Width} :
    ∀ {env : AEnv} {cells : List Val}, AEnv.Sound width env cells →
      AEnv.Sound width env.reverse cells.reverse
  | [], [], _ => trivial
  | a :: _, v :: _, h => by
    simp only [List.reverse_cons]
    have hone : AEnv.Sound width [a] [v] := ⟨h.1, trivial⟩
    exact AEnv.Sound.append hone (AEnv.Sound.reverse h.2)

/-- Arguments of parameters that the analysis covers are the parameters' entry cells as they
are, with no target cells, and each is described by its parameter's abstract value. -/
theorem entryCells_ofParam {width : Width} :
    ∀ {params : List Ty} {args : List Val} {avs : List AVal} (next : Nat),
      params.mapM AVal.ofParam = some avs → admitsArgList width params args = true →
        entryCells params args next = some ⟨args, []⟩ ∧ AEnv.Sound width avs args
  | [], [], avs, _, h, _ => by simp at h; subst h; exact ⟨rfl, trivial⟩
  | ty :: tys, v :: vs, avs, next, h, hargs => by
    rw [List.mapM_cons] at h
    cases ha : AVal.ofParam ty with
    | none => simp [ha] at h
    | some av =>
      cases hrest : tys.mapM AVal.ofParam with
      | none => simp [ha, hrest] at h
      | some avs' =>
        simp [ha, hrest] at h
        subst h
        simp only [admitsArgList, Bool.and_eq_true] at hargs
        obtain ⟨hentry, hsound⟩ := entryCells_ofParam (width := width) next hrest hargs.2
        refine ⟨?_, AVal.holds_ofParam ha hargs.1, hsound⟩
        cases ty <;> simp [AVal.ofParam] at ha <;> simp [entryCells, hentry]
  | [], _ :: _, _, _, _, hargs => by simp [admitsArgList] at hargs
  | _ :: _, [], _, _, _, hargs => by simp [admitsArgList] at hargs

/-- Parameters that the analysis covers have no final values to give back. -/
theorem finalValues_ofParam {st : State} :
    ∀ {params : List Ty} {avs : List AVal} (next : Nat),
      params.mapM AVal.ofParam = some avs → finalValues st params next = some []
  | [], _, _, _ => rfl
  | ty :: tys, avs, next, h => by
    rw [List.mapM_cons] at h
    cases ha : AVal.ofParam ty with
    | none => simp [ha] at h
    | some av =>
      cases hrest : tys.mapM AVal.ofParam with
      | none => simp [ha, hrest] at h
      | some avs' =>
        have := finalValues_ofParam (st := st) next hrest
        cases ty <;> simp [AVal.ofParam] at ha <;> simp [finalValues, Ty.isByRef, this]

/-- A function that the analysis accepts is safe, for every spec with the function's signature.
The arguments fill the entry cells as the parameters' abstract values describe, so the soundness
of the analysis shows that the body is not stuck and does not finish with `break` or
`continue`. -/
theorem Fn.safe_of_check {f : Fn} {width : Width} {specs : Specs} {spec : Spec}
    (hsig : spec.sig = f.sig) (h : f.check = true) : f.Safe width specs spec := by
  intro setting
  unfold Fn.check at h
  split at h
  · rename_i avs havs
    obtain ⟨av, hav⟩ := Option.isSome_iff_exists.mp h
    have hargs := setting.admits
    rw [hsig] at hargs
    obtain ⟨hentry, hsound⟩ := entryCells_ofParam (width := width) 0 havs hargs
    -- the body starts with the arguments in its cells, described by the parameters' values
    let vars : Described setting.ctx.width :=
      { env := avs.reverse, sound := hsound.reverse
        state := { cells := setting.args.reverse, world := setting.world, steps := 0 } }
    obtain ⟨out, hout, run⟩ := Exp.check_sound setting.ctx vars false f.body hav
    -- `simp` does not look through the `let`, so the run is restated on the state itself
    dsimp only [vars] at hout
    have hresult : ∃ v, out.signal.result = some v := by
      obtain ⟨hbrk, hcont⟩ := run.noEscape rfl
      cases hs : out.signal <;> simp_all [Signal.result]
    obtain ⟨v, hv⟩ := hresult
    simp [Fn.meaning, hentry, hout, hv, finalValues_ofParam 0 havs]
  · cases h

end Millipede.Core
