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

theorem Scalar.minSize_le (width : Width) (s : Scalar) : s.minSize ≤ s.size width := by
  cases s <;> simp [Scalar.minSize, Scalar.size]
  rcases width.valid with h | h <;> simp [h]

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

end Millipede.Core
