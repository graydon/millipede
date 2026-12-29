module

public import Millipede.Core.Layout
public import Millipede.Core.World

/-!
# The meaning of Core terms

The meaning of a Core term is what it computes from a store of local variables, an environment
that gives each called function a meaning, an oracle that answers extern calls and a world that
records them. `Exp.eval` gives it by structural recursion over the term, with one arm per
constructor, so the kernel unfolds it and `decide` and `rfl` evaluate small programs.

Evaluation ends in an outcome or in `none`, which means that the term is stuck. A term is stuck
exactly when an obligation fails, such as an index out of range, a plain addition that does not
fit, a division by zero, a loop that would run more times than its static bound, or a call whose
callee's meaning is undefined for its arguments. A term is also stuck when it is ill-formed, for
example when it names a variable that does not exist, which the checks rule out.

An outcome is a signal and the state after the term. The signal says whether the term finished
normally with a value, left the innermost loop with `break`, ended an iteration with `continue`,
or left the function with `return`.

A call passes values. For a reference parameter it passes the value at the place the reference
names, and for a slice parameter the array of the slice's elements. The callee's meaning returns
its result and the final values of its exclusive reference and slice parameters, which the call
writes back to the places the caller's references name. `Fn.meaning` gives a whole function this
form, so an exclusive reference parameter becomes an extra result.

An extern call, to a C function or a system call, is one event, whose words and bytes the
parameter types fix. A parameter passed by value gives one word, the little-endian number of its
bytes, which for a scalar is its number, and a scalar wider than a word, a `UInt64` on a 32-bit
target, gives two words, the number of its low word's bytes and then that of the rest, as C passes
it. A slice gives its length as a word, and a reference gives
no word, because a source program has no addresses and an event never holds one. The bytes the
call reads are, in parameter order, the encoding of each reference's target and of each slice's
elements, since a C function may read what an exclusive reference holds too, but a system call
reads only its shared slices.

The answer's bytes are laid in parameter order over the encodings of the targets of the exclusive
references and the elements of the exclusive slices, each taking at most its size, and what each
then holds must be the encoding of a value, which becomes the parameter's final value. A result of
at most two words is the value encoded by the low bytes of the answer's word, so a result of two
words `lo` and `hi` is the word `lo + 2^bits * hi`, where `bits` is the width of a word. A wider
result, which the compiled code receives through a hidden pointer, is the value encoded by the
answer's bytes that follow those of the exclusive parameters. A call whose answer breaks these
rules is stuck, because the trusted contract of a C function says that it writes only encodings
of values. A system call takes only scalars and byte slices and returns a scalar or `Unit`.
-/

namespace Millipede.Core

/-- What a call of a function gives back. This is data. -/
public structure CallResult where
  /-- the value the function returns -/
  result : Val
  /-- the final values of the exclusive reference and slice parameters, in parameter order; a
  slice's final value is the array of its elements -/
  finals : List Val
  /-- the world after the call -/
  world : World
  deriving Repr, @[expose]DecidableEq

/-- The meaning of a function: from the argument values and the world before the call to what
the call gives back, or `none` when the call is stuck. -/
public abbrev FnMeaning :=
  List Val → World → Option CallResult

/-- An environment gives each function symbol a meaning. -/
public abbrev Env :=
  String → FnMeaning

/-- What evaluation is relative to. This is data, fixed for a whole run. -/
public structure Ctx where
  /-- the width of a word on the target -/
  width : Width
  /-- the meaning of every function a term may call -/
  env : Env
  /-- the oracle that answers extern calls -/
  oracle : Oracle

/-- The state of a run of a function body. This is data. -/
public structure State where
  /-- the values of the store's cells, innermost first, so that de Bruijn variable `i` is cell
  `i` and the oldest cell is at level 0 -/
  cells : List Val
  /-- the events of the run so far -/
  world : World
  /-- the number of term nodes evaluated so far, which the cost bound counts -/
  steps : Nat
  deriving Repr

/-- How a term finished. -/
public inductive Signal where
  /-- normally, with its value -/
  | normal (v : Val)
  /-- with `break` -/
  | brk
  /-- with `continue` -/
  | cont
  /-- with `return` and the returned value -/
  | ret (v : Val)
  deriving Repr, @[expose]DecidableEq

/-- The outcome of evaluating a term: how it finished and the state after it. -/
public structure Outcome where
  /-- how the term finished -/
  signal : Signal
  /-- the state after the term -/
  state : State
  deriving Repr

namespace State

/-- The state with one more evaluated node. -/
@[expose]
public def tick (st : State) : State :=
  { st with steps := st.steps + 1 }

/-- The state with a new innermost cell. -/
@[expose]
public def push (st : State) (v : Val) : State :=
  { st with cells := v :: st.cells }

/-- The state without its innermost cell. -/
@[expose]
public def pop (st : State) : State :=
  { st with cells := st.cells.tail }

/-- The value of the cell at a level, counted from the oldest. -/
@[expose]
public def cellAt (st : State) (level : Nat) : Option Val :=
  if level < st.cells.length then st.cells[st.cells.length - 1 - level]? else none

/-- The value at a path. -/
@[expose]
public def get (st : State) (path : Path) : Option Val :=
  match st.cellAt path.root with
  | some cell => cell.get path.sel
  | none => none

/-- The state with the value at a path replaced. -/
@[expose]
public def set (st : State) (path : Path) (v : Val) : Option State :=
  match st.cellAt path.root with
  | some cell =>
    match cell.set path.sel v with
    | some cell' => some { st with cells := st.cells.set (st.cells.length - 1 - path.root) cell' }
    | none => none
  | none => none

end State

/-- The outcome without the innermost cell of its state, which ends the scope of a binding. -/
@[expose]
public def Outcome.pop (out : Outcome) : Outcome :=
  { out with state := out.state.pop }

/-! ## Scalars -/

/-- Whether a scalar type has the arithmetic `+ - * / %`: every type but `Bool`. -/
@[expose]
public def Scalar.hasArith : Scalar → Bool
  | .bool => false
  | _ => true

/-- Whether a scalar type has the checked arithmetic, whose `Result` reports an overflow: the
unsigned words, bytes and sizes. -/
@[expose]
public def Scalar.hasChecked : Scalar → Bool
  | .u64 | .u8 | .usize => true
  | _ => false

/-- Whether a scalar type has the wrapping arithmetic and the shifts: the words and bytes, whose
width does not depend on the target. -/
@[expose]
public def Scalar.hasWrap : Scalar → Bool
  | .u64 | .u8 | .i64 | .u32 | .i32 => true
  | .bool | .usize => false

/-- Whether a scalar type has the bitwise operations: every type but `usize`. -/
@[expose]
public def Scalar.hasBits : Scalar → Bool
  | .usize => false
  | _ => true

/-- A scalar value of type `ty` when the test `ok` passes, and `none` otherwise. -/
@[expose]
public def Scalar.result (ty : Scalar) (ok : Bool) (value : Nat) : Option Val :=
  if ok then some (.scalar ty value) else none

/-- Whether the meaning of an operation depends on the signedness of its type: the plain
arithmetic, the right shift and the ordering comparisons. -/
@[expose]
public def BinOp.isSigned : BinOp → Bool
  | .add | .sub | .mul | .div | .mod | .shr | .lt | .le => true
  | _ => false

/-- Whether an integer lies in the range of a scalar type. -/
@[expose]
public def Scalar.fits (width : Width) (ty : Scalar) (i : Int) : Bool :=
  decide (ty.minInt width ≤ i ∧ i ≤ ty.maxInt width)

/-- The smallest `Int64` is `-2^63`. -/
public theorem Scalar.minInt_i64 (width : Width) :
    Scalar.minInt width .i64 = -9223372036854775808 := by
  simp only [Scalar.minInt, Scalar.signed, Scalar.size, ↓reduceIte]
  rfl

/-- The largest `Int64` is `2^63 - 1`. -/
private theorem Scalar.maxInt_i64 (width : Width) :
    Scalar.maxInt width .i64 = 9223372036854775807 := by
  simp only [Scalar.maxInt, Scalar.signed, Scalar.size, ↓reduceIte]
  rfl

/-- An integer fits an `Int64` when it lies between `-2^63` and `2^63 - 1`. -/
public theorem Scalar.fits_i64 (width : Width) (i : Int) :
    Scalar.fits width .i64 i = decide (-9223372036854775808 ≤ i ∧ i ≤ 9223372036854775807) := by
  rw [Scalar.fits, Scalar.minInt_i64, Scalar.maxInt_i64]

/-- The smallest `Int32` is `-2^31`. -/
public theorem Scalar.minInt_i32 (width : Width) : Scalar.minInt width .i32 = -2147483648 := by
  simp only [Scalar.minInt, Scalar.signed, Scalar.size, ↓reduceIte]
  rfl

/-- The largest `Int32` is `2^31 - 1`. -/
private theorem Scalar.maxInt_i32 (width : Width) : Scalar.maxInt width .i32 = 2147483647 := by
  simp only [Scalar.maxInt, Scalar.signed, Scalar.size, ↓reduceIte]
  rfl

/-- An integer fits an `Int32` when it lies between `-2^31` and `2^31 - 1`. -/
public theorem Scalar.fits_i32 (width : Width) (i : Int) :
    Scalar.fits width .i32 i = decide (-2147483648 ≤ i ∧ i ≤ 2147483647) := by
  rw [Scalar.fits, Scalar.minInt_i32, Scalar.maxInt_i32]

/-- A binary operation on the numbers of two scalars of a signed type `ty`, read as the integers
they stand for, or `none` when its obligation fails. Division truncates toward zero, and the
right shift is arithmetic. Division is defined when the divisor is not zero and the quotient is not
the one that overflows, the smallest integer divided by -1. -/
@[expose]
public def BinOp.applySigned (width : Width) (op : BinOp) (ty : Scalar) (a b : Nat) : Option Val :=
  let x := ty.toInt width a
  let y := ty.toInt width b
  match op with
  | .add => ty.result (ty.fits width (x + y)) (ty.ofInt width (x + y))
  | .sub => ty.result (ty.fits width (x - y)) (ty.ofInt width (x - y))
  | .mul => ty.result (ty.fits width (x * y)) (ty.ofInt width (x * y))
  | .div => ty.result (y != 0 && !(x == ty.minInt width && y == -1)) (ty.ofInt width (x.tdiv y))
  | .mod => ty.result (y != 0) (ty.ofInt width (x.tmod y))
  | .shr => ty.result (decide (b < ty.shiftBits)) (ty.ofInt width (x >>> b))
  | .lt => some (.bool (decide (x < y)))
  | .le => some (.bool (decide (x ≤ y)))
  | _ => none

/-- A binary operation on the numbers of two scalars of type `ty` read as natural numbers, or
`none` when its obligation fails or the type does not have it. -/
@[expose]
public def BinOp.applyNat (width : Width) (op : BinOp) (ty : Scalar) (a b : Nat) : Option Val :=
  let size := ty.size width
  match op with
  | .add => ty.result (ty.hasArith && decide (a + b < size)) (a + b)
  | .sub => ty.result (ty.hasArith && decide (b ≤ a)) (a - b)
  | .mul => ty.result (ty.hasArith && decide (a * b < size)) (a * b)
  | .div => ty.result (ty.hasArith && b != 0) (a / b)
  | .mod => ty.result (ty.hasArith && b != 0) (a % b)
  | .addW => ty.result ty.hasWrap ((a + b) % size)
  | .subW => ty.result ty.hasWrap ((a + size - b) % size)
  | .mulW => ty.result ty.hasWrap ((a * b) % size)
  | .mulHi => ty.result (ty == .u64) (a * b / size)
  | .band => ty.result ty.hasBits (a &&& b)
  | .bor => ty.result ty.hasBits (a ||| b)
  | .bxor => ty.result ty.hasBits (a ^^^ b)
  | .shl => ty.result (ty.hasWrap && decide (b < ty.shiftBits)) ((a <<< b) % size)
  | .shr => ty.result (ty.hasWrap && decide (b < ty.shiftBits)) (a >>> b)
  | .eq => some (.bool (a == b))
  | .ne => some (.bool (a != b))
  | .lt => some (.bool (decide (a < b)))
  | .le => some (.bool (decide (a ≤ b)))

/-- A binary operation on the numbers of two scalars of type `ty`, or `none` when its obligation
fails or the type does not have it. A signed type's arithmetic, right shift and comparisons are
`BinOp.applySigned`'s, and every other operation reads the numbers as natural numbers. -/
@[expose]
public def BinOp.apply (width : Width) (op : BinOp) (ty : Scalar) (a b : Nat) : Option Val :=
  if ty.signed && op.isSigned then BinOp.applySigned width op ty a b
  else BinOp.applyNat width op ty a b

/-- An operation whose meaning does not depend on signedness, or one on an unsigned type, reads
the numbers as natural numbers. -/
public theorem BinOp.apply_of_nat {width : Width} {op : BinOp} {ty : Scalar} {a b : Nat}
    (h : (ty.signed && op.isSigned) = false) :
    op.apply width ty a b = op.applyNat width ty a b := by simp [BinOp.apply, h]

/-- A checked operation, whose value is `ok r` when the result `r` fits and `err ()` when it
does not. A signed type has no checked operations. -/
@[expose]
public def CheckedOp.apply (width : Width) (op : CheckedOp) (ty : Scalar) (a b : Nat) :
    Option Val :=
  let size := ty.size width
  if ty.hasChecked then
    match op with
    | .add => some (if a + b < size then .ok (.scalar ty (a + b)) else .err .unit)
    | .sub => some (if b ≤ a then .ok (.scalar ty (a - b)) else .err .unit)
    | .mul => some (if a * b < size then .ok (.scalar ty (a * b)) else .err .unit)
  else none

/-- A checked operation that gives a value is on a type that has the checked arithmetic. -/
public theorem CheckedOp.hasChecked_of_apply {width : Width} {op : CheckedOp} {ty : Scalar}
    {a b : Nat} {v : Val} (h : CheckedOp.apply width op ty a b = some v) :
    ty.hasChecked = true := by
  simp only [CheckedOp.apply] at h
  split at h <;> simp_all

/-- A unary operation on the number of a scalar of type `ty`, or `none` when its obligation fails
or the type does not have it. -/
@[expose]
public def UnOp.apply (width : Width) (op : UnOp) (ty : Scalar) (a : Nat) : Option Val :=
  match op with
  | .not =>
    match ty with
    | .u64 | .u8 | .i64 | .u32 | .i32 => some (.scalar ty (ty.size width - 1 - a))
    | .bool => some (.scalar .bool (1 - a))
    | .usize => none
  | .toU64 => some (.u64 a)
  | .toU8 => if a < 256 then some (.u8 a) else none
  | .toU8W => some (.u8 (a % 256))
  | .toUsize => if a ≤ width.max then some (.usize a) else none
  | .conv target =>
    let x := ty.toInt width a
    if ty != .bool && target != .bool && target.fits width x then
      some (.scalar target (target.ofInt width x))
    else none
  | .convW target =>
    if ty.hasWrap && target.hasWrap then
      some (.scalar target (target.ofInt width (ty.toInt width a)))
    else none

/-- A signed type is `Int64` or `Int32`. -/
public theorem Scalar.signed_cases {s : Scalar} (h : s.signed = true) : s = .i64 ∨ s = .i32 := by
  cases s with
  | i64 => exact .inl rfl
  | i32 => exact .inr rfl
  | _ => cases h

/-- Every scalar's size divides `2^64`. -/
public theorem Scalar.size_dvd (width : Width) (s : Scalar) : s.size width ∣ 2 ^ 64 := by
  cases s <;> simp only [Scalar.size] <;> try decide
  rcases width.valid with h | h <;> simp [h]

/-- The word of every scalar but an `Int32` is its number. -/
@[simp]
public theorem Scalar.word_of_ne (width : Width) {s : Scalar} (h : s ≠ .i32) (n : Nat) :
    s.word width n = n := by
  cases s <;>
    first
    | exact absurd rfl h
    | rfl

/-- A scalar's word stands for the integer its number stands for, modulo `2 ^ width.bits`. -/
public theorem Scalar.word_emod (width : Width) (s : Scalar) (x : Nat) :
    (s.word width x : Int) % (2 ^ width.bits : Nat) = s.toInt width x % (2 ^ width.bits : Nat) := by
  rcases width.valid with hw | hw <;> cases s <;>
    simp only [Scalar.word, Scalar.toInt, Scalar.signed, Scalar.size, hw, Bool.false_and,
      Bool.true_and, Bool.false_eq_true, ↓reduceIte, Nat.reducePow]
  · by_cases h : 2 ^ 64 ≤ 2 * x <;> simp [h] <;> omega
  · by_cases h : x < 2 ^ 31 <;> simp [h, show (2 ^ 32 ≤ 2 * x) ↔ ¬x < 2 ^ 31 by omega] <;> omega
  · by_cases h : 2 ^ 64 ≤ 2 * x <;> simp [h] <;> omega
  · by_cases h : x < 2 ^ 31 <;> simp [h, show (2 ^ 32 ≤ 2 * x) ↔ ¬x < 2 ^ 31 by omega] <;> omega

/-- A scalar's 64-bit word stands for the integer its number stands for, modulo `2^64`. -/
public theorem Scalar.word_emod64 (width : Width) (s : Scalar) (x : Nat) :
    (s.word .w64 x : Int) % (2 ^ 64 : Nat) = s.toInt width x % (2 ^ 64 : Nat) := by
  have h := Scalar.word_emod .w64 s x
  rw [show Width.w64.bits = 64 from rfl] at h
  cases s <;> simp [Scalar.toInt, Scalar.signed, Scalar.size] at h ⊢ <;> exact h

/-- The 64-bit word of a number below its type's size is below `2^64`. -/
public theorem Scalar.word_lt {width : Width} {s : Scalar} {x : Nat} (hx : x < s.size width) :
    s.word .w64 x < 2 ^ 64 := by
  have h64 : Width.w64.bits = 64 := rfl
  have := Nat.le_of_dvd (by decide) (Scalar.size_dvd width s)
  cases s <;> simp only [Scalar.word, h64, Scalar.size] at * <;> (try split) <;> omega

/-- The word of a number of a single-word scalar is below `2 ^ width.bits`. -/
public theorem Scalar.word_lt_bits {width : Width} {s : Scalar} {x : Nat} (hx : x < s.size width)
    (hs : s ≠ .u64 ∧ s ≠ .i64) : s.word width x < 2 ^ width.bits := by
  rcases width.valid with hw | hw <;> cases s <;> simp only [Scalar.word, Scalar.size, hw] at * <;>
    (try exact absurd rfl hs.1) <;>
    (try exact absurd rfl hs.2) <;>
    (try split) <;>
    omega

/-- The number that holds the integer a number stands for, in a type of any size, is the number's
word modulo that size: the integer and the word differ by a multiple of `2^64`. -/
public theorem Scalar.ofInt_toInt {width : Width} {s t : Scalar} {x : Nat} :
    t.ofInt width (s.toInt width x) = s.word .w64 x % t.size width := by
  have dvd : ((t.size width : Nat) : Int) ∣ (2 ^ 64 : Nat) :=
    Int.natCast_dvd_natCast.mpr (Scalar.size_dvd width t)
  have e : s.toInt width x % t.size width = (s.word .w64 x : Int) % t.size width := by
    rw [← Int.emod_emod_of_dvd _ dvd, ← Scalar.word_emod64, Int.emod_emod_of_dvd _ dvd]
  simp only [Scalar.ofInt, e]
  omega

/-- The integer of the number that holds an integer which fits a type is that integer. -/
public theorem Scalar.toInt_ofInt {width : Width} {t : Scalar} {i : Int}
    (fits : t.fits width i = true) : t.toInt width (t.ofInt width i) = i := by
  -- the type's size `n` is even when the type is signed, and `i % n` is `i` or `i + n`
  have pos : 0 < t.size width := Nat.pos_of_dvd_of_pos (Scalar.size_dvd width t) (by decide)
  have even : t.signed = true → 2 ∣ t.size width := fun h => by
    rcases Scalar.signed_cases h with rfl | rfl <;>
      first
      | exact ⟨2 ^ 63, rfl⟩
      | exact ⟨2 ^ 31, rfl⟩
  unfold Scalar.toInt Scalar.ofInt Scalar.fits Scalar.minInt Scalar.maxInt at *
  generalize t.size width = n at *
  have low : 0 ≤ i → i < n → i % n = i := Int.emod_eq_of_lt
  have high : i < 0 → -n ≤ i → i % n = i + n := fun _ _ => by
    rw [← Int.add_mul_emod_self_left i n 1, Int.mul_one, Int.emod_eq_of_lt (by omega) (by omega)]
  cases hs : t.signed <;>
    simp only [hs, decide_eq_true_eq, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
      true_implies] at fits even ⊢ <;>
    first
    | omega
    | (split <;> omega)

/-- A non-wrapping conversion to `target` produces a scalar of `target` whose number fits `target`
and shares the input's word representation at `wordWidth`. This is proof-only evidence. -/
public structure UnOp.ConvWord (width wordWidth : Width) (source target : Scalar) (input : Nat)
    (result : Val) (output : Nat) : Prop where
  /-- the result value is a scalar of the target type holding `output` -/
  eq : result = .scalar target output
  /-- the converted number fits in the target type -/
  lt : output < target.size width
  /-- the word representation matches the input at `wordWidth` -/
  word : target.word wordWidth output = source.word wordWidth input

/-- A conversion that keeps the integer keeps the word, and the target holds the result: the word
of an integer is the same in every type that holds it. -/
public theorem UnOp.conv_word {width : Width} {t s : Scalar} {x : Nat} {v : Val}
    (h : (UnOp.conv t).apply width s x = some v) (hx : x < s.size width) :
    ∃ y, UnOp.ConvWord width .w64 s t x v y := by
  simp only [UnOp.apply] at h
  split at h <;> cases h
  rename_i hc
  have lt : t.ofInt width (s.toInt width x) < t.size width := by
    rw [Scalar.ofInt_toInt]
    exact Nat.mod_lt _ (Nat.pos_of_dvd_of_pos (Scalar.size_dvd width t) (by decide))
  have e₁ := Scalar.word_emod64 width t (t.ofInt width (s.toInt width x))
  rw [Scalar.toInt_ofInt (Bool.and_eq_true _ _ |>.mp hc).2, ← Scalar.word_emod64] at e₁
  have := Scalar.word_lt lt
  have := Scalar.word_lt hx
  exact ⟨_, rfl, lt, by omega⟩

-- readability-allow: binders (public conversion lemma extending UnOp.conv_word with 32-bit scalar bounds)
/-- A conversion that keeps the integer keeps the target-width word when both types fit in a word. -/
public theorem UnOp.conv_word_bits {width : Width} {t s : Scalar} {x : Nat} {v : Val}
    (h : (UnOp.conv t).apply width s x = some v) (hx : x < s.size width) (hs : s ≠ .u64 ∧ s ≠ .i64)
    (ht : t ≠ .u64 ∧ t ≠ .i64) : ∃ y, UnOp.ConvWord width width s t x v y := by
  obtain ⟨y, cw⟩ := UnOp.conv_word h hx
  refine ⟨y, cw.eq, cw.lt, ?_⟩
  have h1 := Scalar.word_lt_bits hx hs
  have h2 := Scalar.word_lt_bits cw.lt ht
  rcases width.valid with hw | hw
  · have h64 : Width.w64.bits = 64 := rfl
    have mod32 : ∀ (s : Scalar) (n : Nat), s.word width n % 2 ^ 32 = s.word .w64 n % 2 ^ 32 := by
      intro s n
      cases s <;> simp only [Scalar.word, hw, h64] <;> try rfl
      split <;> omega
    have e : t.word width y % 2 ^ 32 = s.word width x % 2 ^ 32 := by rw [mod32, cw.word, ← mod32]
    rw [Nat.mod_eq_of_lt (by simpa [hw] using h2), Nat.mod_eq_of_lt (by simpa [hw] using h1)] at e
    exact e
  · have h64 : width = .w64 := by
      cases width
      subst hw
      rfl
    subst h64
    exact cw.word

/-- A conversion that wraps keeps the word modulo the target's size. -/
public theorem UnOp.convW_number {width : Width} {t s : Scalar} {x : Nat} {v : Val}
    (h : (UnOp.convW t).apply width s x = some v) :
    v = .scalar t (s.word .w64 x % t.size width) := by
  simp only [UnOp.apply] at h
  split at h <;> cases h
  simp only [Scalar.ofInt_toInt]

/-! ## Atoms and places -/

/-- The value of an atom in a store, or `none` for a variable that does not exist or a literal
that does not fit its type. -/
@[expose]
public def Atom.eval (width : Width) (cells : List Val) : Atom → Option Val
  | .var idx => cells[idx]?
  | .lit ty value => if value < ty.size width then some (.scalar ty value) else none
  | .unit => some .unit

/-- The number of an atom that is a scalar of type `ty`. -/
@[expose]
public def Atom.evalScalar (width : Width) (cells : List Val) (ty : Scalar) (a : Atom) :
    Option Nat :=
  match a.eval width cells with
  | some (.scalar ty' n) => if ty' = ty then some n else none
  | _ => none

/-- The number of an atom that is a scalar of any type. -/
@[expose]
public def Atom.evalNat (width : Width) (cells : List Val) (a : Atom) : Option Nat :=
  match a.eval width cells with
  | some (.scalar _ n) => some n
  | _ => none

/-- The path of a place in a state, or `none` when an index is out of range, a dereferenced
value is not a reference, or a variable does not exist. An index is a `usize`, and indexing a
slice selects an element of the array it views. -/
@[expose]
public def Place.resolve (width : Width) (st : State) : Place → Option Path
  | .var idx => if idx < st.cells.length then some ⟨st.cells.length - 1 - idx, []⟩ else none
  | .field base k =>
    match base.resolve width st with
    | some path => some { path with sel := path.sel ++ [k] }
    | none => none
  | .index base a =>
    match base.resolve width st, a.evalScalar width st.cells .usize with
    | some path, some i =>
      match st.get path with
      | some (.agg elems) =>
        if i < elems.length then some { path with sel := path.sel ++ [i] } else none
      | some (.slice array start len) =>
        if i < len then some { array with sel := array.sel ++ [start + i] } else none
      | _ => none
    | _, _ => none
  | .deref base =>
    match base.resolve width st with
    | some path =>
      match st.get path with
      | some (.ref target) => some target
      | _ => none
    | none => none

/-- Whether neither of two paths is a prefix of the other, so the places they name do not
overlap. -/
@[expose]
public def Path.disjoint (p q : Path) : Bool :=
  p.root != q.root || !(p.sel.isPrefixOf q.sel || q.sel.isPrefixOf p.sel)

/-! ## Calls -/

/-- Whether a parameter type is passed by reference: a reference or a slice. -/
@[expose]
public def Ty.isByRef : Ty → Bool
  | .ref _ _ | .slice _ _ => true
  | _ => false

/-- Whether a parameter type is an exclusive reference or slice, whose final value the callee
gives back. -/
@[expose]
public def Ty.isExclusive : Ty → Bool
  | .ref exclusive _ | .slice exclusive _ => exclusive
  | _ => false

/-- The value a call passes for one argument: the value at the place a reference names, the
array of a slice's elements, and any other value as it is. -/
@[expose]
public def State.passArg (st : State) (ty : Ty) (v : Val) : Option Val :=
  match ty.isByRef, v with
  | true, .ref path => st.get path
  | true, .slice array start len =>
    match st.get array with
    | some (.agg elems) => some (.agg ((elems.drop start).take len))
    | _ => none
  | true, _ => none
  | false, v => some v

/-- The values a call passes for its arguments. -/
@[expose]
public def State.passArgs (st : State) : List Ty → List Val → Option (List Val)
  | [], [] => some []
  | ty :: tys, v :: vs =>
    match st.passArg ty v, st.passArgs tys vs with
    | some here, some later => some (here :: later)
    | _, _ => none
  | [], _ :: _ | _ :: _, [] => none

/-- Write the final value of an exclusive reference or slice argument back to the place it
names. A slice's final value must be an array of the slice's length. -/
@[expose]
public def State.writeArg (st : State) (v final : Val) : Option State :=
  match v, final with
  | .ref path, final => st.set path final
  | .slice array start len, .agg new =>
    match st.get array with
    | some (.agg elems) =>
      if new.length = len then
        st.set array (.agg (elems.take start ++ new ++ elems.drop (start + len)))
      else none
    | _ => none
  | _, _ => none

/-- Write back the final values of a call's exclusive reference and slice arguments, given the
parameter types, the argument values and the final values in parameter order. -/
@[expose]
public def State.writeBack (st : State) : List Ty → List Val → List Val → Option State
  | [], [], [] => some st
  | [], [], _ :: _ => none
  | ty :: tys, v :: vs, finals =>
    if ty.isExclusive then
      match finals with
      | final :: rest =>
        match st.writeArg v final with
        | some st' => st'.writeBack tys vs rest
        | none => none
      | [] => none
    else st.writeBack tys vs finals
  | [], _ :: _, _ | _ :: _, [], _ => none

/-- How one parameter of an extern call crosses the call, given the value passed for it. This is
data. -/
public structure ExternParam where
  /-- the words the event records for the parameter: a value's number, or a slice's length -/
  words : List Nat
  /-- the type of the memory the parameter passes, a reference's target or the array of a slice's
  elements, when it passes memory -/
  passes : Option Ty
  /-- the encoding of the value in that memory -/
  bytes : List UInt8
  /-- whether the callee may write that memory -/
  exclusive : Bool
  deriving Repr

/-- The words that carry the encoding `bytes` of a scalar passed by value: the little-endian
number of the bytes when they fit in a word, and otherwise the number of the low word's bytes and
then that of the rest, because C passes a scalar wider than a word in two words, low word first. -/
@[expose]
public def scalarWords (width : Width) (bytes : List UInt8) : List Nat :=
  if bytes.length ≤ width.bytes then [Layout.bytesToNat bytes]
  else [Layout.bytesToNat (bytes.take width.bytes), Layout.bytesToNat (bytes.drop width.bytes)]

/-- How a parameter of type `ty` crosses an extern call when `v` is passed for it, or `none` when
the value has no encoding or an aggregate passed by value is wider than a word. A scalar crosses
in the words `scalarWords` gives, and an aggregate passed by value is the little-endian number of
its bytes. -/
@[expose]
public def externParam (width : Width) (ty : Ty) (v : Val) : Option ExternParam :=
  match ty with
  | .unit => if v = .unit then some ⟨[], none, [], false⟩ else none
  | .scalar s =>
    (Ty.scalar s).encode width v |>.map fun bytes => ⟨scalarWords width bytes, none, [], false⟩
  | .ref exclusive target =>
    (target.encode width v).map fun bytes => ⟨[], some target, bytes, exclusive⟩
  | .slice exclusive elem =>
    match v with
    | .agg elems =>
      let array : Ty := .arr elem elems.length
      (array.encode width v).map fun bytes => ⟨[elems.length], some array, bytes, exclusive⟩
    | _ => none
  | other =>
    match other.encode width v with
    | some bytes =>
      if bytes.length ≤ width.bytes then some ⟨[Layout.bytesToNat bytes], none, [], false⟩ else none
    | none => none

/-- How each parameter crosses an extern call, given the parameter types and the passed
values. -/
@[expose]
public def externParams (width : Width) : List Ty → List Val → Option (List ExternParam)
  | [], [] => some []
  | ty :: tys, v :: vs =>
    match externParam width ty v, externParams width tys vs with
    | some here, some later => some (here :: later)
    | _, _ => none
  | [], _ :: _ | _ :: _, [] => none

/-- The value of a type whose encoding is exactly `bytes`, or `none` when there is none. -/
@[expose]
public def Ty.ofBytes? (width : Width) (ty : Ty) (bytes : List UInt8) : Option Val :=
  match ty.decode width bytes with
  | some v => if ty.encode width v = some bytes then some v else none
  | none => none

/-- The final values of an extern call's exclusive parameters, and the bytes of the answer that
are left after them. This is data. -/
public structure ExternFinals where
  /-- the final values, in parameter order -/
  finals : List Val
  /-- the answer's bytes after those laid over the exclusive parameters -/
  rest : List UInt8

/-- Lay the answer's bytes over the memory of the exclusive parameters in order, each taking at
most its size and keeping its old bytes after those, and read each final value back, or give
`none` when the bytes over one parameter are not the encoding of a value. -/
@[expose]
public def externFinals (width : Width) : List ExternParam → List UInt8 → Option ExternFinals
  | [], out => some ⟨[], out⟩
  | param :: params, out =>
    match param.passes, param.exclusive with
    | some ty, true =>
      let written := out.take param.bytes.length
      match ty.ofBytes? width (written ++ param.bytes.drop written.length),
        externFinals width params (out.drop param.bytes.length) with
      | some final, some later => some { later with finals := final :: later.finals }
      | _, _ => none
    | _, _ => externFinals width params out

/-- The result of an extern call of result type `ty`, given the answer and the answer's bytes
left after the exclusive parameters. A result of at most two words is encoded by the low bytes
of the answer's word, and a wider one by the bytes left. -/
@[expose]
public def externResult (width : Width) (ty : Ty) (answer : ExternAnswer) (rest : List UInt8) :
    Option Val :=
  let size := ty.size width
  if size ≤ 2 * width.bytes then ty.ofBytes? width (Memory.natBytes answer.result size)
  else ty.ofBytes? width (rest.take size)

/-- Whether a system call may have a signature: its parameters are scalars and byte slices, and
its result is a scalar or `Unit`. -/
@[expose]
public def Sig.syscallForm (sig : Sig) : Bool :=
  sig.params.all
      (fun ty =>
        match ty with
        | .scalar _ | .slice _ (.scalar .u8) => true
        | _ => false) &&
    match sig.result with
    | .unit | .scalar _ => true
    | _ => false

/-- An extern call made against the oracle, given the passed values. A C function reads the
memory of every reference and slice, and a system call only that of the shared ones. -/
@[expose]
public def Ctx.callExtern (ctx : Ctx) (name : ExternName) (sig : Sig) (passed : List Val)
    (world : World) : Option CallResult :=
  let readsExclusive : Bool :=
    match name with
    | .cfn _ => true
    | .syscall _ => false
  if readsExclusive || sig.syscallForm then
    match externParams ctx.width sig.params passed with
    | some params =>
      let bytesIn : List UInt8 :=
        params.flatMap fun param => if param.exclusive && !readsExclusive then [] else param.bytes
      let call : ExternCall := { name, args := params.flatMap (·.words), bytesIn }
      let out := World.callExtern ctx.oracle world call
      match externFinals ctx.width params out.answer.bytesOut with
      | some written =>
        match externResult ctx.width sig.result out.answer written.rest with
        | some result => some { result, finals := written.finals, world := out.world }
        | none => none
      | none => none
    | none => none
  else none

/-- A call of a callee with the passed values: a Millipede function by its meaning in the
environment, and an extern against the oracle. -/
@[expose]
public def Ctx.call (ctx : Ctx) (callee : Callee) (sig : Sig) (passed : List Val) (world : World) :
    Option CallResult :=
  match callee with
  | .fn sym => ctx.env sym passed world
  | .externC sym => ctx.callExtern (.cfn sym) sig passed world
  | .syscall number => ctx.callExtern (.syscall number) sig passed world

/-! ## Terms -/

/-- Run `count` iterations of a loop body from counter value `counter`. The body is given as a
function of the counter's value and the state. An iteration that finishes normally or with
`continue` goes on to the next, `break` leaves the loop with the value `()`, and `return` leaves
it with its value. -/
@[expose]
public def Exp.iterate (body : Nat → State → Option Outcome) : Nat → Nat → State → Option Outcome
  | 0, _, st => some ⟨.normal .unit, st⟩
  | count + 1, counter, st =>
    match body counter st with
    | some ⟨.normal _, st'⟩ => Exp.iterate body count (counter + 1) st'
    | some ⟨.cont, st'⟩ => Exp.iterate body count (counter + 1) st'
    | some ⟨.brk, st'⟩ => some ⟨.normal .unit, st'⟩
    | some ⟨.ret v, st'⟩ => some ⟨.ret v, st'⟩
    | none => none

/-- The index of the first case equal to a number. -/
@[expose]
public def firstCase (cases : List Nat) (n : Nat) : Option Nat :=
  match cases with
  | [] => none
  | c :: rest => if c = n then some 0 else (firstCase rest n).map (· + 1)

/-- The outcome of a term that finishes normally with a value. -/
@[expose]
public def Outcome.value (v : Val) (st : State) : Outcome :=
  ⟨.normal v, st⟩

mutual
/-- The meaning of a term in a state, or `none` when it is stuck. Every node counts one step. -/
@[expose]
public def Exp.eval (ctx : Ctx) : Exp → State → Option Outcome
  | .atom a, st => (a.eval ctx.width st.cells).map fun v => .value v st.tick
  | .bin op ty lhs rhs, st =>
    match lhs.evalScalar ctx.width st.cells ty, rhs.evalScalar ctx.width st.cells ty with
    | some a, some b => (op.apply ctx.width ty a b).map fun v => .value v st.tick
    | _, _ => none
  | .checked op ty lhs rhs, st =>
    match lhs.evalScalar ctx.width st.cells ty, rhs.evalScalar ctx.width st.cells ty with
    | some a, some b => (op.apply ctx.width ty a b).map fun v => .value v st.tick
    | _, _ => none
  | .un op ty arg, st =>
    match arg.evalScalar ctx.width st.cells ty with
    | some a => (op.apply ctx.width ty a).map fun v => .value v st.tick
    | none => none
  | .read p, st =>
    match p.resolve ctx.width st with
    | some path => (st.get path).map fun v => .value v st.tick
    | none => none
  | .borrow _ p, st => (p.resolve ctx.width st).map fun path => .value (.ref path) st.tick
  | .borrow2 p q, st =>
    match p.resolve ctx.width st, q.resolve ctx.width st with
    | some pp, some qp =>
      if pp.disjoint qp then some (.value (.agg [.ref pp, .ref qp]) st.tick) else none
    | _, _ => none
  | .slice _ p lo hi, st =>
    match p.resolve ctx.width st, lo.evalScalar ctx.width st.cells .usize,
      hi.evalScalar ctx.width st.cells .usize with
    | some path, some l, some h =>
      match st.get path with
      | some (.agg elems) =>
        if l ≤ h ∧ h ≤ elems.length then some (.value (.slice path l (h - l)) st.tick) else none
      | some (.slice array start len) =>
        if l ≤ h ∧ h ≤ len then some (.value (.slice array (start + l) (h - l)) st.tick) else none
      | _ => none
    | _, _, _ => none
  | .len p, st =>
    match p.resolve ctx.width st with
    | some path =>
      match st.get path with
      | some (.slice _ _ len) => some (.value (.usize len) st.tick)
      | some (.agg elems) => some (.value (.usize elems.length) st.tick)
      | _ => none
    | none => none
  | .mk _ args, st =>
    (args.mapM (Atom.eval ctx.width st.cells)).map fun vs => .value (.agg vs) st.tick
  | .ctor _ tag payload, st =>
    (payload.eval ctx.width st.cells).map fun v => .value (.enum tag v) st.tick
  | .call callee sig args, st =>
    match args.mapM (Atom.eval ctx.width st.cells) with
    | some vals =>
      match st.passArgs sig.params vals with
      | some passed =>
        match ctx.call callee sig passed st.world with
        | some r =>
          (st.writeBack sig.params vals r.finals).map fun st' =>
            .value r.result
              { st' with
                world := r.world, steps := st.steps + 1 }
        | none => none
      | none => none
    | none => none
  | .letIn _ bound body, st =>
    match bound.eval ctx st.tick with
    | some ⟨.normal v, st'⟩ => (body.eval ctx (st'.push v)).map Outcome.pop
    | some ⟨signal, st'⟩ => some ⟨signal, st'⟩
    | none => none
  | .assign p rhs, st =>
    match rhs.eval ctx st.tick with
    | some ⟨.normal v, st'⟩ =>
      match p.resolve ctx.width st' with
      | some path => (st'.set path v).map fun st'' => .value .unit st''
      | none => none
    | some ⟨signal, st'⟩ => some ⟨signal, st'⟩
    | none => none
  | .seq first second, st =>
    match first.eval ctx st.tick with
    | some ⟨.normal _, st'⟩ => second.eval ctx st'
    | some ⟨signal, st'⟩ => some ⟨signal, st'⟩
    | none => none
  | .ite cond thenBranch elseBranch, st =>
    match cond.evalScalar ctx.width st.cells .bool with
    | some 1 => thenBranch.eval ctx st.tick
    | some 0 => elseBranch.eval ctx st.tick
    | _ => none
  | .matchEnum scrut arms, st =>
    match scrut.resolve ctx.width st with
    | some path =>
      match st.get path with
      | some (.enum tag payload) => (arms.evalArm ctx tag (st.tick.push payload)).map Outcome.pop
      | _ => none
    | none => none
  | .switch scrut cases arms dflt, st =>
    match scrut.evalNat ctx.width st.cells with
    | some n =>
      match firstCase cases n with
      | some k => arms.evalArm ctx k st.tick
      | none => dflt.eval ctx st.tick
    | none => none
  | .loop ty lo hi limit body, st =>
    match lo.evalScalar ctx.width st.cells ty, hi.evalScalar ctx.width st.cells ty with
    | some l, some h =>
      if h - l ≤ limit then
        Exp.iterate (fun i s => (body.eval ctx (s.push (.scalar ty i))).map Outcome.pop) (h - l) l
          st.tick
      else none
    | _, _ => none
  | .brk, st => some ⟨.brk, st.tick⟩
  | .cont, st => some ⟨.cont, st.tick⟩
  | .ret a, st => (a.eval ctx.width st.cells).map fun v => ⟨.ret v, st.tick⟩
/-- The meaning of arm `k` of a list of arms, or `none` when there is no such arm. -/
@[expose]
public def ExpList.evalArm (ctx : Ctx) : ExpList → Nat → State → Option Outcome
  | .nil, _, _ => none
  | .cons arm rest, k, st =>
    match k with
    | 0 => arm.eval ctx st
    | k + 1 => rest.evalArm ctx k st
end

/-! ## Functions -/

/-- The cells a function's body starts with, as two lists in parameter order. This is data. -/
public structure EntryCells where
  /-- the parameters' values; a reference parameter holds a reference to its target cell and a
  slice parameter a slice of all of its target cell -/
  params : List Val
  /-- the values of the reference and slice parameters, which are kept in cells below the
  parameters so that the parameters can refer to them -/
  targets : List Val
  deriving Repr

/-- Lay out the arguments of a call as the callee's entry cells, numbering the target cells from
level `next`. -/
@[expose]
public def entryCells : List Ty → List Val → Nat → Option EntryCells
  | [], [], _ => some ⟨[], []⟩
  | ty :: tys, v :: vs, next =>
    match ty, v with
    | .ref _ _, v =>
      (entryCells tys vs (next + 1)).map fun later =>
        ⟨.ref ⟨next, []⟩ :: later.params, v :: later.targets⟩
    | .slice _ _, .agg elems =>
      (entryCells tys vs (next + 1)).map fun later =>
        ⟨.slice ⟨next, []⟩ 0 elems.length :: later.params, .agg elems :: later.targets⟩
    | .slice _ _, _ => none
    | _, v => (entryCells tys vs next).map fun later => ⟨v :: later.params, later.targets⟩
  | [], _ :: _, _ | _ :: _, [], _ => none

/-- The final values of the exclusive reference and slice parameters, read from their target
cells, the first at level `next`. -/
@[expose]
public def finalValues (st : State) : List Ty → Nat → Option (List Val)
  | [], _ => some []
  | ty :: tys, next =>
    if ty.isByRef then
      if ty.isExclusive then
        match st.cellAt next, finalValues st tys (next + 1) with
        | some v, some later => some (v :: later)
        | _, _ => none
      else finalValues st tys (next + 1)
    else finalValues st tys next

/-- The value a function's body gives as its result: the value it finishes with normally or
returns. A body that ends with `break` or `continue` outside a loop is stuck. -/
@[expose]
public def Signal.result : Signal → Option Val
  | .normal v => some v
  | .ret v => some v
  | .brk | .cont => none

/-- The meaning of a function: run its body on cells that hold the arguments, then give back the
result and the final values of the exclusive reference and slice parameters. -/
@[expose]
public def Fn.meaning (ctx : Ctx) (f : Fn) : FnMeaning := fun args world =>
  match entryCells f.sig.params args 0 with
  | some entry =>
    let start : State :=
      { cells := entry.params.reverse ++ entry.targets.reverse, world, steps := 0 }
    match f.body.eval ctx start with
    | some out =>
      match out.signal.result, finalValues out.state f.sig.params 0 with
      | some result, some finals => some { result, finals, world := out.state.world }
      | _, _ => none
    | none => none
  | none => none

/-- Resolving a variable in bounds yields the path to its cell. -/
public theorem Place.resolve_var (width : Width) (st : State) (idx : Nat)
    (h : idx < st.cells.length) :
    Place.resolve width st (.var idx) = some ⟨st.cells.length - 1 - idx, []⟩ := by
  unfold Place.resolve
  rw [ite_eq_left h]

/-- Writing a place keeps the counted steps unchanged. -/
public theorem State.set_steps {st st' : State} {path : Path} {v : Val}
    (h : st.set path v = some st') : st'.steps = st.steps := by
  unfold State.set at h
  (repeat' split at h) <;> cases h
  rfl

/-- Writing a place leaves the world unchanged. -/
public theorem State.set_world {st st' : State} {path : Path} {v : Val}
    (h : st.set path v = some st') : st'.world = st.world := by
  unfold State.set at h
  (repeat' split at h) <;> cases h
  rfl

/-! ## Shared proof-helper bundles -/

/-- The fields of an `Exp.call` node grouped for Core proof helpers. This is data. -/
public structure CallArgs where
  /-- callee invoked by the call -/
  callee : Callee
  /-- callee signature -/
  sig : Sig
  /-- call argument atoms -/
  args : List Atom

/-- The fields of an `Exp.letIn` node grouped for Core proof helpers. This is data. -/
public structure LetArgs where
  /-- bound variable's type -/
  ty : Ty
  /-- bound expression -/
  bound : Exp
  /-- body expression -/
  body : Exp

/-- The fields of an `Exp.assign` node grouped for Core proof helpers. This is data. -/
public structure AssignArgs where
  /-- target place being written -/
  place : Place
  /-- right-hand side expression -/
  rhs : Exp

/-- The fields of an `Exp.seq` node grouped for Core proof helpers. This is data. -/
public structure SeqArgs where
  /-- first expression -/
  first : Exp
  /-- second expression -/
  second : Exp

/-- The fields of an `Exp.ite` node grouped for Core proof helpers. This is data. -/
public structure IteArgs where
  /-- condition atom -/
  cond : Atom
  /-- true branch expression -/
  thenBranch : Exp
  /-- false branch expression -/
  elseBranch : Exp

/-- The fields of an `Exp.switch` node grouped for Core proof helpers. This is data. -/
public structure SwitchArgs where
  /-- scrutinee atom -/
  scrut : Atom
  /-- case table -/
  cases : List Nat
  /-- case arms -/
  arms : ExpList
  /-- default branch expression -/
  dflt : Exp

/-- The fields of an `Exp.loop` node grouped for Core proof helpers. This is data. -/
public structure LoopArgs where
  /-- loop counter scalar type -/
  ty : Scalar
  /-- lower-bound atom -/
  lo : Atom
  /-- upper-bound atom -/
  hi : Atom
  /-- static iteration limit -/
  limit : Nat
  /-- loop body expression -/
  body : Exp

/-- The fields of an `Exp.bin` or `Exp.checked` node grouped for Core proof helpers. This is data. -/
public structure BinArgs where
  /-- binary operator -/
  op : BinOp
  /-- operand scalar type -/
  ty : Scalar
  /-- left operand atom -/
  lhs : Atom
  /-- right operand atom -/
  rhs : Atom

/-- A start state paired with an evaluation outcome for Core proof helpers. This is data. -/
public structure EvalRun where
  /-- state before evaluation -/
  st : State
  /-- outcome produced by evaluation -/
  out : Outcome

/-- Evaluating a leaf expression keeps the cells and world unchanged and advances steps by at most
one. -/
public theorem Exp.eval_leaf {ctx : Ctx} {e : Exp} {st : State} {out : Outcome}
    (nonStep :
      match e with
      | .call .. | .letIn .. | .assign .. | .seq .. | .ite .. | .matchEnum .. | .switch .. |
        .loop .. => False
      | _ => True)
    (ran : e.eval ctx st = some out) :
    out.state.cells = st.cells ∧ out.state.world = st.world ∧ out.state.steps ≤ st.steps + 1 := by
  cases e <;> try exact False.elim nonStep
  all_goals simp only [Exp.eval] at ran
  all_goals
    try
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp ran
      exact ⟨rfl, rfl, Nat.le_refl _⟩
  all_goals
    try
      cases ran
      exact ⟨rfl, rfl, Nat.le_refl _⟩
  all_goals repeat' split at ran
  all_goals
    first
    | ( obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp ran
        exact ⟨rfl, rfl, Nat.le_refl _⟩)
    | ( cases ran
        exact ⟨rfl, rfl, Nat.le_refl _⟩)
    | cases ran

end Millipede.Core
