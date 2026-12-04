module

public import Millipede.Core.Data
public import Millipede.Extern.CExt

@[expose] public section

/-!
# Terms of the core language

A Core term `Exp fnSigs varTypes t` is an intrinsically typed de Bruijn term of type `t` whose free
variables have the types `varTypes`, with index 0 for the head of `varTypes`, the innermost binder.
Ill-typed terms and unbound variables cannot be built. Terms are in A-normal form, so the operands
of primitives, conditions, constructors, scrutinees and arguments are atoms. `Exp` is therefore a
plain inductive type, and its meaning is defined by structural recursion.

The scalar and control constructs are atoms, `let`, `if`, primitive application, a bounded loop,
calls, `ok` and `err` with a `match` on the linear `Result`, and extern calls. A term
`Exp fnSigs varTypes t` may call the functions whose signatures `fnSigs` lists, naming its callee by
a membership `FMem s fnSigs`, and a library `FLib` gives the bodies, each placed after the functions
it calls, so recursion cannot be written. A call by `callB` or `callRefB` contains the callee's body
as a subterm instead. The memory constructs build values from atoms, read, assign and borrow places,
fill and empty `Slots` cells, take one step of an exhaustive match on an enum, call functions with
reference arguments, and test the obligations of partial operations at run time. A place is a
variable, a field, an element, a `Slots` cell, a slice, or a pair of elements.

The value semantics has no pointers. A borrow binds the place's value, and an exclusive borrow's
body hands back the updated value with its result, which is written back to the place when the
borrow ends. A call with reference arguments writes the callee's handed-back values to the
argument places in the same way. Assignment changes a place for its continuation, which is the
rest of the enclosing block, and the checker rejects writes to variables bound outside the
current block. The exception is a loop's carried variables, which the body may assign and hands
back with its accumulator, so the loop passes them on to the next iteration and to its
continuation.

## Theorem map

This file defines the syntax and proves only small facts that the elaborator and the lowering
cite. `Env.get_here` and `Env.get_there` read a variable of an environment, and `word_and_255`,
`trunc8_div` and `trunc8_mod` are the normal forms of byte operations computed through words.

The design is described in doc/design/embedding.md.
-/

namespace Millipede

/-- A typed de Bruijn index. `Mem t varTypes` is a position in `varTypes` that holds the type `t`.
-/
inductive Mem : Ty → List Ty → Type 1 where
  | here {t : Ty} {varTypes : List Ty} : Mem t (t :: varTypes)
  | there {t s : Ty} {varTypes : List Ty} : Mem t varTypes → Mem t (s :: varTypes)

/-- The numeric de Bruijn index of a `Mem`. -/
def Mem.idx {t : Ty} : {varTypes : List Ty} → Mem t varTypes → Nat
  | _, .here => 0
  | _, .there m => m.idx + 1

/-- An environment, which holds one value for each type in `varTypes`. It is an inductive type, so
`simp` sees through it. -/
inductive Env : List Ty → Type 1 where
  | nil : Env []
  | cons {t : Ty} {varTypes : List Ty} : t.carrier → Env varTypes → Env (t :: varTypes)

/-- Look up a variable. -/
def Env.get {t : Ty} : {varTypes : List Ty} → Env varTypes → Mem t varTypes → t.carrier
  | _, .cons v _, .here => v
  | _, .cons _ env, .there m => env.get m

@[simp] theorem Env.get_here {t : Ty} {varTypes : List Ty} (v : t.carrier) (env : Env varTypes) :
    (Env.cons v env).get .here = v := rfl
@[simp] theorem Env.get_there {t s : Ty} {varTypes : List Ty} (v : s.carrier) (env : Env varTypes)
    (m : Mem t varTypes) : (Env.cons v env).get (.there m) = env.get m := rfl

/-- The occupancies of an environment's values, in order. They exist only in proofs. -/
def Env.occs : {varTypes : List Ty} → Env varTypes → List (Option (List Bool))
  | _, .nil => []
  | _, .cons v env => Data.occs v ++ env.occs

@[simp] theorem Env.occs_nil : (Env.nil).occs = [] := rfl
@[simp] theorem Env.occs_cons {t : Ty} {varTypes : List Ty} (v : t.carrier) (env : Env varTypes) :
    (Env.cons v env).occs = Data.occs v ++ env.occs := rfl

/-- An atom, which is a variable or a literal. -/
inductive Atom (varTypes : List Ty) : Ty → Type 1 where
  | var {t : Ty} : Mem t varTypes → Atom varTypes t
  | lit {t : Ty} : t.carrier → Atom varTypes t

/-- The value of an atom. -/
def Atom.denote {varTypes : List Ty} {t : Ty} : Atom varTypes t → Env varTypes → t.carrier
  | .var m, env => env.get m
  | .lit v, _ => v

/-- A list of atoms, one per type in `params`. -/
inductive Args (varTypes : List Ty) : List Ty → Type 1 where
  | nil : Args varTypes []
  | cons {t : Ty} {ts : List Ty} : Atom varTypes t → Args varTypes ts → Args varTypes (t :: ts)

/-- The environment built from argument atoms, with the first argument at the head. -/
def Args.denote {varTypes : List Ty} : {ps : List Ty} → Args varTypes ps → Env varTypes → Env ps
  | _, .nil, _ => .nil
  | _, .cons a as, env => .cons (a.denote env) (as.denote env)

/-! ## Primitives

A primitive is data rather than a constructor of `Exp`. Each has a name, a cost and a total
meaning that is exactly what the machine does, so `+`, `-` and `*` wrap, `x / 0 = 0`,
`x % 0 = x`, and shift amounts are taken modulo 64. Operands are in the order of `params`, so `sub`
computes `x - y` with `x` first.

The primitives `add`, `sub`, `mul` and `trunc8` wrap. Each has a twin with the suffix `Nuw`, for
"no unsigned wrap", which denotes the same machine operation and carries the obligation that the
mathematical result fits the width. The twins are the meaning of the source operators `+`, `-`
and `*`, and the wrapping primitives that of `+%`, `-%` and `*%`. In the same way `udivNz` and
`umodNz` denote `udiv` and `umod` with the obligation that the divisor is not zero, and they are
the meaning of the source operators `/` and `%`. -/

/-- The primitives on `U64` and `Bool`, and the conversions between `U8` and `U64`. `zext8` widens
a byte and `trunc8` keeps the low byte of a word, and the elaborator wraps the `U64` operations in
these conversions to compute on bytes. The machine loads a byte zero-extended and stores it with
a byte store, so `zext8` is a move and `trunc8` a mask. The primitives on sizes, whose names end in
`W`, are the checked arithmetic and the comparisons of `Word`, and the conversions between sizes,
words and bytes. -/
inductive Prim : List Ty → Ty → Type 1 where
  | add : Prim [.u64, .u64] .u64
  | sub : Prim [.u64, .u64] .u64
  | mul : Prim [.u64, .u64] .u64
  | udiv : Prim [.u64, .u64] .u64
  | umod : Prim [.u64, .u64] .u64
  | band : Prim [.u64, .u64] .u64
  | bor : Prim [.u64, .u64] .u64
  | bxor : Prim [.u64, .u64] .u64
  | shl : Prim [.u64, .u64] .u64
  | shr : Prim [.u64, .u64] .u64
  | bnot : Prim [.u64] .u64
  | eq : Prim [.u64, .u64] .bool
  | ne : Prim [.u64, .u64] .bool
  | ult : Prim [.u64, .u64] .bool
  | ule : Prim [.u64, .u64] .bool
  | ugt : Prim [.u64, .u64] .bool
  | uge : Prim [.u64, .u64] .bool
  | not : Prim [.bool] .bool
  | and : Prim [.bool, .bool] .bool
  | or : Prim [.bool, .bool] .bool
  | beq : Prim [.bool, .bool] .bool
  | zext8 : Prim [.u8] .u64
  | trunc8 : Prim [.u64] .u8
  /-- `x + y` with the obligation `x + y < 2^64`, the source `+` -/
  | addNuw : Prim [.u64, .u64] .u64
  /-- `x - y` with the obligation `y ≤ x` -/
  | subNuw : Prim [.u64, .u64] .u64
  /-- `x * y` with the obligation `x * y < 2^64` -/
  | mulNuw : Prim [.u64, .u64] .u64
  /-- the low byte of a word with the obligation `x < 2^8`, which narrows the word result of
  `+`, `-` or `*` on `UInt8` -/
  | trunc8Nuw : Prim [.u64] .u8
  /-- `x / y` with the obligation `y ≠ 0` -/
  | udivNz : Prim [.u64, .u64] .u64
  /-- `x % y` with the obligation `y ≠ 0` -/
  | umodNz : Prim [.u64, .u64] .u64
  /-- the size `x + y` with the obligation `x + y ≤ Word.max` -/
  | addW : Prim [.usize, .usize] .usize
  /-- the size `x - y` with the obligation `y ≤ x` -/
  | subW : Prim [.usize, .usize] .usize
  /-- the size `x * y` with the obligation `x * y ≤ Word.max` -/
  | mulW : Prim [.usize, .usize] .usize
  /-- the size `x / y` with the obligation `y ≠ 0` -/
  | divW : Prim [.usize, .usize] .usize
  /-- the size `x % y` with the obligation `y ≠ 0` -/
  | modW : Prim [.usize, .usize] .usize
  | eqW : Prim [.usize, .usize] .bool
  | neW : Prim [.usize, .usize] .bool
  | ltW : Prim [.usize, .usize] .bool
  | leW : Prim [.usize, .usize] .bool
  /-- a word as a size, with the obligation `x ≤ Word.max` -/
  | wordOfU64 : Prim [.u64] .usize
  /-- a size as a word -/
  | wordToU64 : Prim [.usize] .u64
  /-- a byte as a size -/
  | wordOfU8 : Prim [.u8] .usize
  /-- the low byte of a size, with the obligation `x < 2^8` -/
  | wordToU8 : Prim [.usize] .u8
  /-- `x + y` on sizes, wrapping, without an obligation -/
  | addWrap : Prim [.usize, .usize] .usize
  /-- `x - y` on sizes, wrapping, without an obligation -/
  | subWrap : Prim [.usize, .usize] .usize
  /-- `x * y` on sizes, wrapping, without an obligation -/
  | mulWrap : Prim [.usize, .usize] .usize
  /-- `x / y` on sizes, with `x / 0 = 0` -/
  | divWrap : Prim [.usize, .usize] .usize
  /-- `x % y` on sizes, with `x % 0 = x` -/
  | modWrap : Prim [.usize, .usize] .usize
  /-- a word as a size, without an obligation -/
  | wordOfU64Wrap : Prim [.u64] .usize
  /-- the low byte of a size, without an obligation -/
  | wordToU8Wrap : Prim [.usize] .u8
  /-- `x >>> y` on sizes, with the amount taken modulo 64 -/
  | shrW : Prim [.usize, .usize] .usize
  /-- `x &&& y` on sizes -/
  | bandW : Prim [.usize, .usize] .usize

/-- The source-level name of a primitive. -/
def Prim.name {ps : List Ty} {r : Ty} : Prim ps r → String
  | .add => "+%" | .sub => "-%" | .mul => "*%" | .udiv => "udiv" | .umod => "umod"
  | .band => "&&&" | .bor => "|||" | .bxor => "^^^" | .shl => "<<<" | .shr => ">>>"
  | .bnot => "~~~"
  | .eq => "==" | .ne => "!=" | .ult => "<" | .ule => "<=" | .ugt => ">" | .uge => ">="
  | .not => "!" | .and => "&&" | .or => "||" | .beq => "==b"
  | .zext8 => "toUInt64" | .trunc8 => "toUInt8"
  | .addNuw => "+" | .subNuw => "-" | .mulNuw => "*" | .trunc8Nuw => "toUInt8!"
  | .udivNz => "/" | .umodNz => "%"
  | .addW => "+" | .subW => "-" | .mulW => "*" | .divW => "/" | .modW => "%"
  | .eqW => "==" | .neW => "!=" | .ltW => "<" | .leW => "<="
  | .wordOfU64 => "toUsize" | .wordToU64 => "toUInt64" | .wordOfU8 => "toUsize"
  | .wordToU8 => "toUInt8"
  | .addWrap => "+%" | .subWrap => "-%" | .mulWrap => "*%" | .divWrap => "udiv"
  | .modWrap => "umod" | .wordOfU64Wrap => "toUsize%" | .wordToU8Wrap => "toUInt8%"
  | .shrW => ">>>" | .bandW => "&&&"

/-- The meaning of a primitive. It is total, because Lean's `UInt64` operations already wrap, give
`x / 0 = 0` and `x % 0 = x`, and take shift amounts modulo 64. -/
def Prim.denote : {ps : List Ty} → {r : Ty} → Prim ps r → Env ps → r.carrier
  | _, _, .add, env => (env.get .here : UInt64) + env.get (.there .here)
  | _, _, .sub, env => (env.get .here : UInt64) - env.get (.there .here)
  | _, _, .mul, env => (env.get .here : UInt64) * env.get (.there .here)
  | _, _, .udiv, .cons (x : UInt64) (.cons (y : UInt64) .nil) => x / y
  | _, _, .umod, .cons (x : UInt64) (.cons (y : UInt64) .nil) => x % y
  | _, _, .band, .cons (x : UInt64) (.cons (y : UInt64) .nil) => x &&& y
  | _, _, .bor, .cons (x : UInt64) (.cons (y : UInt64) .nil) => x ||| y
  | _, _, .bxor, .cons (x : UInt64) (.cons (y : UInt64) .nil) => x ^^^ y
  | _, _, .shl, .cons (x : UInt64) (.cons (y : UInt64) .nil) => x <<< y
  | _, _, .shr, .cons (x : UInt64) (.cons (y : UInt64) .nil) => x >>> y
  | _, _, .bnot, .cons (x : UInt64) .nil => ~~~x
  | _, _, .eq, .cons (x : UInt64) (.cons (y : UInt64) .nil) => decide (x = y)
  | _, _, .ne, .cons (x : UInt64) (.cons (y : UInt64) .nil) => decide (x ≠ y)
  | _, _, .ult, .cons (x : UInt64) (.cons (y : UInt64) .nil) => decide (x < y)
  | _, _, .ule, .cons (x : UInt64) (.cons (y : UInt64) .nil) => decide (x ≤ y)
  | _, _, .ugt, .cons (x : UInt64) (.cons (y : UInt64) .nil) => decide (y < x)
  | _, _, .uge, .cons (x : UInt64) (.cons (y : UInt64) .nil) => decide (y ≤ x)
  | _, _, .not, .cons (x : Bool) .nil => !x
  | _, _, .and, .cons (x : Bool) (.cons (y : Bool) .nil) => x && y
  | _, _, .or, .cons (x : Bool) (.cons (y : Bool) .nil) => x || y
  | _, _, .beq, .cons (x : Bool) (.cons (y : Bool) .nil) => x == y
  | _, _, .zext8, .cons (x : UInt8) .nil => x.toUInt64
  | _, _, .trunc8, env => (env.get .here : UInt64).toUInt8
  | _, _, .addNuw, env => (env.get .here : UInt64) + env.get (.there .here)
  | _, _, .subNuw, env => (env.get .here : UInt64) - env.get (.there .here)
  | _, _, .mulNuw, env => (env.get .here : UInt64) * env.get (.there .here)
  | _, _, .trunc8Nuw, env => (env.get .here : UInt64).toUInt8
  | _, _, .udivNz, .cons (x : UInt64) (.cons (y : UInt64) .nil) => x / y
  | _, _, .umodNz, .cons (x : UInt64) (.cons (y : UInt64) .nil) => x % y
  | _, _, .addW, env => (env.get .here : Word) + env.get (.there .here)
  | _, _, .subW, env => (env.get .here : Word) - env.get (.there .here)
  | _, _, .mulW, env => (env.get .here : Word) * env.get (.there .here)
  | _, _, .divW, env => (env.get .here : Word) / env.get (.there .here)
  | _, _, .modW, env => (env.get .here : Word) % env.get (.there .here)
  | _, _, .eqW, env => decide ((env.get .here : Word) = env.get (.there .here))
  | _, _, .neW, env => decide ((env.get .here : Word) ≠ env.get (.there .here))
  | _, _, .ltW, env => decide ((env.get .here : Word) < env.get (.there .here))
  | _, _, .leW, env => decide ((env.get .here : Word) ≤ env.get (.there .here))
  | _, _, .wordOfU64, env => (env.get .here : UInt64)
  | _, _, .wordToU64, env => (env.get .here : Word)
  | _, _, .wordOfU8, env => (env.get .here : UInt8).toUInt64
  | _, _, .wordToU8, env => (env.get .here : Word).toUInt8
  | _, _, .addWrap, env => (env.get .here : Word) + env.get (.there .here)
  | _, _, .subWrap, env => (env.get .here : Word) - env.get (.there .here)
  | _, _, .mulWrap, env => (env.get .here : Word) * env.get (.there .here)
  | _, _, .divWrap, env => (env.get .here : Word) / env.get (.there .here)
  | _, _, .modWrap, env => (env.get .here : Word) % env.get (.there .here)
  | _, _, .wordOfU64Wrap, env => (env.get .here : UInt64)
  | _, _, .wordToU8Wrap, env => (env.get .here : Word).toUInt8
  | _, _, .shrW, env => (env.get .here : Word) >>> env.get (.there .here)
  | _, _, .bandW, env => (env.get .here : Word) &&& env.get (.there .here)

-- `+ - *`, the narrowing, their `Nuw` twins and the primitives on sizes read their operands with
-- `Env.get` instead of matching the environment, because `simp` unfolds that form several times
-- faster in the normal form of `mp def` and in `mp_safe`, and because a match on the environment
-- of a primitive on sizes does not reduce. The other primitives keep the matching form, in which
-- the normal forms of existing programs are stated.

/-- The obligation of a primitive, which says that the mathematical result of a `Nuw` primitive
fits its width, that the result of a checked primitive on sizes is at most `Word.max`, that a
divisor is nonzero, and is `True` for every other primitive. -/
def Prim.ok : {ps : List Ty} → {r : Ty} → Prim ps r → Env ps → Prop
  | _, _, .addNuw, env =>
    (env.get .here : UInt64).toNat + (env.get (.there .here) : UInt64).toNat < 2 ^ 64
  | _, _, .subNuw, env => (env.get (.there .here) : UInt64).toNat ≤ (env.get .here : UInt64).toNat
  | _, _, .mulNuw, env =>
    (env.get .here : UInt64).toNat * (env.get (.there .here) : UInt64).toNat < 2 ^ 64
  | _, _, .trunc8Nuw, env => (env.get .here : UInt64).toNat < 2 ^ 8
  | _, _, .udivNz, env => (env.get (.there .here) : UInt64) ≠ 0
  | _, _, .umodNz, env => (env.get (.there .here) : UInt64) ≠ 0
  | _, _, .addW, env =>
    (env.get .here : Word).toNat + (env.get (.there .here) : Word).toNat ≤ Word.max
  | _, _, .subW, env => (env.get (.there .here) : Word).toNat ≤ (env.get .here : Word).toNat
  | _, _, .mulW, env =>
    (env.get .here : Word).toNat * (env.get (.there .here) : Word).toNat ≤ Word.max
  | _, _, .divW, env => (env.get (.there .here) : Word) ≠ 0
  | _, _, .modW, env => (env.get (.there .here) : Word) ≠ 0
  | _, _, .wordOfU64, env => (env.get .here : UInt64).toNat ≤ Word.max
  | _, _, .wordToU8, env => (env.get .here : Word).toNat < 2 ^ 8
  | _, _, _, _ => True

/-- Whether a primitive has no obligation, which holds for every primitive but the `Nuw` ones. -/
def Prim.total {ps : List Ty} {r : Ty} : Prim ps r → Bool
  | .addNuw | .subNuw | .mulNuw | .trunc8Nuw | .udivNz | .umodNz => false
  | .addW | .subW | .mulW | .divW | .modW | .wordOfU64 | .wordToU8 => false
  | _ => true

theorem Prim.ok_of_total {ps : List Ty} {r : Ty} (p : Prim ps r) (h : p.total = true)
    (env : Env ps) : p.ok env := by
  cases p <;> simp_all [Prim.total, Prim.ok]

/-- Masking a word to its low byte is the byte's zero extension, which is how the machine
computes `trunc8`. -/
theorem word_and_255 (x : UInt64) : x &&& 255 = x.toUInt8.toUInt64 := by
  rw [UInt64.toUInt64_toUInt8]
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_and, UInt64.toNat_mod]
  exact Nat.and_two_pow_sub_one_eq_mod _ 8

/-- Byte division computed through words, the normal form of a `UInt8` division in `mp def`. -/
theorem trunc8_div (a b : UInt8) : (a.toUInt64 / b.toUInt64).toUInt8 = a / b := by
  rw [← UInt8.toUInt64_div, UInt8.toUInt8_toUInt64]

/-- Byte remainder through words. -/
theorem trunc8_mod (a b : UInt8) : (a.toUInt64 % b.toUInt64).toUInt8 = a % b := by
  rw [← UInt8.toUInt64_mod, UInt8.toUInt8_toUInt64]

/-! ## Externs

An extern signature lists its parameters by kind. A word is passed as a word. An input buffer is
read by the extern and is either a constant byte string or a shared slice of a byte array. An
output buffer `bufOut cap` is written by the extern, up to `cap` bytes, and the program receives
the bytes through the call's value. A mutable slice of a byte array, `sliceOut`, receives up to
`cap` bytes chosen by the oracle, and the program receives the raw result word. Events record
word arguments and buffer contents, never addresses. -/

/-- The kinds of extern parameter. -/
inductive ExtParam where
  /-- a 64-bit word -/
  | word
  /-- a buffer the callee reads, passed as a pointer and a length -/
  | bufIn
  /-- a buffer of `cap` bytes the callee writes, passed as a pointer and a capacity; the program
  receives its contents through the call's value -/
  | bufOut (cap : Nat)
  /-- a mutable slice of bytes the callee writes, passed as a pointer and a capacity; the bytes
  land in the slice -/
  | sliceOut
  /-- a `U64` variable that receives the second result word of a C function returning two words,
  which it leaves in `rdx`; it is not passed to the callee -/
  | wordOut
deriving DecidableEq, Repr

/-- An extern's signature. Every extern returns one `U64` word, and a C function may deliver a
second word into a `wordOut` parameter. A `noreturn` extern such as
`exit` halts the program, so its event is the last one. An extern with `c` is a C function, and
`c` holds what the program assumes about the function's cost and stack, while an extern without
it is a system call. This is data. -/
structure ExtSig where
  /-- the extern's symbol, which names its events -/
  sym : String
  /-- the kinds of the extern's parameters -/
  params : List ExtParam
  /-- whether a call halts the program, as `exit` does -/
  noreturn : Bool := false
  /-- for a C function, what the program assumes about its cost and stack; `none` for a system
  call -/
  cExt : Option CExt := none
deriving DecidableEq, Repr

/-- The stack bytes that an external call uses below the caller's frame, given the stack `some n`
that a C function declares or `none` for a system call. A C call takes `n` rounded up to whole
8-byte words and at least one word, because the `call` itself pushes the return address; a system
call takes none. The rounding keeps every stack bound a whole number of words. -/
def cCallStack : Option Nat → Nat
  | some n => 8 * ((n - 1) / 8 + 1)
  | none => 0

/-- The stack of an external call is a whole number of words. -/
theorem dvd_cCallStack : ∀ c : Option Nat, 8 ∣ cCallStack c
  | some _ => Nat.dvd_mul_right _ _
  | none => Nat.dvd_zero _

/-- The stack bytes that a call of the extern uses below the caller's frame: `cCallStack` of a C
function's declared stack, which counts as `0` when it declares none, and `0` for a system call. -/
def ExtSig.cStack (sig : ExtSig) : Nat :=
  match sig.cExt with
  | some x => cCallStack (some (x.stack.getD 0))
  | none => 0

/-- The C function of the extern with its assumptions, as a list of at most one entry. -/
def ExtSig.cList (sig : ExtSig) : List (String × CExt) :=
  match sig.cExt with
  | some x => [(sig.sym, x)]
  | none => []

/-- `exit(code)`, which records its event and ends the trace. -/
def ExtSig.exit : ExtSig := { sym := "exit", params := [.word], noreturn := true }

/-- `write(fd, buf)`, where the callee reads `buf`, either constant bytes or a shared slice of a
byte array, and the oracle supplies the result word. -/
def ExtSig.write : ExtSig := { sym := "write", params := [.word, .bufIn] }

/-- `read(fd, buf, 1)`, where the callee writes at most one byte and the oracle supplies the
result and the byte. The value is the byte, or `2^64 - 1` at the end of input or on an error. -/
def ExtSig.read : ExtSig := { sym := "read", params := [.word, .bufOut 1] }

/-! ## Memory building blocks -/

/-- Binder modes are an owned value, a shared reference `&T` and an exclusive reference `&mut T`.
Modes appear in the checker and in call arguments but not in types. In the value semantics a
`shr` binder holds the value, and a `mut` binder holds the value that its scope hands back at its
end. -/
inductive Mode where
  | own
  | shr
  | mut
deriving DecidableEq, Repr

/-- How the memory lowering lays out the value that a constructor builds. -/
inductive CtorKind where
  /-- the arguments are the fields, in order -/
  | struct
  /-- variant number `i` of a sum; the single argument is the payload -/
  | variant (i : Nat)
  /-- the arguments are the elements, in order -/
  | array
  /-- every element or cell is the single argument, or every cell is empty -/
  | fill
  /-- the arguments are the components of the tuple `Ty.tup ps`, nested pairs ending in `Unit`;
  a function with `&mut` parameters hands back such a tuple of its result and the final values
  of its references, built at once -/
  | tuple
deriving DecidableEq, Repr

/-! ### Laws of the building blocks

A lens, constructor or split carries arbitrary Lean functions, which the memory lowering cannot
inspect. It compiles a field access to an offset, a constructor to byte copies and a split to a
tag test, all read off the layouts. The laws below say that the functions agree with those
layouts. Each building block carries an optional certificate of its law, and the compiler refuses
a program with an uncertified building block, so every program it compiles is lawful. The layout
helpers are defined here, in the namespace `Flat` where the memory lowering uses them, because
the laws need them. -/

namespace Flat

/-- Replaces the bytes of `bs` at `o` by `vb`. -/
def splice (bs : List UInt8) (o : Nat) (vb : List UInt8) : List UInt8 :=
  bs.take o ++ vb ++ bs.drop (o + vb.length)

/-- The byte ranges `[a, a+la)` and `[b, b+lb)` are disjoint. -/
def Disj (a la b lb : Nat) : Prop := a + la ≤ b ∨ b + lb ≤ a

instance (a la b lb : Nat) : Decidable (Disj a la b lb) := inferInstanceAs (Decidable (_ ∨ _))

/-- The offset of the payload of a sum shape, and 0 for other shapes. -/
def payloadOff : Shape → Nat
  | .sum vs => Shape.payloadOffset vs
  | _ => 0

/-- The offset of field `i` of a struct shape, and 0 for other shapes. -/
def fieldOff : Shape → Nat → Nat
  | .prod fs, i => Shape.fieldOffset fs i
  | _, _ => 0

/-- The offset of field number `i` of `s`. -/
def lensOffAt (s : Ty) (i : Nat) : Nat :=
  match s.data.shape with
  | .prod fs => Shape.fieldOffset fs i
  | _ => 0

/-- The offsets of the components of `tup os` inside a value at offset `o`, where `tup os` is
nested pairs ending in `Unit`. -/
def tupOffs : List Ty → Nat → List Nat
  | [], _ => []
  | t :: ts, o => o :: tupOffs ts (o + fieldOff (Data.shape (t.carrier × (Ty.tup ts).carrier)) 1)

/-- Where a constructor of kind `kind` from `params` into `t` puts its arguments, and its tag. -/
def planOf (ps : List Ty) (t : Ty) (kind : CtorKind) : List (List Nat) × Option Nat :=
  match kind, t.data.shape with
  | .struct, .prod fs => ((Shape.prodOffsets 0 fs).map fun o => [o], none)
  | .variant i, .sum vs => ([[Shape.payloadOffset vs]], some i)
  | .array, .array _ s => ((List.range ps.length).map fun j => [j * s.size], none)
  | .fill, .array n s => ([(List.range n).map fun j => j * s.size], none)
  | .fill, .slots n s => ([(List.range n).map fun j => j * s.size], none)
  | .tuple, .prod [_, _] => ((tupOffs ps 0).map fun o => [o], none)
  | _, _ => ([], none)

/-- How the rest of a `case`, the `q` value, is built from the scrutinee's bytes. `payload` copies
the payload, for the last two variants of an enum, where `q` is the other payload. `retag po' m`
writes the renumbered tag at 0 and copies `m` payload bytes to `po'`, where `q` is a sum of the
remaining variants. `whole` copies the whole value with its tag, where `q` is the scrutinee's own
type, as in the split chain that `deriving Data` generates. -/
inductive RestMode where
  | payload
  | retag (po' m : Nat)
  | whole
deriving DecidableEq, Repr

/-- The rest mode of a split from `t` with rest `q`, read off the shapes. -/
def modeOf (t q : Ty) : RestMode :=
  match t.data.shape, q.data.shape with
  | .sum vs, .sum vs' => if vs.length ≤ 2 then .payload
      else if vs'.length = vs.length then .whole
      else .retag (Shape.payloadOffset vs') (Shape.sizeMax vs')
  | _, _ => .payload

/-- The placements of the arguments, an `(offset, size)` pair for every copy of every argument. -/
def placements : List Ty → List (List Nat) → List (Nat × Nat)
  | t :: ts, os :: oss => os.map (fun o => (o, t.size)) ++ placements ts oss
  | _, _ => []

/-- `bs` holds argument `j` at each of its offsets. -/
def ArgsAt : {ps : List Ty} → List (List Nat) → Env ps → List UInt8 → Prop
  | _, os :: oss, .cons (t := t) v env, bs =>
    (∀ o ∈ os, Data.reprBytes v (slice bs o t.size)) ∧ ArgsAt oss env bs
  | _, _, _, _ => True

/-- `bs` starts with the tag byte, if there is one. -/
def TagAt : Option Nat → List UInt8 → Prop
  | some i, bs => bs.head? = some (UInt64.ofNat i).toUInt8
  | none, _ => True

/-- The bytes that a `case`'s rest is built from, as described at `RestMode`. -/
def RestOk (mode : RestMode) (tag po qsize : Nat) (bs qb : List UInt8) : Prop :=
  match mode with
  | .payload => qb = slice bs po qsize
  | .whole => qb = bs
  | .retag po' m =>
    qb.head? = some ((bs.headD 0).toUInt64 -
        (if UInt64.ofNat tag < (bs.headD 0).toUInt64 then 1 else 0)).toUInt8 ∧
      slice qb po' m = slice bs po m

/-- The byte law of a lens of field number `index` of `s`, with projection `get` and update `set`.
The field lies at `lensOffAt s index` inside the struct, `get` reads its bytes and `set` splices
them. -/
def LensBytes (s t : Ty) (index : Nat) (get : s.carrier → t.carrier)
    (set : s.carrier → t.carrier → s.carrier) : Prop :=
  lensOffAt s index + t.size ≤ s.size ∧
  (∀ (x : s.carrier) (bs : List UInt8), Data.reprBytes x bs →
    Data.reprBytes (get x) (slice bs (lensOffAt s index) t.size)) ∧
  (∀ (x : s.carrier) (v : t.carrier) (bs vb : List UInt8), Data.reprBytes x bs →
    Data.reprBytes v vb → Data.reprBytes (set x v) (splice bs (lensOffAt s index) vb))

/-- The occupancy law of a lens. The field's occupancies are the struct's at
`Data.occsOff index`, and `set` replaces exactly those. Bytes do not show whether a `Slots` cell is
full, so the byte law alone does not say that updating one field leaves another field's cells
full, and this law does. -/
def LensOccs (s t : Ty) (index : Nat) (get : s.carrier → t.carrier)
    (set : s.carrier → t.carrier → s.carrier) : Prop :=
  Data.occsOff s.carrier index + Data.occsN t.carrier ≤ Data.occsN s.carrier ∧
  (∀ x : s.carrier, Data.occs (get x) =
    ((Data.occs x).drop (Data.occsOff s.carrier index)).take (Data.occsN t.carrier)) ∧
  (∀ (x : s.carrier) (v : t.carrier), Data.occs (set x v) =
    (Data.occs x).take (Data.occsOff s.carrier index) ++ Data.occs v ++
      (Data.occs x).drop (Data.occsOff s.carrier index + Data.occsN t.carrier))

/-- The law of a lens, which is its byte law and its occupancy law together. -/
def LensLaw (s t : Ty) (index : Nat) (get : s.carrier → t.carrier)
    (set : s.carrier → t.carrier → s.carrier) : Prop :=
  LensBytes s t index get set ∧ LensOccs s t index get set

/-- The law of a constructor of kind `kind` that builds `t` from `params` with `build`. Its
placements are inside the value, pairwise disjoint and after the tag byte, and any bytes that hold
the arguments and the tag represent the built value. -/
def CtorLaw (ps : List Ty) (t : Ty) (kind : CtorKind) (build : Env ps → t.carrier) : Prop :=
  (∀ q ∈ placements ps (planOf ps t kind).1, q.1 + q.2 ≤ t.size ∧
    ((planOf ps t kind).2.isSome → 1 ≤ q.1)) ∧
  (placements ps (planOf ps t kind).1).Pairwise (fun a b => Disj a.1 a.2 b.1 b.2) ∧
  ((planOf ps t kind).2.isSome → 1 ≤ t.size) ∧
  ∀ (env : Env ps) (bs : List UInt8), bs.length = t.size → TagAt (planOf ps t kind).2 bs →
    ArgsAt (planOf ps t kind).1 env bs → Data.reprBytes (build env) bs

/-- The law of a split that tests variant `tag` of `t` with `split`. The tag byte decides the arm,
the payload of the tested variant is at the payload offset, and the rest is built as `RestOk`
says in the mode `modeOf t q`. -/
def SplitLaw (t p q : Ty) (tag : Nat) (split : t.carrier → p.carrier ⊕ q.carrier) : Prop :=
  payloadOff t.data.shape + p.size ≤ t.size ∧ 1 ≤ t.size ∧
  (match modeOf t q with
   | .payload => payloadOff t.data.shape + q.size ≤ t.size
   | .whole => q.size = t.size
   | .retag po' m => 1 ≤ po' ∧ po' + m ≤ q.size ∧ payloadOff t.data.shape + m ≤ t.size) ∧
  ∀ (x : t.carrier) (bs : List UInt8), Data.reprBytes x bs →
    (∀ a, split x = .inl a → (bs.headD 0).toUInt64 = UInt64.ofNat tag ∧
      Data.reprBytes a (slice bs (payloadOff t.data.shape) p.size)) ∧
    (∀ b, split x = .inr b → (bs.headD 0).toUInt64 ≠ UInt64.ofNat tag ∧
      ∀ qb, qb.length = q.size → RestOk (modeOf t q) tag (payloadOff t.data.shape) q.size bs qb →
        Data.reprBytes b qb)

end Flat

/-- A field of the struct `s` with type `t`. It has a name, a position `index` that fixes its
offset, a projection, an update, and an optional certificate that these agree with the layout,
which the compiler requires. The borrow checker relies on distinct indices of one struct being
disjoint fields. This is a mix: `law` is an optional proof and the other fields are data. -/
structure Lens (s t : Ty) where
  /-- the field's name, for messages -/
  name : String
  /-- the field's position in the struct, which fixes its offset -/
  index : Nat
  /-- reads the field -/
  get : s.carrier → t.carrier
  /-- replaces the field -/
  set : s.carrier → t.carrier → s.carrier
  /-- the certificate that `get` and `set` agree with the layout -/
  law : Option (PLift (Flat.LensLaw s t index get set)) := none

/-- A constructor, a total function from argument values to a value of `t`, with an optional
certificate that it agrees with the layout. Structs, enum variants and arrays are all built by
`Exp.mk` with a `Ctor`. This is a mix: `law` and `occs` are optional proofs and the other fields
are data. -/
structure Ctor (ps : List Ty) (t : Ty) where
  /-- the constructor's name, for messages -/
  name : String
  /-- how the constructor places its arguments in the value -/
  kind : CtorKind
  /-- builds the value from the arguments -/
  build : Env ps → t.carrier
  /-- the certificate that `build` agrees with the layout -/
  law : Option (PLift (Flat.CtorLaw ps t kind build)) := none
  /-- an optional certificate that the built value hands back its arguments, which means that the
  occupancies of its components are those of its arguments, in order. The pair and tuple
  constructors that `mp def` uses for hand-backs carry it, and the hand-back condition requires
  it of the last constructor of a `&mut` slice borrow's body. -/
  occs : Option (PLift (∀ env, Data.occs (build env) = env.occs)) := none

/-- One step of an exhaustive match on `t`. Either the value is the variant with payload `p`, or
it is one of the other variants, given as a value of `q`. For the last two variants of an enum,
`q` is the last payload, and otherwise it is a smaller sum such as `Result`. A split has an
optional certificate that it agrees with the layout. This is a mix: `law` is an optional proof
and the other fields are data. -/
structure Split (t p q : Ty) where
  /-- the variant's name, for messages -/
  name : String
  /-- the variant tested -/
  tag : Nat
  /-- the payload of the variant tested, or the value as one of the other variants -/
  split : t.carrier → p.carrier ⊕ q.carrier
  /-- the certificate that `split` agrees with the layout -/
  law : Option (PLift (Flat.SplitLaw t p q tag split)) := none

/-- A place is a variable, a field `p.f`, an element `p[i]`, a `Slots` cell `s[i]`, which is also
element `i` of a slice view, a slice `p[lo..lo+len]`, or the two elements `p[i], p[j]` borrowed
together. `rangeS` and `pair2S` are a sub-slice and a pair of elements of a view variable. A
reference binder is a variable whose value is the referenced value. Each partial selector carries
an `Inhabited` instance, so its meaning is total and returns `default` when its obligation
fails. -/
inductive Place (varTypes : List Ty) : Ty → Type 1 where
  | var {t : Ty} : Mem t varTypes → Place varTypes t
  | field {s t : Ty} : Place varTypes s → Lens s t → Place varTypes t
  /-- `p[i]`, with the obligation `i < n` -/
  | index {t : Ty} {n : Nat} [dflt : Inhabited t.carrier] : Place varTypes (.arr t n) → Atom varTypes .usize → Place varTypes t
  /-- the content of the `Slots` cell `s[i]`, with the obligation that `i < n` and the cell is
  full -/
  | slot {t : Ty} {n : Nat} [dflt : Inhabited t.carrier] : Place varTypes (.slots t n) → Atom varTypes .usize →
      Place varTypes t
  /-- the slice `p[lo..lo+len]`, with the obligation `lo + len ≤ n`; it is a view of `len`
  elements, which is only borrowed or passed by reference, and its elements are its full cells -/
  | range {t : Ty} {n : Nat} : Place varTypes (.arr t n) → Atom varTypes .usize → Atom varTypes .usize →
      Place varTypes (.view t n)
  /-- the elements `p[i]` and `p[j]` together, with the obligation that `i < n`, `j < n` and
  `i ≠ j` -/
  | pair2 {t : Ty} {n : Nat} [dflt : Inhabited t.carrier] : Place varTypes (.arr t n) → Atom varTypes .usize →
      Atom varTypes .usize → Place varTypes (.pair t t)
  /-- the sub-slice `s[lo..lo+len]` of a slice view or `Slots` variable `s`, a view of `len`
  elements whose cell `k` is `s`'s cell `lo + k`. Its obligation is `lo + len ≤ n` with the cells
  below `lo + len` full, and since a view's full cells are its first `s.len`, this means
  `lo + len ≤ s.len`. -/
  | rangeS {t : Ty} {n : Nat} : Mem (.slots t n) varTypes → Atom varTypes .usize → Atom varTypes .usize →
      Place varTypes (.view t n)
  /-- the cells `s[i]` and `s[j]` of a slice view or `Slots` variable together, with the
  obligation that both are full and `i ≠ j` -/
  | pair2S {t : Ty} {n : Nat} [dflt : Inhabited t.carrier] : Mem (.slots t n) varTypes → Atom varTypes .usize →
      Atom varTypes .usize → Place varTypes (.pair t t)

/-- Whether a place's obligations can be decided at run time. This holds for every selector but a
`Slots` cell, whose occupancy has no run-time representation, and the checked form
`Guard.valid` exists only for such places. -/
def Place.checkable {varTypes : List Ty} : {t : Ty} → Place varTypes t → Bool
  | _, .var _ => true
  | _, .field p _ => p.checkable
  | _, .index (dflt := _) p _ => p.checkable
  | _, .slot (dflt := _) _ _ => false
  | _, .range p _ _ => p.checkable
  | _, .pair2 (dflt := _) p _ _ => p.checkable
  | _, .rangeS _ _ _ => false
  | _, .pair2S (dflt := _) _ _ _ => false

/-- Call arguments with modes. `RArgs varTypes ps os` has one argument per parameter in `params`,
and `os` lists the types of the `mut` parameters, whose updated values the callee returns in order.
-/
inductive RArgs (varTypes : List Ty) : List Ty → List Ty → Type 1 where
  | nil : RArgs varTypes [] []
  /-- an owned argument, moved when its type is linear and copied otherwise -/
  | own {t : Ty} {ps os : List Ty} : Atom varTypes t → RArgs varTypes ps os → RArgs varTypes (t :: ps) os
  /-- `&p` -/
  | shr {t : Ty} {ps os : List Ty} : Place varTypes t → RArgs varTypes ps os → RArgs varTypes (t :: ps) os
  /-- `&mut p` -/
  | mut {t : Ty} {ps os : List Ty} : Place varTypes t → RArgs varTypes ps os → RArgs varTypes (t :: ps) (t :: os)

/-- The run-time conditions that the checked forms test. There is no guard on a `Slots` cell,
because its occupancy cannot be observed at run time. -/
inductive Guard (varTypes : List Ty) : Type 1 where
  /-- the obligations of a checkable place hold, so its indices are in range and distinct -/
  | valid {t : Ty} (p : Place varTypes t) (h : p.checkable = true) : Guard varTypes

/-- A source of bytes for an input buffer, either constant bytes or the shared slice
`a[lo..lo+len]` of a byte array, with the obligation `lo + len ≤ n`. The slice is passed as a
pointer and a length. -/
inductive Buf (varTypes : List Ty) : Type 1 where
  | const (bs : List UInt8)
  | slice {n : Nat} (a : Place varTypes (.arr .u8 n)) (lo len : Atom varTypes .usize)

/-- Extern arguments, matched to a parameter list. -/
inductive EArgs (varTypes : List Ty) : List ExtParam → Type 1 where
  | nil : EArgs varTypes []
  | word {ps : List ExtParam} : Atom varTypes .u64 → EArgs varTypes ps → EArgs varTypes (.word :: ps)
  | bufIn {ps : List ExtParam} : Buf varTypes → EArgs varTypes ps → EArgs varTypes (.bufIn :: ps)
  | bufOut {ps : List ExtParam} {cap : Nat} : EArgs varTypes ps → EArgs varTypes (.bufOut cap :: ps)
  /-- the mutable slice `a[lo..lo+cap]` of a byte array, with the obligation `lo + cap ≤ n` -/
  | sliceOut {ps : List ExtParam} {n : Nat} (a : Place varTypes (.arr .u8 n)) (lo cap : Atom varTypes .usize) :
      EArgs varTypes ps → EArgs varTypes (.sliceOut :: ps)
  /-- the `U64` place `p` that receives the call's second result word -/
  | wordOut {ps : List ExtParam} (p : Place varTypes .u64) : EArgs varTypes ps → EArgs varTypes (.wordOut :: ps)

/-- The arguments contain no mutable slice, as for a plain `Exp.ext` call. -/
def EArgs.noOut {varTypes : List Ty} : {ps : List ExtParam} → EArgs varTypes ps → Bool
  | _, .nil => true
  | _, .word _ as => as.noOut
  | _, .bufIn _ as => as.noOut
  | _, .bufOut as => as.noOut
  | _, .sliceOut _ _ _ _ => false
  | _, .wordOut _ _ => false

/-- The loop-carried variables of `Exp.loop` are the outer binders, of types `ts` in order, that
a loop body may write, each as a whole variable. In the value semantics the body hands back their
updated values with the accumulator, so they pass through the iterations, while the machine
updates them in place. -/
inductive Carry (varTypes : List Ty) : List Ty → Type 1 where
  | nil : Carry varTypes []
  | cons {t : Ty} {ts : List Ty} : Mem t varTypes → Carry varTypes ts → Carry varTypes (t :: ts)

/-- The de Bruijn indices of the carried variables, in order. -/
def Carry.idxs {varTypes : List Ty} : {ts : List Ty} → Carry varTypes ts → List Nat
  | _, .nil => []
  | _, .cons m cs => m.idx :: cs.idxs

/-- The carried variables are pairwise distinct. -/
def Carry.distinct {varTypes : List Ty} : {ts : List Ty} → Carry varTypes ts → Bool
  | _, .nil => true
  | _, .cons m cs => !cs.idxs.contains m.idx && cs.distinct

/-! ## Callee signatures -/

/-- The signature of a function that a term may call by name, which is its parameter types, its
result type and its precondition `req`, which every caller must establish. This is a mix: `params`
and `ret` are data and `req` is a proposition. -/
structure FSig where
  /-- the parameter types, index 0 first -/
  params : List Ty
  /-- the result type -/
  ret : Ty
  /-- the precondition on the arguments -/
  req : Env params → Prop

/-- `FMem s fnSigs` names one member of the signature list `fnSigs` whose signature is `s`. -/
inductive FMem : FSig → List FSig → Type 1 where
  | here {s : FSig} {fnSigs : List FSig} : FMem s (s :: fnSigs)
  | there {s s' : FSig} {fnSigs : List FSig} : FMem s fnSigs → FMem s (s' :: fnSigs)

/-- The position of a member, counted from the head of the list. -/
def FMem.idx {s : FSig} : {fnSigs : List FSig} → FMem s fnSigs → Nat
  | _, .here => 0
  | _, .there m => m.idx + 1

/-- A renaming that sends each member of `fnSigs` to a member of `fnSigs'` with the same signature.
-/
inductive FRen : List FSig → List FSig → Type 1 where
  | nil {fnSigs' : List FSig} : FRen [] fnSigs'
  | cons {s : FSig} {fnSigs fnSigs' : List FSig} : FMem s fnSigs' → FRen fnSigs fnSigs' → FRen (s :: fnSigs) fnSigs'

/-- The image of a member under a renaming. -/
def FRen.get : {s : FSig} → {fnSigs fnSigs' : List FSig} → FRen fnSigs fnSigs' → FMem s fnSigs → FMem s fnSigs'
  | _, _, _, .cons m _, .here => m
  | _, _, _, .cons _ ρ, .there k => ρ.get k

/-- A renaming into a list extended at its head. -/
def FRen.weaken {s' : FSig} : {fnSigs fnSigs' : List FSig} → FRen fnSigs fnSigs' → FRen fnSigs (s' :: fnSigs')
  | _, _, .nil => .nil
  | _, _, .cons m ρ => .cons (.there m) ρ.weaken

/-- A function environment gives each member of `fnSigs` a meaning, which maps the arguments and the
world to the result and the new world. -/
inductive FEnv : List FSig → Type 1 where
  | nil : FEnv []
  | cons {s : FSig} {fnSigs : List FSig} : (Env s.params → World → s.ret.carrier × World) → FEnv fnSigs →
      FEnv (s :: fnSigs)

/-- The meaning of one member. -/
def FEnv.get : {s : FSig} → {fnSigs : List FSig} → FEnv fnSigs → FMem s fnSigs → Env s.params → World →
    s.ret.carrier × World
  | _, _, .cons f _, .here => f
  | _, _, .cons _ S, .there m => S.get m

/-- The environment of `fnSigs` read through a renaming into `fnSigs'`. -/
def FEnv.pull {fnSigs' : List FSig} (calleeSems : FEnv fnSigs') : {fnSigs : List FSig} → FRen fnSigs fnSigs' → FEnv fnSigs
  | _, .nil => .nil
  | _, .cons m ρ => .cons (calleeSems.get m) (calleeSems.pull ρ)

@[simp] theorem FEnv.pull_get {fnSigs fnSigs' : List FSig} (calleeSems : FEnv fnSigs') (fnRen : FRen fnSigs fnSigs') {s : FSig}
    (m : FMem s fnSigs) : (calleeSems.pull fnRen).get m = calleeSems.get (fnRen.get m) := by
  induction m with
  | here => cases fnRen; rfl
  | there k ih => cases fnRen; exact ih _

@[simp] theorem FEnv.pull_weaken {s' : FSig} {fnSigs fnSigs' : List FSig}
    (f : Env s'.params → World → s'.ret.carrier × World) (calleeSems : FEnv fnSigs') (fnRen : FRen fnSigs fnSigs') :
    (FEnv.cons f calleeSems).pull fnRen.weaken = calleeSems.pull fnRen := by
  induction fnRen with
  | nil => rfl
  | cons m fnRen ih => simp only [FRen.weaken, FEnv.pull, FEnv.get, ih]

/-- The charge for one call of a function with parameter types `ps`. This is data: `ceil` bounds
every call, and `atArgs` bounds a call at its arguments, so a call is charged the smaller of the two
and the static cost, which cannot see the arguments, charges `ceil`. -/
structure CallCost (ps : List Ty) where
  /-- the bound of one call at every argument -/
  ceil : Nat
  /-- the bound of one call at the arguments given -/
  atArgs : Env ps → Nat

/-- The charge `c` at every argument. -/
def CallCost.const {ps : List Ty} (c : Nat) : CallCost ps := ⟨c, fun _ => c⟩

/-- A cost environment gives each member of `fnSigs` the charge for one call of it, which a caller
is charged in place of the callee's body. -/
inductive CostEnv : List FSig → Type 1 where
  | nil : CostEnv []
  | cons {s : FSig} {fnSigs : List FSig} : CallCost s.params → CostEnv fnSigs → CostEnv (s :: fnSigs)

/-- A cost environment whose first member is charged `c` at every argument. -/
abbrev CostEnv.consts {s : FSig} {fnSigs : List FSig} (c : Nat) (C : CostEnv fnSigs) : CostEnv (s :: fnSigs) :=
  .cons (.const c) C

/-- The charge of one member. -/
def CostEnv.get : {s : FSig} → {fnSigs : List FSig} → CostEnv fnSigs → FMem s fnSigs → CallCost s.params
  | _, _, .cons c _, .here => c
  | _, _, .cons _ C, .there m => C.get m

/-- The cost environment of `fnSigs` read through a renaming into `fnSigs'`. -/
def CostEnv.pull {fnSigs' : List FSig} (calleeCosts : CostEnv fnSigs') : {fnSigs : List FSig} → FRen fnSigs fnSigs' → CostEnv fnSigs
  | _, .nil => .nil
  | _, .cons m ρ => .cons (calleeCosts.get m) (calleeCosts.pull ρ)

/-! ## Terms -/

/-- Core terms in A-normal form. -/
inductive Exp (fnSigs : List FSig) : List Ty → Ty → Type 1 where
  /-- return an atom -/
  | atom {varTypes : List Ty} {t : Ty} : Atom varTypes t → Exp fnSigs varTypes t
  /-- `let x := e₁; e₂`, where `x` is index 0 in `e₂` -/
  | let_ {varTypes : List Ty} {s t : Ty} : Exp fnSigs varTypes s → Exp fnSigs (s :: varTypes) t → Exp fnSigs varTypes t
  /-- `if c then e₁ else e₂` -/
  | ite {varTypes : List Ty} {t : Ty} : Atom varTypes .bool → Exp fnSigs varTypes t → Exp fnSigs varTypes t → Exp fnSigs varTypes t
  /-- primitive application -/
  | prim {varTypes ps : List Ty} {r : Ty} : Prim ps r → Args varTypes ps → Exp fnSigs varTypes r
  /-- a call of a previously defined function, whose body is a closed subterm over its
  parameters `params`, so there is no recursion -/
  | callB {varTypes ps : List Ty} {r : Ty} (name : String) : Exp fnSigs ps r → Args varTypes ps → Exp fnSigs varTypes r
  /-- a call of the member `m` of the callee signatures, whose precondition is `req` -/
  | call {varTypes ps : List Ty} {r : Ty} {req : Env ps → Prop} (m : FMem ⟨ps, r, req⟩ fnSigs) :
      Args varTypes ps → Exp fnSigs varTypes r
  /-- `ok a : Result ε α` -/
  | ok {varTypes : List Ty} {ε α : Ty} : Atom varTypes α → Exp fnSigs varTypes (.result ε α)
  /-- `err e : Result ε α` -/
  | err {varTypes : List Ty} {ε α : Ty} : Atom varTypes ε → Exp fnSigs varTypes (.result ε α)
  /-- `match r with | err e => onErr | ok a => onOk`, where the payload is index 0 in each arm -/
  | match_ {varTypes : List Ty} {ε α t : Ty} : Atom varTypes (.result ε α) → Exp fnSigs (ε :: varTypes) t →
      Exp fnSigs (α :: varTypes) t → Exp fnSigs varTypes t
  /-- an extern call -/
  | ext {varTypes : List Ty} (sig : ExtSig) : EArgs varTypes sig.params → Exp fnSigs varTypes .u64
  /-- `let x := sig(args); k` for an extern that writes into mutable byte slices. The bytes the
  oracle supplies are written into the slices, and `x` is the raw result word, which for `read`
  is the count. -/
  | extMut {varTypes : List Ty} {u : Ty} (sig : ExtSig) : EArgs varTypes sig.params → Exp fnSigs (.u64 :: varTypes) u →
      Exp fnSigs varTypes u
  /-- builds a struct, an enum variant or an array from atoms -/
  | mk {varTypes ps : List Ty} {t : Ty} : Ctor ps t → Args varTypes ps → Exp fnSigs varTypes t
  /-- copies the value of a place -/
  | read {varTypes : List Ty} {t : Ty} : Place varTypes t → Exp fnSigs varTypes t
  /-- `p := a; k` -/
  | assign {varTypes : List Ty} {t u : Ty} : Place varTypes t → Atom varTypes t → Exp fnSigs varTypes u → Exp fnSigs varTypes u
  /-- `match s with | P x => onP | rest y => onQ`, one step of an exhaustive match, where the
  payload is index 0 in each arm -/
  | case {varTypes : List Ty} {t p q u : Ty} : Atom varTypes t → Split t p q → Exp fnSigs (p :: varTypes) u →
      Exp fnSigs (q :: varTypes) u → Exp fnSigs varTypes u
  /-- `s.put i a; k`, which fills the empty cell `i`, with the obligation that `i < n` and the
  cell is empty -/
  | put {varTypes : List Ty} {t : Ty} {n : Nat} {u : Ty} : Place varTypes (.slots t n) → Atom varTypes .usize →
      Atom varTypes t → Exp fnSigs varTypes u → Exp fnSigs varTypes u
  /-- `let x := s.take i; k`, which empties the full cell `i` and owns its value, with the
  obligation that `i < n` and the cell is full -/
  | take {varTypes : List Ty} {t : Ty} {n : Nat} {u : Ty} [dflt : Inhabited t.carrier] :
      Place varTypes (.slots t n) → Atom varTypes .usize → Exp fnSigs (t :: varTypes) u → Exp fnSigs varTypes u
  /-- `let x := { let r = &p; body }; k` -/
  | borrowShr {varTypes : List Ty} {t u v : Ty} : Place varTypes t → Exp fnSigs (t :: varTypes) u → Exp fnSigs (u :: varTypes) v → Exp fnSigs varTypes v
  /-- `let x := { let r = &mut p; body }; k`, where `body` returns its result and the final value
  of `*r`, which is written back to `p` -/
  | borrowMut {varTypes : List Ty} {t u v : Ty} : Place varTypes t → Exp fnSigs (t :: varTypes) (.pair u t) →
      Exp fnSigs (u :: varTypes) v → Exp fnSigs varTypes v
  /-- `let x := { let (r, s) = &mut p; body }; k` for a place `p` of pair type, such as the two
  elements `a[i], a[j]` of an array, which binds the pair's two components as two references.
  In `body`, `s` is index 0 and `r` index 1, and `body` returns its result with the final values of
  `r` and `s`, which are written back to `p`. -/
  | borrowMut2 {varTypes : List Ty} {t u v : Ty} : Place varTypes (.pair t t) →
      Exp fnSigs (t :: t :: varTypes) (.pair u (.pair t t)) → Exp fnSigs (u :: varTypes) v →
      Exp fnSigs varTypes v
  /-- `let x := f(args); k` with reference arguments and the callee's `requires`, where the
  callee returns its result and the updated values of its `mut` parameters -/
  | callRefB {varTypes ps os : List Ty} {r u : Ty} (name : String) (req : Env ps → Prop) :
      Exp fnSigs ps (.pair r (.tup os)) → RArgs varTypes ps os → Exp fnSigs (r :: varTypes) u → Exp fnSigs varTypes u
  /-- `let x := f(args); k` with reference arguments, where `f` is the member `m` of the callee
  signatures, which returns its result and the updated values of its `mut` parameters -/
  | callRef {varTypes ps os : List Ty} {r u : Ty} {req : Env ps → Prop}
      (m : FMem ⟨ps, .pair r (.tup os), req⟩ fnSigs) : RArgs varTypes ps os → Exp fnSigs (r :: varTypes) u → Exp fnSigs varTypes u
  /-- the checked test of an obligation, which is `ok ()` when it holds and `err ()` otherwise -/
  | guard {varTypes : List Ty} : Guard varTypes → Exp fnSigs varTypes (.result .unit .unit)
  /-- `let x := (for i in 0...<n do (if !c then break); acc := body); k`, which may write the
  loop-carried variables `cs`. In `c` and `body`, index 0 is the counter `i : usize` and index 1
  is `acc`. The body may assign the carried variables and hands back the new accumulator with
  their values, which they hold in the next iteration and, after the loop, in `k`, where index 0
  is the final accumulator. The condition writes nothing. -/
  | loop {varTypes ts : List Ty} {s u : Ty} (n : Nat) (cs : Carry varTypes ts) : Atom varTypes s →
      Exp fnSigs (.usize :: s :: varTypes) .bool → Exp fnSigs (.usize :: s :: varTypes) (.pair s (.tup ts)) →
      Exp fnSigs (s :: varTypes) u → Exp fnSigs varTypes u

/-- A function, with its name, parameter types `params`, result type `ret` and body. `params` is the
body's context, so `ps[0]` is de Bruijn index 0, and call arguments are given in the same order.
`mp def` binds the last source parameter at index 0, so `clampAdd x y` has `ps = [y, x]`. This is a
mix: `requires` is a proposition and the other fields are data. -/
structure Fn (fnSigs : List FSig) (ps : List Ty) (r : Ty) where
  /-- the function's name, which is its symbol -/
  name : String
  /-- the body, whose context is the parameters -/
  body : Exp fnSigs ps r
  /-- the precondition that callers must establish, under which the obligations of `f.body` are
  proved once -/
  requires : Env ps → Prop := fun _ => True

/-- A call to `f` with argument atoms. -/
abbrev Fn.call {fnSigs : List FSig} {varTypes ps : List Ty} {r : Ty} (f : Fn fnSigs ps r) (args : Args varTypes ps) : Exp fnSigs varTypes r :=
  .callB f.name f.body args

/-- A function with reference parameters `params`, of which those passed `&mut` have the types `os`.
The body returns the result together with the final values of the `mut` parameters, which the
caller writes back. This is a mix: `requires` is a proposition and the other fields are data. -/
structure FnRef (fnSigs : List FSig) (ps os : List Ty) (r : Ty) where
  /-- the function's name, which is its symbol -/
  name : String
  /-- the body, which returns the result paired with the final values of the `mut` parameters -/
  body : Exp fnSigs ps (.pair r (.tup os))
  /-- the precondition that callers must establish -/
  requires : Env ps → Prop := fun _ => True

/-- A library over imports `importSigs` lists function bodies in definition order. Each body is
typed against its own callee list `bodySigs` and placed by a renaming into the functions before it,
so a function's term does not change when it is linked into a larger library. `name` is its symbol.
-/
inductive FLib (importSigs : List FSig) : List FSig → Type 1 where
  | nil : FLib importSigs importSigs
  | cons {fnSigs bodySigs : List FSig} (L : FLib importSigs fnSigs) (name : String) (s : FSig) (fnRen : FRen bodySigs fnSigs)
      (body : Exp bodySigs s.params s.ret) : FLib importSigs (s :: fnSigs)

/-- Linking places `B`, built over the whole of `A`, on top of `A`. -/
def FLib.append {fnSigs₀ fnSigs₁ : List FSig} (A : FLib fnSigs₀ fnSigs₁) : {fnSigs₂ : List FSig} → FLib fnSigs₁ fnSigs₂ →
    FLib fnSigs₀ fnSigs₂
  | _, .nil => A
  | _, .cons B n s ρ b => .cons (A.append B) n s ρ b

end Millipede
