module

public import Millipede.Compile.Abi
public import Millipede.Compile.Driver
public import Millipede.Core.Decl
meta import Millipede.Compile.Abi

/-!
# Cases of the calling-convention conformance test

The Core modules that `scripts/test-abi.sh` compiles with `Driver.compileUnit` and links with
gcc-compiled C from `scripts/abi/harness.c`. Each case is one module, so a module the compiler
refuses costs only its own case, and the script reports the refusal with the compiler's message.

The cases come in two directions. In the first, C calls a Millipede function `mp_*` with known
arguments and checks its result and the memory it writes. In the second, a Millipede function
`mp_x_*` or `mp_y_*` calls a C function, and the C function checks the arguments it receives
and returns a known value, which the Millipede function passes back to C. An `mp_x_*` function
calls C through `Callee.externC`. An `mp_y_*` function calls an import `cimp_*` through
`Callee.fn`, and the harness defines that symbol in C. Because a call of an import compiles
exactly as a call within the module, these cases test the caller's side of the shapes they pass
and receive, which `Callee.externC` does not all accept.

Most functions fold their words into one result with `h := h *% 31 +% w`, starting from 7, so a
swapped or lost word changes the result. The harness computes the same fold in C.
-/

@[expose] public section

namespace Millipede.Tests.Abi

open Millipede.Core

/-- A word literal. -/
def word (value : Nat) : Atom := .lit .u64 value

/-- A byte literal. -/
def byte (value : Nat) : Atom := .lit .u8 value

/-- A size literal. -/
def size (value : Nat) : Atom := .lit .usize value

/-- The structure of two bytes, one word wide. -/
def twoBytes : Ty := .struct (TyList.ofList [.u8, .u8]) false

/-- The structure of a word and a byte, two words wide. -/
def wordByte : Ty := .struct (TyList.ofList [.u64, .u8]) false

/-- The structure of three words, which returns through the hidden result pointer. -/
def triple : Ty := .struct (TyList.ofList [.u64, .u64, .u64]) false

/-- An enum whose constructor 0 holds a word and constructor 1 a byte, two words wide. -/
def wordOrByte : Ty := .enum (TyList.ofList [.u64, .u8]) false

/-- The fold continues from depth `depth`, which counts the variables bound since the fold
started, the running value `h` at index 0. Each item is a variable of the context the fold
started in, with its scalar type, and a byte, `Bool` or size is first converted to a word. `finish`
gets the depth at the end, with the folded word at index 0. -/
def foldFrom (finish : Nat → Exp) : Nat → List (Scalar × Nat) → Exp
  | depth, [] => finish depth
  | depth, (.u64, idx) :: rest =>
    .letIn .u64 (.bin .mulW .u64 (.var 0) (word 31)) <|
    .letIn .u64 (.bin .addW .u64 (.var 0) (.var (idx + depth + 1))) <|
    foldFrom finish (depth + 2) rest
  | depth, (scalar, idx) :: rest =>
    -- the converted word is at 0 and `h` at 1
    .letIn .u64 (.un .toU64 scalar (.var (idx + depth))) <|
    .letIn .u64 (.bin .mulW .u64 (.var 1) (word 31)) <|
    .letIn .u64 (.bin .addW .u64 (.var 0) (.var 1)) <|
    foldFrom finish (depth + 3) rest

/-- Fold the given variables into one word and continue with `finish`. -/
def foldThen (items : List (Scalar × Nat)) (finish : Nat → Exp) : Exp :=
  .letIn .u64 (.atom (word 7)) (foldFrom finish 1 items)

/-- Fold the given variables into one word, which is the term's value. -/
def fold (items : List (Scalar × Nat)) : Exp :=
  foldThen items fun _ => .atom (.var 0)

/-- The parameters of a function with these scalar types, as items of a fold over the body's
starting context, first parameter first. -/
def params (tys : List Scalar) : List (Scalar × Nat) :=
  tys.zipIdx.map fun (ty, i) => (ty, tys.length - 1 - i)

/-- A module of one function. -/
def single (fn : Fn) (imports : List (String × Sig) := []) : Module :=
  { name := fn.name, fns := [fn], imports }

/-- The declarations a case is compiled against: one for each `cimp_*` function it imports, which
the harness defines in C and which declares no cost and stack, so it is unbounded, and one for each
C function it calls with `Callee.externC`, which declares a cost of 64 instructions and 32 bytes of
stack, as an `mp extern c` with `stack 32 cost 64` does. -/
def cDecls (module : Module) : List Decl :=
  (module.imports.map fun (name, sig) =>
    { name, sig, cost := { const := 0, terms := [] }, stack := 0, bounded := false }) ++
  (module.fns.flatMap fun fn => Lower.externSites fn.body).eraseDups.map fun (sym, sig) =>
    Driver.cDecl sym sig (some 64) (some 32)

/-! ## C calls Millipede -/

/-- `mp_args{n}` takes `n` words and returns their fold; beyond six they go on the stack. -/
def argsFn (n : Nat) : Fn where
  name := s!"mp_args{n}"
  sig := ⟨List.replicate n .u64, .u64⟩
  body := fold (params (List.replicate n .u64))

/-- The scalar types of `mp_mixed`, whose last two parameters go on the stack. -/
def mixedTys : List Scalar := [.u8, .bool, .u64, .usize, .u8, .bool, .u8, .u64]

/-- `mp_mixed` takes bytes, `Bool`s, words and a size and returns their fold. -/
def mixedFn : Fn where
  name := "mp_mixed"
  sig := ⟨mixedTys.map .scalar, .u64⟩
  body := fold (params mixedTys)

/-- `mp_unit_param(a, (), b)` returns the fold of `a` and `b`, and its `Unit` takes no word. -/
def unitParamFn : Fn where
  name := "mp_unit_param"
  sig := ⟨[.u64, .unit, .u64], .u64⟩
  body := fold [(.u64, 2), (.u64, 0)]

/-- `mp_ret_u8(a)` returns the low byte of `a`. -/
def retU8Fn : Fn where
  name := "mp_ret_u8"
  sig := ⟨[.u64], .u8⟩
  body := .un .toU8W .u64 (.var 0)

/-- `mp_i64_ops(a, b)` returns `a / b * 1000 + a % b` on `Int64`s, so a division, remainder or
multiplication that reads the words as unsigned gives a different result. -/
def i64OpsFn : Fn where
  name := "mp_i64_ops"
  sig := ⟨[.i64, .i64], .i64⟩
  body :=
    .letIn .i64 (.bin .div .i64 (.var 1) (.var 0)) <|
    .letIn .i64 (.bin .mod .i64 (.var 2) (.var 1)) <|
    .letIn .i64 (.bin .mul .i64 (.var 1) (.lit .i64 1000)) <|
    .bin .add .i64 (.var 0) (.var 1)

/-- `mp_i64_lt(a, b)` returns `a < b` on `Int64`s. -/
def i64LtFn : Fn where
  name := "mp_i64_lt"
  sig := ⟨[.i64, .i64], .bool⟩
  body := .bin .lt .i64 (.var 1) (.var 0)

/-- `mp_i64_sar(a)` returns `a >>> 3` on an `Int64`, which shifts in copies of the sign bit. -/
def i64SarFn : Fn where
  name := "mp_i64_sar"
  sig := ⟨[.i64], .i64⟩
  body := .bin .shr .i64 (.var 0) (.lit .i64 3)

/-- `mp_i32_ops(a, b)` returns `a / b * 100 + a % b` on `Int32`s, a C `int`, whose words have
undefined bits above 32, so an operation on a word that is not sign-extended from them gives a
different result. -/
def i32OpsFn : Fn where
  name := "mp_i32_ops"
  sig := ⟨[.i32, .i32], .i32⟩
  body :=
    .letIn .i32 (.bin .div .i32 (.var 1) (.var 0)) <|
    .letIn .i32 (.bin .mod .i32 (.var 2) (.var 1)) <|
    .letIn .i32 (.bin .mul .i32 (.var 1) (.lit .i32 100)) <|
    .bin .add .i32 (.var 0) (.var 1)

/-- `mp_i32_wide(a)` returns an `Int32` widened to an `Int64`. -/
def i32WideFn : Fn where
  name := "mp_i32_wide"
  sig := ⟨[.i32], .i64⟩
  body := .un (.conv .i64) .i32 (.var 0)

/-- `mp_i32_lt(a, b)` returns `a < b` on `Int32`s. -/
def i32LtFn : Fn where
  name := "mp_i32_lt"
  sig := ⟨[.i32, .i32], .bool⟩
  body := .bin .lt .i32 (.var 1) (.var 0)

/-- `mp_u32_wrap(a, b)` returns `a +% b` on `UInt32`s, which wraps at `2^32`. -/
def u32WrapFn : Fn where
  name := "mp_u32_wrap"
  sig := ⟨[.u32, .u32], .u32⟩
  body := .bin .addW .u32 (.var 1) (.var 0)

/-- `mp_u32_wide(a)` returns a `UInt32` widened to a word. -/
def u32WideFn : Fn where
  name := "mp_u32_wide"
  sig := ⟨[.u32], .u64⟩
  body := .un (.conv .u64) .u32 (.var 0)

/-- `mp_ret_bool(a, b)` returns `a < b`. -/
def retBoolFn : Fn where
  name := "mp_ret_bool"
  sig := ⟨[.u64, .u64], .bool⟩
  body := .bin .lt .u64 (.var 1) (.var 0)

/-- `mp_ret_pair(a, b)` returns `(a *% 3, b +% 1)` in two words. -/
def retPairFn : Fn where
  name := "mp_ret_pair"
  sig := ⟨[.u64, .u64], .pair .u64 .u64⟩
  body :=
    .letIn .u64 (.bin .mulW .u64 (.var 1) (word 3)) <|
    .letIn .u64 (.bin .addW .u64 (.var 1) (word 1)) <|
    .mk (.pair .u64 .u64) [.var 1, .var 0]

/-- `mp_mul_wide(a, b)` returns the whole product of `a` and `b` as its low and high words,
`(a *% b, mulHi a b)`, in two words. -/
def mulWideFn : Fn where
  name := "mp_mul_wide"
  sig := ⟨[.u64, .u64], .pair .u64 .u64⟩
  body :=
    .letIn .u64 (.bin .mulW .u64 (.var 1) (.var 0)) <|
    .letIn .u64 (.bin .mulHi .u64 (.var 2) (.var 1)) <|
    .mk (.pair .u64 .u64) [.var 1, .var 0]

/-- `mp_mul_hi_keep(a, b, c)` returns `mulHi a b +% c`, so the third argument, which arrives in
`rdx` on x86-64, lives across the high word of the product. -/
def mulHiKeepFn : Fn where
  name := "mp_mul_hi_keep"
  sig := ⟨[.u64, .u64, .u64], .u64⟩
  body := .letIn .u64 (.bin .mulHi .u64 (.var 2) (.var 1)) (.bin .addW .u64 (.var 0) (.var 1))

/-- `mp_ret_small(a, b)` returns the two bytes `(b, a)` in one word. -/
def retSmallFn : Fn where
  name := "mp_ret_small"
  sig := ⟨[.u8, .u8], twoBytes⟩
  body := .mk twoBytes [.var 0, .var 1]

/-- `mp_ret_wide(a, b)` returns the word and the byte `(a, b)` in two words. -/
def retWideFn : Fn where
  name := "mp_ret_wide"
  sig := ⟨[.u64, .u8], wordByte⟩
  body := .mk wordByte [.var 1, .var 0]

/-- `mp_ret_enum(a, b, which)` returns constructor 0 with `a` when `which` holds, and constructor
1 with `b` otherwise, in two words. -/
def retEnumFn : Fn where
  name := "mp_ret_enum"
  sig := ⟨[.u64, .u8, .bool], wordOrByte⟩
  body := .ite (.var 0) (.ctor wordOrByte 0 (.var 2)) (.ctor wordOrByte 1 (.var 1))

/-- `mp_ret_triple(a, b, c)` returns `(c, a, b)` through the hidden result pointer. -/
def retTripleFn : Fn where
  name := "mp_ret_triple"
  sig := ⟨[.u64, .u64, .u64], triple⟩
  body := .mk triple [.var 0, .var 2, .var 1]

/-- `mp_ret_hidden8(a1, …, a8)` returns `(fold, a6, a8)` through the hidden result pointer, so
the pointer takes the first register and three words go on the stack. -/
def retHidden8Fn : Fn where
  name := "mp_ret_hidden8"
  sig := ⟨List.replicate 8 .u64, triple⟩
  body := foldThen (params (List.replicate 8 .u64)) fun depth =>
    .mk triple [.var 0, .var (2 + depth), .var depth]

/-- `mp_ret_arr(a)` returns the array `[a, a +% 1, a +% 2, a +% 3]` through the hidden result
pointer. -/
def retArrFn : Fn where
  name := "mp_ret_arr"
  sig := ⟨[.u64], .arr .u64 4⟩
  body :=
    .letIn .u64 (.bin .addW .u64 (.var 0) (word 1)) <|
    .letIn .u64 (.bin .addW .u64 (.var 1) (word 2)) <|
    .letIn .u64 (.bin .addW .u64 (.var 2) (word 3)) <|
    .mk (.arr .u64 4) [.var 3, .var 2, .var 1, .var 0]

/-- `mp_param_small(s, x)` takes two bytes by value in one word and returns the fold of `s.0`,
`s.1` and `x`. -/
def paramSmallFn : Fn where
  name := "mp_param_small"
  sig := ⟨[twoBytes, .u64], .u64⟩
  body :=
    .letIn .u8 (.read (.field (.var 1) 0)) <|
    .letIn .u8 (.read (.field (.var 2) 1)) <|
    -- `s.1` is at 0, `s.0` at 1, `x` at 2
    fold [(.u8, 1), (.u8, 0), (.u64, 2)]

/-- `mp_ref_add(p, d)` adds `d` to the word `p` points at. -/
def refAddFn : Fn where
  name := "mp_ref_add"
  sig := ⟨[.ref true .u64, .u64], .unit⟩
  body :=
    .letIn .u64 (.read (.deref (.var 1))) <|
    .letIn .u64 (.bin .addW .u64 (.var 0) (.var 1)) <|
    .assign (.deref (.var 3)) (.atom (.var 0))

/-- `mp_ref_read(p)` returns the word `p` points at. -/
def refReadFn : Fn where
  name := "mp_ref_read"
  sig := ⟨[.ref false .u64], .u64⟩
  body := .read (.deref (.var 0))

/-- `mp_ref_u8(p)` adds `0x11` to the byte `p` points at, and must leave its neighbours. -/
def refU8Fn : Fn where
  name := "mp_ref_u8"
  sig := ⟨[.ref true .u8], .unit⟩
  body :=
    .letIn .u8 (.read (.deref (.var 0))) <|
    .letIn .u8 (.bin .addW .u8 (.var 0) (byte 0x11)) <|
    .assign (.deref (.var 2)) (.atom (.var 0))

/-- `mp_ref_field(p, v)` sets field 1 of the three words `p` points at to `v`. -/
def refFieldFn : Fn where
  name := "mp_ref_field"
  sig := ⟨[.ref true triple, .u64], .unit⟩
  body := .assign (.field (.deref (.var 1)) 1) (.atom (.var 0))

/-- The body of a loop over the elements of the slice `s`, which folds each element into the
`let` variable `acc`. In the body the counter is at 0, `acc` at `accIdx` and `s` at `sliceIdx`. -/
def foldElement (accIdx sliceIdx : Nat) : Exp :=
  .letIn .u64 (.read (.index (.var sliceIdx) (.var 0))) <|
  .letIn .u64 (.bin .mulW .u64 (.var (accIdx + 1)) (word 31)) <|
  .letIn .u64 (.bin .addW .u64 (.var 0) (.var 1)) <|
  .assign (.var (accIdx + 3)) (.atom (.var 0))

/-- `mp_slice_sum(s)` returns the fold of the words of `s`. -/
def sliceSumFn : Fn where
  name := "mp_slice_sum"
  sig := ⟨[.slice false .u64], .u64⟩
  body :=
    .letIn .usize (.len (.var 0)) <|
    .letIn .u64 (.atom (word 7)) <|
    -- `acc` is at 0, the length at 1, `s` at 2
    .seq (.loop .usize (size 0) (.var 1) 1000 (foldElement 1 3)) (.atom (.var 0))

/-- `mp_slice_fill(s, v)` sets byte `i` of `s` to `v +% i`. -/
def sliceFillFn : Fn where
  name := "mp_slice_fill"
  sig := ⟨[.slice true .u8, .u8], .unit⟩
  body :=
    .letIn .usize (.len (.var 1)) <|
    -- the length is at 0, `v` at 1, `s` at 2
    .loop .usize (size 0) (.var 0) 1000 <|
      .letIn .u8 (.un .toU8W .usize (.var 0)) <|
      .letIn .u8 (.bin .addW .u8 (.var 0) (.var 3)) <|
      .assign (.index (.var 5) (.var 2)) (.atom (.var 0))

/-- `mp_slice_fill2(s, v)` does what `mp_slice_fill` does through an exclusive slice of all of
`s`, which `Check` accepts as a `let` variable. -/
def sliceFill2Fn : Fn where
  name := "mp_slice_fill2"
  sig := ⟨[.slice true .u8, .u8], .unit⟩
  body :=
    .letIn .usize (.len (.var 1)) <|
    .letIn (.slice true .u8) (.slice true (.var 2) (size 0) (.var 0)) <|
    -- the whole slice is at 0, the length at 1, `v` at 2
    .loop .usize (size 0) (.var 1) 1000 <|
      .letIn .u8 (.un .toU8W .usize (.var 0)) <|
      .letIn .u8 (.bin .addW .u8 (.var 0) (.var 4)) <|
      .assign (.index (.var 3) (.var 2)) (.atom (.var 0))

/-- `mp_slice_late(a1, …, a5, s)` returns the fold of `a1` to `a5`, the length of `s`, `s[0]` and
`s[1]`. The slice's address takes the last register and its length goes on the stack. -/
def sliceLateFn : Fn where
  name := "mp_slice_late"
  sig := ⟨List.replicate 5 .u64 ++ [.slice false .u64], .u64⟩
  body :=
    .letIn .usize (.len (.var 0)) <|
    .letIn .u64 (.read (.index (.var 1) (size 0))) <|
    .letIn .u64 (.read (.index (.var 2) (size 1))) <|
    -- `s[1]` is at 0, `s[0]` at 1, the length at 2, `s` at 3 and `a5` to `a1` at 4 to 8
    fold [(.u64, 8), (.u64, 7), (.u64, 6), (.u64, 5), (.u64, 4), (.usize, 2), (.u64, 1),
      (.u64, 0)]

/-- `mp_slice_stack(a1, …, a6, s, b)` returns the fold of `a1` to `a6`, the length of `s`, `s[0]`
and `b`. The slice and `b` go on the stack. -/
def sliceStackFn : Fn where
  name := "mp_slice_stack"
  sig := ⟨List.replicate 6 .u64 ++ [.slice false .u8, .u64], .u64⟩
  body :=
    .letIn .usize (.len (.var 1)) <|
    .letIn .u8 (.read (.index (.var 2) (size 0))) <|
    -- `s[0]` is at 0, the length at 1, `b` at 2, `s` at 3 and `a6` to `a1` at 4 to 9
    fold [(.u64, 9), (.u64, 8), (.u64, 7), (.u64, 6), (.u64, 5), (.u64, 4), (.usize, 1),
      (.u8, 0), (.u64, 2)]

/-! ## Millipede calls C -/

/-- Bind `a_i := x +% i` for `i` from `first` to `first + count - 1`, with `x` at index
`first - 1` when the first of them is bound, then continue with `rest`. -/
def offsets : Nat → Nat → Exp → Exp
  | 0, _, rest => rest
  | count + 1, first, rest =>
    .letIn .u64 (.bin .addW .u64 (.var (first - 1)) (word first)) (offsets count (first + 1) rest)

/-- A function of one word `x` that calls `callee` with the `n` words `x +% 1` to `x +% n` and
returns the callee's word result plus `x`, so `x` stays live across the call. -/
def callWords (name : String) (callee : Callee) (n : Nat) : Fn where
  name := name
  sig := ⟨[.u64], .u64⟩
  body :=
    offsets n 1 <|
    -- `a_n` is at 0, `a_1` at `n - 1` and `x` at `n`
    .letIn .u64 (.call callee ⟨List.replicate n .u64, .u64⟩
      ((List.range n).map fun i => .var (n - 1 - i))) <|
    .bin .addW .u64 (.var 0) (.var (n + 1))

/-- `mp_x_mixed(x)` calls `c_mixed(lo8(x), x < 1000, x, toUsize(x), 0xCD, false, lo8(x), x)`. -/
def xMixedFn : Fn where
  name := "mp_x_mixed"
  sig := ⟨[.u64], .u64⟩
  body :=
    .letIn .u8 (.un .toU8W .u64 (.var 0)) <|
    .letIn .bool (.bin .lt .u64 (.var 1) (word 1000)) <|
    .letIn .usize (.un .toUsize .u64 (.var 2)) <|
    -- the size is at 0, the test at 1, the byte at 2 and `x` at 3
    .letIn .u64 (.call (.externC "c_mixed") ⟨mixedTys.map .scalar, .u64⟩
      [.var 2, .var 1, .var 3, .var 0, byte 0xCD, .lit .bool 0, .var 2, .var 3]) <|
    .bin .addW .u64 (.var 0) (.var 4)

/-- `mp_x_ret_u8(x)` returns `c_ret_u8(x)` as a word plus `x`. The harness leaves garbage above
the byte in `rax`. -/
def xRetU8Fn : Fn where
  name := "mp_x_ret_u8"
  sig := ⟨[.u64], .u64⟩
  body :=
    .letIn .u8 (.call (.externC "c_ret_u8") ⟨[.u64], .u8⟩ [.var 0]) <|
    .letIn .u64 (.un .toU64 .u8 (.var 0)) <|
    .bin .addW .u64 (.var 0) (.var 2)

/-- `mp_x_ret_long(x)` returns 100 when `c_ret_long(x)`, a C `long`, is negative and 200
otherwise. -/
def xRetLongFn : Fn where
  name := "mp_x_ret_long"
  sig := ⟨[.u64], .u64⟩
  body :=
    .letIn .i64 (.call (.externC "c_ret_long") ⟨[.u64], .i64⟩ [.var 0]) <|
    .letIn .bool (.bin .lt .i64 (.var 0) (.lit .i64 0)) <|
    .ite (.var 0) (.atom (word 100)) (.atom (word 200))

/-- `mp_x_ret_u32(x)` returns `c_ret_u32(x)`, a C `unsigned`, as a word plus `x`. The harness
leaves garbage above the 32 bits in `rax`. -/
def xRetU32Fn : Fn where
  name := "mp_x_ret_u32"
  sig := ⟨[.u64], .u64⟩
  body :=
    .letIn .u32 (.call (.externC "c_ret_u32") ⟨[.u64], .u32⟩ [.var 0]) <|
    .letIn .u64 (.un (.conv .u64) .u32 (.var 0)) <|
    .bin .addW .u64 (.var 0) (.var 2)

/-- `mp_x_ret_int(x)` returns `c_ret_int(x)`, a C `int`, widened to an `Int64` and read as a word,
plus `x`. The harness leaves garbage above the 32 bits in `rax`. -/
def xRetIntFn : Fn where
  name := "mp_x_ret_int"
  sig := ⟨[.u64], .u64⟩
  body :=
    .letIn .i32 (.call (.externC "c_ret_int") ⟨[.u64], .i32⟩ [.var 0]) <|
    .letIn .i64 (.un (.conv .i64) .i32 (.var 0)) <|
    .letIn .u64 (.un (.convW .u64) .i64 (.var 0)) <|
    .bin .addW .u64 (.var 0) (.var 3)

/-- `mp_x_take_int(x)` passes the low 32 bits of `x` and -7 to `c_take_int` as C `int`s and returns
its result plus `x`. -/
def xTakeIntFn : Fn where
  name := "mp_x_take_int"
  sig := ⟨[.u64], .u64⟩
  body :=
    .letIn .i32 (.un (.convW .i32) .u64 (.var 0)) <|
    .letIn .u64 (.call (.externC "c_take_int") ⟨[.i32, .i32], .u64⟩
      [.var 0, .lit .i32 4294967289]) <|
    .bin .addW .u64 (.var 0) (.var 2)

/-- `mp_x_take_u32(x)` passes the low 32 bits of `x` and `0x80000001` to `c_take_u32` as C
`unsigned`s and returns its result plus `x`. -/
def xTakeU32Fn : Fn where
  name := "mp_x_take_u32"
  sig := ⟨[.u64], .u64⟩
  body :=
    .letIn .u32 (.un (.convW .u32) .u64 (.var 0)) <|
    .letIn .u64 (.call (.externC "c_take_u32") ⟨[.u32, .u32], .u64⟩
      [.var 0, .lit .u32 0x80000001]) <|
    .bin .addW .u64 (.var 0) (.var 2)

/-- `mp_x_take_u32_stack(x)` passes seven `UInt64`s, `x` as `UInt32` in the eighth register, and
`0x80000001` as `UInt32` and `-7` as `Int32` on the stack to `c_take_u32_stack`. -/
def xTakeU32StackFn : Fn where
  name := "mp_x_take_u32_stack"
  sig := ⟨[.u64], .u64⟩
  body :=
    .letIn .u32 (.un (.convW .u32) .u64 (.var 0)) <|
    .letIn .u64 (.call (.externC "c_take_u32_stack")
      ⟨[.u64, .u64, .u64, .u64, .u64, .u64, .u64, .u32, .u32, .i32], .u64⟩
      [.var 1, .var 1, .var 1, .var 1, .var 1, .var 1, .var 1, .var 0,
        .lit .u32 0x80000001, .lit .i32 4294967289]) <|
    .bin .addW .u64 (.var 0) (.var 2)

/-- `mp_x_ret_bool(x)` returns 100 when `c_ret_bool(x)` holds and 200 otherwise. The harness
leaves garbage above the byte in `rax`. -/
def xRetBoolFn : Fn where
  name := "mp_x_ret_bool"
  sig := ⟨[.u64], .u64⟩
  body :=
    .letIn .bool (.call (.externC "c_ret_bool") ⟨[.u64], .bool⟩ [.var 0]) <|
    .ite (.var 0) (.atom (word 100)) (.atom (word 200))

/-- `mp_x_bytes(x)` passes a slice of its local array `[1, 2, 3, 4, 5]` and `x` to `c_bytes`,
which writes byte 4, and returns the result plus the byte read back. -/
def xBytesFn : Fn where
  name := "mp_x_bytes"
  sig := ⟨[.u64], .u64⟩
  body :=
    .letIn (.arr .u8 5) (.mk (.arr .u8 5) [byte 1, byte 2, byte 3, byte 4, byte 5]) <|
    -- the array is at 0 and `x` at 1
    .letIn .u64
      (.letIn (.slice true .u8) (.slice true (.var 0) (size 0) (size 5)) <|
        .call (.externC "c_bytes") ⟨[.slice true .u8, .u64], .u64⟩ [.var 0, .var 2]) <|
    .letIn .u8 (.read (.index (.var 1) (size 4))) <|
    .letIn .u64 (.un .toU64 .u8 (.var 0)) <|
    .bin .addW .u64 (.var 0) (.var 2)

/-- `mp_x_void(x)` calls `c_void(x)`, which returns nothing, and returns `x +% 1`. -/
def xVoidFn : Fn where
  name := "mp_x_void"
  sig := ⟨[.u64], .u64⟩
  body :=
    .letIn .unit (.call (.externC "c_void") ⟨[.u64], .unit⟩ [.var 0]) <|
    .bin .addW .u64 (.var 1) (word 1)

/-- `mp_x_ref(x)` passes a reference to its local `v := x` to `c_ref`, which adds 9, and returns
`v`. -/
def xRefFn : Fn where
  name := "mp_x_ref"
  sig := ⟨[.u64], .u64⟩
  body :=
    .letIn .u64 (.atom (.var 0)) <|
    .letIn .unit
      (.letIn (.ref true .u64) (.borrow true (.var 0)) <|
        .call (.externC "c_ref") ⟨[.ref true .u64, .u64], .unit⟩ [.var 0, word 9]) <|
    .atom (.var 1)

/-- `mp_x_pair(x)` calls `c_pair(x, 5)`, which returns two words, and returns their fold. -/
def xPairFn : Fn where
  name := "mp_x_pair"
  sig := ⟨[.u64], .u64⟩
  body :=
    .letIn (.pair .u64 .u64) (.call (.externC "c_pair") ⟨[.u64, .u64], .pair .u64 .u64⟩
      [.var 0, word 5]) <|
    .letIn .u64 (.read (.field (.var 0) 0)) <|
    .letIn .u64 (.read (.field (.var 1) 1)) <|
    fold [(.u64, 1), (.u64, 0)]

/-- `mp_x_triple(x)` calls the C function `c_triple(x, 2, 3)`, which returns three words through
the hidden result pointer, and returns the fold of the three words and `x`. -/
def xTripleFn : Fn where
  name := "mp_x_triple"
  sig := ⟨[.u64], .u64⟩
  body :=
    .letIn triple (.call (.externC "c_triple") ⟨[.u64, .u64, .u64], triple⟩
      [.var 0, word 2, word 3]) <|
    .letIn .u64 (.read (.field (.var 0) 0)) <|
    .letIn .u64 (.read (.field (.var 1) 1)) <|
    .letIn .u64 (.read (.field (.var 2) 2)) <|
    fold [(.u64, 2), (.u64, 1), (.u64, 0), (.u64, 4)]

/-- `mp_x_hidden7(x)` calls the C function `c_hidden7(x +% 1, …, x +% 7)`, which returns three
words through the hidden result pointer, so with the pointer the call fills the eight argument
registers, and returns the fold of the three words and `x`. -/
def xHidden7Fn : Fn where
  name := "mp_x_hidden7"
  sig := ⟨[.u64], .u64⟩
  body :=
    offsets 7 1 <|
    .letIn triple (.call (.externC "c_hidden7") ⟨List.replicate 7 .u64, triple⟩
      ((List.range 7).map fun i => .var (6 - i))) <|
    .letIn .u64 (.read (.field (.var 0) 0)) <|
    .letIn .u64 (.read (.field (.var 1) 1)) <|
    .letIn .u64 (.read (.field (.var 2) 2)) <|
    -- the fields are at 0 to 2, the triple at 3, the offsets at 4 to 10 and `x` at 11
    fold [(.u64, 2), (.u64, 1), (.u64, 0), (.u64, 11)]

/-- The signature of `cimp_pair`. -/
def cimpPairSig : Sig := ⟨[.u64, .u64], .pair .u64 .u64⟩

/-- `mp_y_pair(x)` calls `cimp_pair(x, 5)` and returns the fold of its two words and `x`. -/
def yPairFn : Fn where
  name := "mp_y_pair"
  sig := ⟨[.u64], .u64⟩
  body :=
    .letIn (.pair .u64 .u64) (.call (.fn "cimp_pair") cimpPairSig [.var 0, word 5]) <|
    .letIn .u64 (.read (.field (.var 0) 0)) <|
    .letIn .u64 (.read (.field (.var 1) 1)) <|
    -- field 1 is at 0, field 0 at 1, the pair at 2 and `x` at 3
    fold [(.u64, 1), (.u64, 0), (.u64, 3)]

/-- The signature of `cimp_small`. -/
def cimpSmallSig : Sig := ⟨[.u8, .u8], twoBytes⟩

/-- `mp_y_small(x)` calls `cimp_small(0x12, 0x34)`, which returns two bytes in one word with
garbage above them, and returns the fold of the two bytes and `x`. -/
def ySmallFn : Fn where
  name := "mp_y_small"
  sig := ⟨[.u64], .u64⟩
  body :=
    .letIn twoBytes (.call (.fn "cimp_small") cimpSmallSig [byte 0x12, byte 0x34]) <|
    .letIn .u8 (.read (.field (.var 0) 0)) <|
    .letIn .u8 (.read (.field (.var 1) 1)) <|
    fold [(.u8, 1), (.u8, 0), (.u64, 3)]

/-- The signature of `cimp_wide`. -/
def cimpWideSig : Sig := ⟨[.u64, .u8], wordByte⟩

/-- `mp_y_wide(x)` calls `cimp_wide(x, 0x9A)`, which returns a word and a byte in two words with
garbage above the byte, and returns the fold of both and `x`. -/
def yWideFn : Fn where
  name := "mp_y_wide"
  sig := ⟨[.u64], .u64⟩
  body :=
    .letIn wordByte (.call (.fn "cimp_wide") cimpWideSig [.var 0, byte 0x9A]) <|
    .letIn .u64 (.read (.field (.var 0) 0)) <|
    .letIn .u8 (.read (.field (.var 1) 1)) <|
    fold [(.u64, 1), (.u8, 0), (.u64, 3)]

/-- The signature of `cimp_triple`. -/
def cimpTripleSig : Sig := ⟨[.u64, .u64, .u64], triple⟩

/-- `mp_y_triple(x)` calls `cimp_triple(x, 2, 3)`, which returns three words through the hidden
result pointer, and returns the fold of the three words and `x`. -/
def yTripleFn : Fn where
  name := "mp_y_triple"
  sig := ⟨[.u64], .u64⟩
  body :=
    .letIn triple (.call (.fn "cimp_triple") cimpTripleSig [.var 0, word 2, word 3]) <|
    .letIn .u64 (.read (.field (.var 0) 0)) <|
    .letIn .u64 (.read (.field (.var 1) 1)) <|
    .letIn .u64 (.read (.field (.var 2) 2)) <|
    fold [(.u64, 2), (.u64, 1), (.u64, 0), (.u64, 4)]

/-- The signature of `cimp_hidden8`. -/
def cimpHidden8Sig : Sig := ⟨List.replicate 8 .u64, triple⟩

/-- `mp_y_hidden8(x)` calls `cimp_hidden8(x +% 1, …, x +% 8)` through the hidden result pointer,
so three words go on the stack, and returns the fold of the three result words and `x`. -/
def yHidden8Fn : Fn where
  name := "mp_y_hidden8"
  sig := ⟨[.u64], .u64⟩
  body :=
    offsets 8 1 <|
    .letIn triple (.call (.fn "cimp_hidden8") cimpHidden8Sig
      ((List.range 8).map fun i => .var (7 - i))) <|
    .letIn .u64 (.read (.field (.var 0) 0)) <|
    .letIn .u64 (.read (.field (.var 1) 1)) <|
    .letIn .u64 (.read (.field (.var 2) 2)) <|
    -- the fields are at 0 to 2, the triple at 3, the offsets at 4 to 11 and `x` at 12
    fold [(.u64, 2), (.u64, 1), (.u64, 0), (.u64, 12)]

/-- The signature of `cimp_ref`. -/
def cimpRefSig : Sig := ⟨[.ref true .u64, .u64], .unit⟩

/-- `mp_y_ref(x)` passes a reference to its local `v := x` to `cimp_ref`, which adds 9, and
returns `v`. -/
def yRefFn : Fn where
  name := "mp_y_ref"
  sig := ⟨[.u64], .u64⟩
  body :=
    .letIn .u64 (.atom (.var 0)) <|
    .letIn .unit
      (.letIn (.ref true .u64) (.borrow true (.var 0)) <|
        .call (.fn "cimp_ref") cimpRefSig [.var 0, word 9]) <|
    .atom (.var 1)

/-- The signature of `cimp_slice`. -/
def cimpSliceSig : Sig := ⟨[.slice false .u64], .u64⟩

/-- `mp_y_slice(x)` passes a slice of its local array `[x, 2, 3]` to `cimp_slice` and returns
the result plus `x`. -/
def ySliceFn : Fn where
  name := "mp_y_slice"
  sig := ⟨[.u64], .u64⟩
  body :=
    .letIn (.arr .u64 3) (.mk (.arr .u64 3) [.var 0, word 2, word 3]) <|
    .letIn .u64
      (.letIn (.slice false .u64) (.slice false (.var 0) (size 0) (size 3)) <|
        .call (.fn "cimp_slice") cimpSliceSig [.var 0]) <|
    .bin .addW .u64 (.var 0) (.var 2)

/-- The signature of `cimp_slice_late`. -/
def cimpSliceLateSig : Sig := ⟨List.replicate 5 .u64 ++ [.slice false .u64], .u64⟩

/-- `mp_y_slice_late(x)` calls `cimp_slice_late(x +% 2, …, x +% 6, s)` with a slice of its local
array `[x, 2, 3]`, whose length goes on the stack, and returns the result plus `x`. -/
def ySliceLateFn : Fn where
  name := "mp_y_slice_late"
  sig := ⟨[.u64], .u64⟩
  body :=
    .letIn (.arr .u64 3) (.mk (.arr .u64 3) [.var 0, word 2, word 3]) <|
    -- the array is at 0 and `x` at 1
    .letIn .u64
      (offsets 5 2 <|
        -- the offsets are at 0 to 4, the array at 5 and `x` at 6
        .letIn (.slice false .u64) (.slice false (.var 5) (size 0) (size 3)) <|
        .call (.fn "cimp_slice_late") cimpSliceLateSig
          [.var 5, .var 4, .var 3, .var 2, .var 1, .var 0]) <|
    .bin .addW .u64 (.var 0) (.var 2)

/-- The signature of `cimp_param_small`. -/
def cimpParamSmallSig : Sig := ⟨[twoBytes, .u64], .u64⟩

/-- `mp_y_param_small(x)` passes the two bytes `(0x56, 0x78)` by value and `x` to
`cimp_param_small` and returns the result plus `x`. -/
def yParamSmallFn : Fn where
  name := "mp_y_param_small"
  sig := ⟨[.u64], .u64⟩
  body :=
    .letIn twoBytes (.mk twoBytes [byte 0x56, byte 0x78]) <|
    .letIn .u64 (.call (.fn "cimp_param_small") cimpParamSmallSig [.var 0, .var 1]) <|
    .bin .addW .u64 (.var 0) (.var 2)

/-- `mp_z_inner(x)` keeps a three-byte local array, calls `c_take1(x +% 1)` and returns its
result plus `x` plus the array's middle byte, 2. -/
def zInnerFn : Fn where
  name := "mp_z_inner"
  sig := ⟨[.u64], .u64⟩
  body :=
    .letIn (.arr .u8 3) (.mk (.arr .u8 3) [byte 1, byte 2, byte 3]) <|
    .letIn .u64 (.bin .addW .u64 (.var 1) (word 1)) <|
    .letIn .u64 (.call (.externC "c_take1") ⟨[.u64], .u64⟩ [.var 0]) <|
    -- the result is at 0, `x +% 1` at 1, the array at 2 and `x` at 3
    .letIn .u8 (.read (.index (.var 2) (size 1))) <|
    .letIn .u64 (.un .toU64 .u8 (.var 0)) <|
    .letIn .u64 (.bin .addW .u64 (.var 0) (.var 2)) <|
    .bin .addW .u64 (.var 0) (.var 6)

/-- `mp_z_outer(x, y)` returns `mp_z_inner(x) +% y`, so C is called two Millipede frames deep. -/
def zOuterFn : Fn where
  name := "mp_z_outer"
  sig := ⟨[.u64, .u64], .u64⟩
  body :=
    .letIn .u64 (.call (.fn "mp_z_inner") ⟨[.u64], .u64⟩ [.var 1]) <|
    .bin .addW .u64 (.var 0) (.var 1)

/-! ## The cases -/

/-- One case of the test: a module that is compiled on its own, against the declarations of the
C functions it imports, and linked with the C harness. -/
structure AbiCase where
  /-- the case's module -/
  module : Module

/-- The cases of the test, one module each, each compiled alone. -/
def cases : List AbiCase := List.map AbiCase.mk <|
  (List.range 9).map (fun n => single (argsFn n)) ++
  [mixedFn, unitParamFn, retU8Fn, i64OpsFn, i64LtFn, i64SarFn, i32OpsFn, i32WideFn, i32LtFn,
    u32WrapFn, u32WideFn, retBoolFn, retPairFn, mulWideFn, mulHiKeepFn, retSmallFn,
    retWideFn, retEnumFn,
    retTripleFn, retHidden8Fn, retArrFn, paramSmallFn, refAddFn, refReadFn, refU8Fn, refFieldFn,
    sliceSumFn, sliceFillFn, sliceFill2Fn, sliceLateFn, sliceStackFn].map (single ·) ++
  (List.range 11).map (fun n =>
    single (callWords s!"mp_x_call{n}" (.externC s!"c_take{n}") n)) ++
  [xMixedFn, xRetU8Fn, xRetLongFn, xRetU32Fn, xRetIntFn, xTakeIntFn, xTakeU32Fn,
    xTakeU32StackFn, xRetBoolFn, xBytesFn, xVoidFn, xRefFn, xPairFn, xTripleFn, xHidden7Fn].map (single ·) ++
  [single (callWords "mp_y_take8" (.fn "cimp_take8") 8)
      [("cimp_take8", ⟨List.replicate 8 .u64, .u64⟩)],
    single (callWords "mp_y_take7" (.fn "cimp_take7") 7)
      [("cimp_take7", ⟨List.replicate 7 .u64, .u64⟩)],
    single yPairFn [("cimp_pair", cimpPairSig)],
    single ySmallFn [("cimp_small", cimpSmallSig)],
    single yWideFn [("cimp_wide", cimpWideSig)],
    single yTripleFn [("cimp_triple", cimpTripleSig)],
    single yHidden8Fn [("cimp_hidden8", cimpHidden8Sig)],
    single yRefFn [("cimp_ref", cimpRefSig)],
    single ySliceFn [("cimp_slice", cimpSliceSig)],
    single ySliceLateFn [("cimp_slice_late", cimpSliceLateSig)],
    single yParamSmallFn [("cimp_param_small", cimpParamSmallSig)],
    { name := "mp_z", fns := [zInnerFn, zOuterFn], imports := [] }]

-- Every case's signature has a word convention, so a refusal of a case comes from a later
-- check of the compiler and not from the signature.
#guard cases.all fun c => c.module.fns.all fun fn => (Lower.Convention.ofSig .w64 fn.sig).toBool

-- The hidden result pointer is the first argument word of `mp_ret_hidden8`, so it takes nine.
#guard (Lower.Convention.ofSig .w64 retHidden8Fn.sig).toOption.map (·.argWords) = some 9

end Millipede.Tests.Abi
