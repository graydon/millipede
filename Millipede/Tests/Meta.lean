module

public import Millipede.Meta.Derive
public import Millipede.Meta.Module
public import Millipede.Meta.Program
public import Millipede.Meta

open Millipede

/-!
# Tests of `mp def`

The functions `kindOf` and `capped` of the language document elaborate, their normal forms and
Core terms give the same results on sample arguments, decided in the kernel, and their
obligations are proved. Further functions cover references, structures, enums, `match`, calls and
`else if`, and the last section checks that each refused form gives its message.

This suite has caught two seeded bugs, which were real bugs of the elaborator before they were
fixed. When `ifStmt` dropped the `else` block of a statement `if`, the examples on `ab3` failed
under both the normal form and `Fn.meaning`. When the Core term of `for i in 0...<min n 5` read
`n` again in every iteration, the example `capped 1 = some 102` failed under `Fn.meaning`.

`mp def` proves `f.denote_eq` of every function here or fails, so the suite checks the symbolic
evaluation too. When the normal form of a loop carried its variables in the reverse of the order
of their de Bruijn levels, `mp def capped` failed with `capped.denote_eq` not proved.
-/

set_option experimental.vcgen true

/-- The meaning of a Core function on arguments in an environment without callees. -/
@[expose] public def runCore (f : Core.Fn) (args : List Core.Val) : Option Core.CallResult :=
  Core.Fn.meaning ⟨.w64, fun _ _ _ => none, fun _ _ => default⟩ f args []

/-- The meaning of a Core function whose callees are the functions `fns`. -/
@[expose] public def runWith (fns : List Core.Fn) (f : Core.Fn) (args : List Core.Val) : Option Core.CallResult :=
  Core.Fn.meaning ⟨.w64, Link.fnEnv .w64 (fun _ _ => default) fns, fun _ _ => default⟩ f args []

/-! ## The functions of the language document -/

set_option mp.autoProve false in
mp def kindOf (c : UInt64) ensures result ≤ 3 : UInt64 := do
  let openers : Arr UInt64 3 := #v[40, 91, 123]
  for i in (0 : UInt64)...<3 do
    if openers[i.toUsize] == c then return i
  return 3

mp prove kindOf by
  intro c
  vcgen [kindOf, kindOf.Pre, kindOf.Post] invariants
    · fun _ _ (s : Option UInt64 × PUnit) => ∀ v, s.1 = some v → v.toNat ≤ 3
  <;> grind [kindOf.Pre, kindOf.Post, Millipede.Range.bounds_of_split, Millipede.sizeMax]

mp def capped (n : UInt64) : UInt64 := do
  let mut n := n
  let mut c := 0
  for i in 0...<min n 5 do
    n := n +% 1
    c := c +% 1
  c *% 100 +% n

mp def twoKinds (a : UInt64) (b : UInt64) : UInt64 := kindOf a +% kindOf b

mp def nested (n : UInt64) : UInt64 := do
  let mut c : UInt64 := 0
  for _ in 0...<3 do
    for j in (0 : UInt64)...<min n 4 do
      if j == 2 then break
      if j == 0 then continue
      c := c +% 1
  c

-- the normal form's specification and the Core safety goal are proved; the examples below read
-- the bodies, which `mp def` makes irreducible, so they unfold everything, as no proof of a
-- Millipede function may
#check (kindOf.spec : ∀ _, _)
#check (kindOf.safe : kindOf.SafeGoal)
#check (capped.safe : capped.SafeGoal)
#check (capped.contract : capped.Contract)
-- the Core terms of loops mean their normal forms
#check (kindOf.denote_eq : kindOf.DenoteEq)
#check (capped.denote_eq : capped.DenoteEq)
#check (twoKinds.denote_eq : twoKinds.DenoteEq)
#check (nested.denote_eq : nested.DenoteEq)
example : nested 9 = some 3 := by with_unfolding_all decide
example : runCore nested.core [.u64 9] = some ⟨.u64 3, [], []⟩ := by with_unfolding_all decide

example : kindOf 91 = some 1 := by with_unfolding_all decide
example : kindOf 7 = some 3 := by with_unfolding_all decide
example : runCore kindOf.core [.u64 91] = some ⟨.u64 1, [], []⟩ := by with_unfolding_all decide
example : runCore kindOf.core [.u64 7] = some ⟨.u64 3, [], []⟩ := by with_unfolding_all decide
example : capped 7 = some 512 := by with_unfolding_all decide
example : runCore capped.core [.u64 7] = some ⟨.u64 512, [], []⟩ := by with_unfolding_all decide
-- the run-time bound of a loop is read once, before the loop
example : capped 1 = some 102 := by with_unfolding_all decide
example : runCore capped.core [.u64 1] = some ⟨.u64 102, [], []⟩ := by with_unfolding_all decide

/-! ## Statements, references, structures and enums -/

namespace MetaTestNs

mp def ab3 (c : Bool) : UInt64 := do
  let mut a : UInt64 := 0
  if c then a := 1 else a := 3
  a

mp def chain (x : UInt64) : UInt64 := do
  if x == 0 then return 10
  else if x == 1 then return 11
  else return 12

end MetaTestNs

-- a namespaced `mp def` defines each declaration once, in its namespace
#check (MetaTestNs.ab3.core : Core.Fn)
#check (MetaTestNs.ab3.denote_eq : MetaTestNs.ab3.DenoteEq)
example : MetaTestNs.ab3 false = some 3 := by with_unfolding_all decide
example : MetaTestNs.ab3 true = some 1 := by with_unfolding_all decide
example : runCore MetaTestNs.ab3.core [.bool false] = some ⟨.u64 3, [], []⟩ := by
  with_unfolding_all decide
example : runCore MetaTestNs.ab3.core [.bool true] = some ⟨.u64 1, [], []⟩ := by
  with_unfolding_all decide
example : MetaTestNs.chain 1 = some 11 := by with_unfolding_all decide
example : MetaTestNs.chain 9 = some 12 := by with_unfolding_all decide
example : runCore MetaTestNs.chain.core [.u64 1] = some ⟨.u64 11, [], []⟩ := by
  with_unfolding_all decide
example : runCore MetaTestNs.chain.core [.u64 9] = some ⟨.u64 12, [], []⟩ := by
  with_unfolding_all decide

public structure Depth where
  cur : UInt64
  max : UInt64
  deriving DecidableEq, Data

public inductive Kind where
  | paren
  | other (c : UInt64)
  deriving Data

public mp def swap (a : &mut UInt64) (b : &mut UInt64) : Unit := do
  let t := a
  a := b
  b := t
  ()

mp def enter (d : &mut Depth) requires d.cur < 8 ∧ d.max ≤ 8
    ensures d'.cur.toNat = d.cur.toNat + 1 : Unit := do
  d.cur := d.cur + 1
  if d.max < d.cur then d.max := d.cur

mp def useR (r : Result UInt64 UInt64) : UInt64 :=
  match r with
  | ok a => a
  | err e => e

mp def kindCode (k : Kind) : UInt64 := do
  match k with
  | .paren => return 1
  | .other c => return c

mp def swapPair (x : UInt64) (y : UInt64) : UInt64 := do
  let mut p : Depth := ⟨x, y⟩
  swap (&mut p.cur) (&mut p.max)
  p.cur *% 10 +% p.max

-- an `&mut` parameter's final value is an extra result
example : swap 1 2 = some ((), 2, 1) := by with_unfolding_all decide
example : runCore swap.core [.u64 1, .u64 2] = some ⟨.unit, [.u64 2, .u64 1], []⟩ := by
  with_unfolding_all decide
example : enter ⟨3, 3⟩ = some ((), ⟨4, 4⟩) := by with_unfolding_all decide
example : swapPair 1 2 = some 21 := by with_unfolding_all decide
example : runWith [swap.core] swapPair.core [.u64 1, .u64 2] = some ⟨.u64 21, [], []⟩ := by
  with_unfolding_all decide
example : useR (.err 5) = some 5 := by with_unfolding_all decide
example : runCore useR.core [.err (.u64 5)] = some ⟨.u64 5, [], []⟩ := by with_unfolding_all decide
example : kindCode (.other 7) = some 7 := by with_unfolding_all decide
example : runCore kindCode.core [.enum 1 (.u64 7)] = some ⟨.u64 7, [], []⟩ := by
  with_unfolding_all decide
-- the layout certificate of a derived structure
#check (Depth.layout_ty : Data.ty Depth = _)
#check (swap.denote_eq : swap.DenoteEq)
#check (swapPair.denote_eq : swapPair.DenoteEq)

/-! ## Safety through the callees' contracts

A caller's `safe` and `contract` are proved through its callees' specs, `swapPair` and `twoKinds`
above among them, and a call that meets the callee's precondition is safe. A function whose
`safe` is false keeps it unproved: `offByOne` reads past the end of its array, and `badCall`
breaks its callee's precondition. The section catches the seeded bug of a vacuous precondition,
`fun _ _ => False`, in `f.coreSpec`: the proofs that `mp def` generates no longer fit, and the
`#check`s of the proved theorems fail. -/

#check (swapPair.safe : swapPair.SafeGoal)
#check (twoKinds.contract : twoKinds.Contract)

mp def under100 (x : UInt64) requires x < 100 ensures result ≤ 100 : UInt64 := x + 1

mp def goodCall ensures result ≤ 100 : UInt64 := under100 7

#check (goodCall.safe : goodCall.SafeGoal)
#check (goodCall.contract : goodCall.Contract)

#guard_msgs (drop warning) in
mp def badCall : UInt64 := under100 200

#guard_msgs (drop warning) in
public mp def offByOne (a : Arr UInt64 4) : UInt64 := do
  let mut s : UInt64 := 0
  for i in 0...<5 do
    s := s +% a[i]
  s

/--
error: Invalid field `safe`: The environment does not contain `Option.safe`, so it is not possible to project the field `safe` from an expression
  badCall
of type `Option UInt64`
-/
#guard_msgs in
#check badCall.safe

/-- error: Unknown constant `offByOne.safe` -/
#guard_msgs in
#check offByOne.safe

/-! ## A plain definition taken apart in a proof

A plain Lean definition stays transparent to the proofs of the module's functions. `split` takes
its `match` apart through a splitter that Lean makes on demand, with auxiliary definitions of its
own, and the check of `smallFirst.spec` with the other bodies sealed sees all of them. -/

/-- The first number of a pair that is present, or 0. -/
@[expose] public def firstOr (o : Option (Option (Nat × Nat))) : Nat :=
  match o with
  | some (some (a, _)) => a
  | _ => 0

theorem firstOr_le {o : Option (Option (Nat × Nat))} {n : Nat}
    (h : ∀ a b, o = some (some (a, b)) → a ≤ n) : firstOr o ≤ n := by
  unfold firstOr
  split
  · next a b => exact h a b rfl
  · omega

set_option mp.autoProve false in
mp def smallFirst (x : UInt64) requires x ≤ 7
    ensures firstOr (some (some (result, 0))) ≤ 7 : UInt64 := x

mp prove smallFirst by
  intro x
  vcgen [smallFirst, smallFirst.Pre, smallFirst.Post]
  all_goals first
    | contradiction
    | exact firstOr_le fun a b h => by
        simp only [Option.some.injEq, Prod.mk.injEq, smallFirst.Pre] at *; omega

#check (smallFirst.spec : ∀ _, _)

/-! ## Refused forms -/

/--
error: a `while` or `repeat` loop is not part of Millipede, because every loop has a bound known before the program runs; write `for i in lo...<hi`
-/
#guard_msgs in
mp def loopy (x : UInt64) : UInt64 := do
  let mut y := x
  while y > 0 do y := y - 1
  y

/-- error: `←` is not part of Millipede; a call is written without it -/
#guard_msgs in
mp def arrow (x : UInt64) : UInt64 := do
  let y ← pure x
  y

/--
error: the upper bound of a loop must be known before the program runs; a bound known only at run time is written `min e N`
-/
#guard_msgs in
mp def unbounded (n : UInt64) : UInt64 := do
  let mut c : UInt64 := 0
  for _ in (0 : UInt64)...<n do c := c +% 1
  c

/-- error: a size has no wrapping arithmetic, because its result would depend on the width of a word -/
#guard_msgs in
mp def sizeWrap (x : usize) : usize := x +% 1

/-- error: this statement follows a `break`, `continue` or `return` in its block and can never run -/
#guard_msgs in
mp def dead (x : UInt64) : UInt64 := do
  return x
  x

/-- error: `y` is not mutable; declare it with `let mut` -/
#guard_msgs in
mp def immut (x : UInt64) : UInt64 := do
  let y := x
  y := 3
  y

/--
error: the body of `swapElems` is not covered by a typed term, so it has no normal form: a typed term covers several arguments passed by reference only without elements
-/
#guard_msgs in
public mp def swapElems (xs : Arr UInt64 4) (ys : Arr UInt64 4) : UInt64 := do
  let mut xs := xs
  let mut ys := ys
  swap (&mut xs[0]) (&mut ys[1])
  return xs[0]

/-! ### MetaRefLet -/

namespace Millipede.Tests.RefLet

/- A reference bound by `let` is an alias of the place it borrows, so it is passed on and written
through as the place is. A seeded bug is to bind it as a value again: the first three functions
then fail `denote_eq` and `safe`, as `doc/decisions/types.md` records. -/

mp def viaLet (a : UInt64) (b : UInt64) : UInt64 := do
  let mut x := a
  let mut y := b
  let r := &mut x
  swap (&mut r) (&mut y)
  return x

mp def viaLetMut (a : UInt64) (b : UInt64) : UInt64 := do
  let mut x := a
  let mut y := b
  let mut r := &mut x
  swap (&mut r) (&mut y)
  return x

mp def writeThrough (a : UInt64) : UInt64 := do
  let mut x := a
  let r := &mut x
  r := 7
  return x

mp def readShared (a : UInt64) requires a < 100 : UInt64 := do
  let x := a
  let r := &x
  return r + 1

/-- error: `r` names a place through a shared borrow, through which nothing is written; borrow it with `&mut` to write it -/
#guard_msgs (error) in
mp def writeShared (a : UInt64) : UInt64 := do
  let mut x := a
  let r := &x
  r := 7
  return x

end Millipede.Tests.RefLet

/-! ### MetaConsts -/

/-!
# Named constants in contracts

A size or limit is a named constant, such as `cap` below, and a contract or a loop invariant that
names it is proved as if it held the number: `mp def` states the contract with each named
constant's value, and `mp_vcgen` reads each named constant of a goal as its value, so `omega`, which
would read the name as an unknown, reads the number. `total` names `cap` and `step` in its contract, its loop's bound and its invariant, and its
proof is the one it would have with numerals. `next` names `limit`, and `mp def` proves it without
help.

The suite catches seeded bugs: a constant whose value breaks the contract leaves the proof
unproved.
-/


namespace Millipede.TestConsts


/-- The most steps of `total`. -/
public abbrev cap : Nat := 1000

/-- What one step of `total` adds. -/
public abbrev step : Nat := 3

/-- The most that `total` gives, a constant computed from two others. -/
public abbrev most : Nat := step * cap

/-- The bound below which `next` takes its argument. -/
public abbrev limit : Nat := 100

set_option mp.autoProve false in
mp def total (n : usize) ensures result = step * min n cap ∧ result ≤ most : usize := do
  let mut s : usize := 0
  for i in 0...<min n cap invariant pref _ => s' = step * min pref.length n do
    s := s + step
  s

-- the proof names no constant of the program
mp prove total by
  mp_vcgen
  mp_case loop_step obligation.loop_step =>
    have := Range.split_usize hsplit
    simp_all [Range.toList, sizeMax] <;> omega
  mp_case loop_exit => simp_all [Range.toList, total.Post]; omega
  all_goals grind

-- proved by `mp def` alone
mp def next (x : UInt64) requires x < limit ensures result ≤ limit : UInt64 := x + 1

/-- info: Millipede.TestConsts.next.spec (x : UInt64) : ⦃ next.Pre x ⦄ next x ⦃ fun __mp_r => next.Post x __mp_r ⦄ -/
#guard_msgs in
#check next.spec

/-! The seeded bugs. -/

/-- A bound too large for a word, so that `x + 1` may overflow. -/
public abbrev wrongLimit : Nat := 2 ^ 64

-- `x + 1` overflows for `x = 2 ^ 64 - 1`, which `wrongLimit` admits, so the proof fails
#guard_msgs (drop warning) in
public mp def overflows (x : UInt64) requires x < wrongLimit : UInt64 := x + 1

/-- error: Unknown constant `Millipede.TestConsts.overflows.spec` -/
#guard_msgs in
#check overflows.spec

/-- A step that disagrees with `step`. -/
public abbrev wrongStep : Nat := 4

-- the loop adds `step` and the invariant says `wrongStep`, so `loop_step` is false
set_option mp.autoProve false in
public mp def wrongTotal (n : usize) ensures result = wrongStep * min n cap : usize := do
  let mut s : usize := 0
  for i in 0...<min n cap invariant pref _ => s' = wrongStep * min pref.length n do
    s := s + step
  s

#guard_msgs (drop error) in
mp prove wrongTotal by
  mp_vcgen
  mp_case loop_step obligation.loop_step =>
    have := Range.split_usize hsplit
    simp_all [Range.toList, sizeMax] <;> omega
  mp_case loop_exit => simp_all [Range.toList, wrongTotal.Post]
  all_goals grind

/-- error: Unknown constant `Millipede.TestConsts.wrongTotal.spec` -/
#guard_msgs in
#check wrongTotal.spec

end Millipede.TestConsts
