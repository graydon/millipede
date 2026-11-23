import Millipede.Meta.Label

/-!
# Tests of the flow checker

The policy `pol` labels the bytes that `read` delivers untrusted and makes every extern a trusted
sink. The checker accepts functions whose trusted outputs depend only on trusted inputs, through
operations, tests and loops, and a parameter labelled field by field whose untrusted field is
written. It rejects an operation, a test and a loop bound on untrusted data whose result is
declared trusted, untrusted bytes written to a trusted sink, an untrusted value written to a
trusted field, a call of an extern under an untrusted test, and a policy whose endorser is not a
generated parser.

In constant-time mode, under the confidentiality policy `cpol`, a comparison that reads every byte
of a secret key is accepted and gets `ctEq.ct_sound`, while a comparison with an early exit, a
secret index and a secret divisor are rejected.

The checker is shown to catch a seeded hole: with `mp.flow.seedBug` set, it forgets to raise the
result of an `if` by its condition's label and builds a derivation for a leaking function, which
the kernel rejects. `pick_leaks` proves, from `Flows.ni`, that no derivation gives that function a
trusted result.
-/

namespace Millipede.Tests.Labels

open Millipede Millipede.Flow

set_option mp.autoSafe false
set_option mp.autoSpec false

mp extern "read" lRead (fd : UInt64) (buf : &mut [U8]) : UInt64
mp extern "write" lWrite (fd : UInt64) (buf : &[U8]) : UInt64
mp extern noreturn "exit" lExit (code : UInt64) : UInt64

/-- The policy of the tests: `read` returns a trusted count and untrusted bytes, every extern is a
trusted sink, and there is no endorser. -/
def pol : Policy Integ where
  ext s := match s with
    | "read" => ⟨.trusted, .trusted, .untrusted⟩
    | _ => ⟨.trusted, .trusted, .trusted⟩
  endorse := []

/-! ## Operations and tests -/

mp def addT (x : UInt64) (y : UInt64) : UInt64 := x + y

mp flow addT under pol (x : .trusted) (y : .trusted) returns .trusted

/-- error: the result of `addT` has label Integ.untrusted when the function returns, above its declared label Integ.trusted; the data comes from parameter `x` -/
#guard_msgs in
mp flow addT under pol (x : .untrusted) (y : .trusted) returns .trusted

mp def pick (c : Bool) (x : UInt64) : UInt64 := if c then x else 0

mp flow pick under pol (c : .trusted) (x : .trusted) returns .trusted

/-- error: the result of `pick` has label Integ.untrusted when the function returns, above its declared label Integ.trusted; the data comes from parameter `c` -/
#guard_msgs in
mp flow pick under pol (c : .untrusted) (x : .trusted) returns .trusted

/-! ## Loops -/

mp def countUp (x : UInt64) : UInt64 := do
  let mut acc : UInt64 := 0
  for i in 0...8 do
    if i < x then acc := acc + 1
  acc

mp flow countUp under pol (x : .trusted) returns .trusted

/-- error: the result of `countUp` has label Integ.untrusted when the function returns, above its declared label Integ.trusted; the data comes from parameter `x` -/
#guard_msgs in
mp flow countUp under pol (x : .untrusted) returns .trusted

/-! ## Externs -/

mp def echo (buf : &mut Arr UInt8 16) : Unit := do
  let n := lRead 0 (&mut buf[0..16])
  let _ := lWrite 1 (&buf[0..n])

/-- error: the extern "write" receives data labelled Integ.untrusted at its sink, which is labelled Integ.trusted; the data comes from the bytes that extern "read" writes -/
#guard_msgs in
mp flow echo under pol (buf : .trusted)

mp def countBytes (buf : &mut Arr UInt8 16) : UInt64 := lRead 0 (&mut buf[0..16])

mp flow countBytes under pol (buf : .untrusted) returns .trusted

mp def exitOn (x : UInt64) : Unit := do
  if x == 0 then
    let _ := lExit 1

/-- error: the extern "exit" is called under a test of data labelled Integ.untrusted, above its sink, which is labelled Integ.trusted; the data comes from parameter `x` -/
#guard_msgs in
mp flow exitOn under pol (x : .untrusted)

/-! ## Fields of a structure -/

structure St where
  a : UInt64
  b : UInt64
deriving Data

mp def setB (s : &mut St) (v : UInt64) : Unit := do
  s.b := v

mp flow setB under pol {s : a := .trusted, b := .untrusted} (v : .untrusted)

/-- error: field `b` of the parameter `s` has label Integ.untrusted when the function returns, above its declared label Integ.trusted; the data comes from parameter `v` -/
#guard_msgs in
mp flow setB under pol {s : a := .untrusted, b := .trusted} (v : .untrusted)

/-! ## Policies -/

/-- error: `Millipede.Tests.Labels.addT` is not a parser or validator that `mp format` generated, so it cannot endorse data -/
#guard_msgs in
mp flow addT under { pol with endorse := [("Millipede.Tests.Labels.addT", .trusted)] }
  (x : .trusted) (y : .trusted)

/-! ## Constant time -/

/-- A confidentiality policy in which every extern is a public sink. -/
def cpol : Policy Conf where
  ext _ := ⟨.pub, .pub, .pub⟩
  endorse := []

/-- Compares a secret key with a public one, reading every byte whatever the keys are. -/
mp def ctEq (a : &Arr UInt8 16) (b : &Arr UInt8 16) : Bool := do
  let mut d : UInt64 := 0
  for i in 0...16 do
    d := d ||| (a[i]!.toUInt64 ^^^ b[i]!.toUInt64)
  d == 0

mp flow ctEq under cpol constant_time .pub (a : .secret) (b : .pub)

example := @ctEq.ct_sound

/-- Compares with an early exit, so the time it takes shows where the keys differ. -/
mp def leakyEq (a : &Arr UInt8 16) (b : &Arr UInt8 16) : Bool := do
  for i in 0...16 do
    if a[i]! != b[i]! then return false
  return true

mp flow leakyEq under cpol (a : .secret) (b : .pub) returns .secret

/-- error: in constant time, a test depends on data labelled Conf.secret, above the public label Conf.pub; the data comes from parameter `a` -/
#guard_msgs in
mp flow leakyEq under cpol constant_time .pub (a : .secret) (b : .pub)

mp def lookupAt (t : &Arr UInt8 16) (i : UInt64) : UInt8 := t[i]!

/-- error: in constant time, an index depends on data labelled Conf.secret, above the public label Conf.pub; the data comes from parameter `i` -/
#guard_msgs in
mp flow lookupAt under cpol constant_time .pub (t : .pub) (i : .secret)

mp def divBy (x : UInt64) (y : UInt64) : UInt64 := x / y

/-- error: in constant time, a division depends on data labelled Conf.secret, above the public label Conf.pub; the data comes from parameter `y` -/
#guard_msgs in
mp flow divBy under cpol constant_time .pub (x : .pub) (y : .secret)

mp flow divBy under cpol (x : .pub) (y : .secret) returns .secret

/-! ## A seeded hole -/

/-- error: the kernel rejects the flow derivation that the checker built for `pick` -/
#guard_msgs in
set_option mp.flow.seedBug 1 in
mp flow pick under pol (c : .untrusted) (x : .trusted) returns .trusted

/-- The labels of `pick` with an untrusted condition. -/
abbrev pickΛ : LEnv Integ Ty.unit [Ty.u64, Ty.bool] :=
  .cons (.whole .trusted) (.cons (.whole .untrusted) .nil)

/-- No derivation gives `pick` a trusted result when its condition is untrusted: two runs that
differ only in the condition return different values, which noninterference forbids. -/
theorem pick_leaks (pc : Integ) : ¬ Flows pol none [] pc pickΛ pick.exp (.whole .trusted) := by
  intro h
  let ω : Oracle := ⟨fun _ _ => ⟨0, []⟩⟩
  have hD : Lawful ([] : Decomp Ty.unit) := Lawful.ofL trivial
  have := (Flows.ni hD (o := .trusted) (ω₁ := ω) (ω₂ := ω) (fun _ _ _ _ _ => ⟨fun _ => rfl,
    fun _ => rfl⟩) h (e₁ := .cons (5 : UInt64) (.cons true .nil))
    (e₂ := .cons (5 : UInt64) (.cons false .nil)) (w₁ := World.init) (w₂ := World.init)
    (.cons (fun _ => rfl) (.cons (fun h => absurd h (by decide)) trivial)) (WAgree.refl _)
    rfl).1 rfl
  exact absurd this (by decide)

end Millipede.Tests.Labels
