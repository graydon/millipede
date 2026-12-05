module

public import Millipede.Meta.Label
meta import Millipede.Meta.Label

@[expose] public section

/-!
# Tests of labels in signatures

`mp policy cpol` puts a confidentiality policy in force, under which every extern is a public sink.
From then on each `mp def` is checked as it is defined, with the labels its signature writes as
`Sec ℓ T` and the least label `pub` elsewhere. The tests accept a function whose secret result
depends on a secret parameter, and a function that calls it and one that calls a public helper;
they reject a callee whose body breaks its own declared labels, a caller that passes a secret
argument for a parameter declared public, a secret byte sent to an extern, and a signature with
labels where no policy is in force. A secret passed to a helper whose signature declares no labels
is checked through the helper's body, so its secret sum is accepted as secret and rejected as
public.

A call cites the derivation of its callee, which a `run_cmd` checks on the theorems. A helper that
reaches no extern is checked at every context label and may be called under a secret test, while
one that calls an extern may not. The checker is shown to catch a seeded hole in the call rule:
with `mp.flow.seedBug 2` it cites a callee's derivation under a context label above the callee's,
and the kernel rejects the derivation it builds.

Under `mp policy cpol constant_time .pub`, a comparison that reads every byte of a secret key is
accepted with `ctEq.ct_sound`, and one with an early exit is rejected.
-/

namespace Millipede.Tests.LabelsSig

open Millipede Millipede.Flow

set_option mp.autoSafe false
set_option mp.autoSpec false

mp extern "send" cSend (x : UInt64) : UInt64

/-- A confidentiality policy in which every extern is a public sink. -/
def cpol : Policy Conf where
  ext _ := ⟨.pub, .pub, .pub⟩
  endorse := []

/-- error: a signature with labels needs a policy in force; declare one with `mp policy` -/
#guard_msgs in
mp def early (x : Sec Conf.secret UInt64) : UInt64 := x

section
mp policy cpol

/-! ## Accepted -/

mp def addS (x : Sec .secret UInt64) (y : UInt64) : Sec .secret UInt64 := x +% y

mp def addP (x : UInt64) (y : UInt64) : UInt64 := x +% y

/-- The derivation of a function that reaches no extern holds at every context label. -/
example : ∀ (pc : Conf), Flows cpol none pc
    (.cons (.whole .pub) (.cons (.whole .secret) .nil)) addS.exp (.whole .secret) :=
  addS.flows

mp def twice (x : Sec .secret UInt64) : Sec .secret UInt64 := do
  let a := addS x 1
  addS a 2

mp def sendSum (a : UInt64) : UInt64 := do
  let b := addP a 1
  let _ := cSend b
  b

/-- A pure helper is called under a secret test. -/
mp def pickS (s : Sec .secret Bool) (x : UInt64) : Sec .secret UInt64 :=
  if s then addP x 1 else x

-- The callers' derivations cite their callees'.
open Lean in
run_cmd do
  let uses (n c : Name) : Elab.Command.CommandElabM Bool := do
    let some v := ((← getEnv).find? n).bind (·.value? (allowOpaque := true))
      | throwError "no {n}"
    return v.getUsedConstants.contains c
  for (n, c) in [(``twice.flows, ``addS.flows), (``sendSum.flows, ``addP.flows),
      (``pickS.flows, ``addP.flows), (``twice.flows, ``Flows.callAt)] do
    unless ← uses n c do throwError "`{n}` does not cite `{c}`"

/-! ## Rejected -/

/-- error: the result of `selfBad` has label Conf.secret when the function returns, above its declared label Conf.pub; the data comes from parameter `x` -/
#guard_msgs in
/-- Returns its secret parameter as a public result. -/
mp def selfBad (x : Sec .secret UInt64) : UInt64 := x

/-- A helper whose signature declares its parameter public. -/
mp def pubOnly (x : Sec .pub UInt64) : UInt64 := x

/-- error: the argument for parameter `x` of `pubOnly` has label Conf.secret, above its declared label Conf.pub; the data comes from parameter `x` -/
#guard_msgs in
/-- Passes a secret for a parameter declared public. -/
mp def leakArg (x : Sec .secret UInt64) : UInt64 := pubOnly x

/-- A secret passed to `addP`, whose signature declares no labels, is checked through its body. -/
mp def addSecret (x : Sec .secret UInt64) : Sec .secret UInt64 := addP x 1

/-- error: the result of `leakAdd` has label Conf.secret when the function returns, above its declared label Conf.pub; the data comes from parameter `x` -/
#guard_msgs in
/-- Returns as public the sum of a secret, through a helper without labels. -/
mp def leakAdd (x : Sec .secret UInt64) : UInt64 := addP x 1

/-- error: the extern "send" receives data labelled Conf.secret at its sink, which is labelled Conf.pub; the data comes from parameter `x` -/
#guard_msgs in
/-- Sends a secret. -/
mp def leakSend (x : Sec .secret UInt64) : UInt64 := do
  let _ := cSend x
  0

/-- error: the result of `leakTest` has label Conf.secret when the function returns, above its declared label Conf.pub; the data comes from parameter `s` -/
#guard_msgs in
/-- Picks a public value by a secret test. -/
mp def leakTest (s : Sec .secret Bool) (x : UInt64) : UInt64 := if s then x else 0

mp def sendY (y : UInt64) : UInt64 := cSend y

/-- error: the extern "send" is called under a test of data labelled Conf.secret, above its sink, which is labelled Conf.pub; the data comes from parameter `s` -/
#guard_msgs in
/-- Calls a helper that sends, under a secret test. -/
mp def sendUnder (s : Sec .secret Bool) : Sec .secret UInt64 := if s then sendY 1 else 0

/-! ## A seeded hole -/

/-- error: the kernel rejects the flow derivation that the checker built for `sendUnder'` -/
#guard_msgs in
set_option mp.flow.seedBug 2 in
mp def sendUnder' (s : Sec .secret Bool) : Sec .secret UInt64 := if s then sendY 1 else 0

end

/-! ## Constant time -/

section
mp policy cpol constant_time .pub

/-- Compares a secret key with a public one, reading every byte whatever the keys are. -/
mp def ctEq (a : &Sec .secret (Arr UInt8 16)) (b : &Arr UInt8 16) : Sec .secret Bool := do
  let mut d : UInt64 := 0
  for i in 0...<16 do
    d := d ||| (a[i].toUInt64 ^^^ b[i].toUInt64)
  d == 0

example := @ctEq.ct_sound

/-- error: in constant time, a test depends on data labelled Conf.secret, above the public label Conf.pub; the data comes from parameter `a` -/
#guard_msgs in
/-- Compares with an early exit, so the time it takes shows where the keys differ. -/
mp def leakyEq (a : &Sec .secret (Arr UInt8 16)) (b : &Arr UInt8 16) : Sec .secret Bool := do
  for i in 0...<16 do
    if a[i] != b[i] then return false
  return true
end

end Millipede.Tests.LabelsSig
