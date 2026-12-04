module

public import Millipede.Meta.MpDef
public import Millipede.Meta.EmitMod
meta import Millipede.Meta.MpDef
meta import Millipede.Meta.EmitMod

@[expose] public section

/-!
# Tests of the interfaces of `mp def`

Each `mp def` below gets `f.iface`, the interface that a module importing it knows. A function
without `ensures` also gets the default contract `f.dspec`, and its interface has the postcondition
`True`. The interface of `small`, whose `ensures` bounds its result, has that bound as its
postcondition, read at the result of a call: a call that returns 20 does not meet it.

`f.lsafe` holds for `mix`, which calls nothing, for `twist`, which calls `mix` twice and has
obligations that need nothing of the results, for the reference function `sum2`, and for `useAdd`,
which calls an instance of the generic `addN`. `quad`, whose `y * 4` needs the bound of `small`,
has `quad.safe` but no `quad.lsafe`, because the attempt that `mp def` makes does not yet use a
callee's postcondition.

The seeded bug `iface-post` gives every interface the default postcondition, and the check that
`small`'s interface rules out the result 20 catches it.
-/

namespace Millipede.Tests.IfaceGen

open Millipede Lean Meta

mp def mix (x : UInt64) : UInt64 := x *% 3 +% 7

mp def twist (x y : UInt64) : UInt64 := mix x +% mix y *% 5

mp def small (x : UInt64) ensures result < 16 : UInt64 := x % 16

mp def quad (x : UInt64) : UInt64 :=
  let y := small x
  y * 4

mp def sum2 (s : &[UInt64; 4]) requires 2 ≤ s.len.toNat : UInt64 := s[0] +% s[1] *% 2

section
variable (n : Nat)

mp def addN (x : UInt64) : UInt64 := do
  let mut c := x
  for _ in 0...<n do
    c := c +% 1
  c
end

mp def useAdd (x : UInt64) : UInt64 := addN (n := 3) x +% 1

example : MpDef.LSafe.Statement mix.lexp (fun env => env.wf) .nil := mix.lsafe
example : MpDef.LSafe.Statement twist.lexp (fun env => env.wf) (.cons mix.iface.post .nil) :=
  twist.lsafe
example := @sum2.lsafe
example := @useAdd.lsafe
example := @quad.safe
example := @mix.dspec

-- `quad` has no `quad.lsafe`.
run_meta do
  if (← getEnv).contains `Millipede.Tests.IfaceGen.quad.lsafe then throwError "quad.lsafe was generated: the attempt now uses callee posts, so turn this check into `example := @quad.lsafe`"

-- The interface of `small` rules out the result 20, and the interface of `mix` allows every
-- result.
example (w w' : World) : ¬ small.iface.post (.cons 3 .nil) w ((20 : UInt64), w') := by
  simp [small.iface]
example (w w' : World) (r : UInt64) : mix.iface.post (.cons 3 .nil) w (r, w') := by
  simp [mix.iface]

-- The symbol and declaration of an interface are those that `#mp_emit_mod` writes.
run_elab do
  let some e ← Millipede.Meta.ifaceEntryOf ``small.iface | throwError "no entry for small"
  unless e.name == "Millipede.Tests.IfaceGen.small" && e.decl.name == e.name do
    throwError "unexpected entry {repr e}"

-- The seeded bug `iface-post`: `smallM`'s interface allows the result 20.
#guard_msgs in
set_option mp.selftest.doMutant "iface-post" in
mp def smallM (x : UInt64) ensures result < 16 : UInt64 := x % 16

example (w w' : World) : smallM.iface.post (.cons 3 .nil) w ((20 : UInt64), w') := by
  simp [smallM.iface]

end Millipede.Tests.IfaceGen
