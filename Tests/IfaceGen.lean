module

public import Millipede.Meta.MpDef
public import Millipede.Meta.EmitMod
public import Millipede.Meta.Cost
public import Millipede.Compile.LowerSig
meta import Millipede.Meta.MpDef
meta import Millipede.Meta.EmitMod
meta import Millipede.Meta.Cost

@[expose] public section

/-!
# Tests of the interfaces of `mp def`

Each `mp def` below gets `f.iface`, the interface that a module importing it knows. A function
without `ensures` also gets the default contract `f.dspec`, and its interface has the postcondition
`True`. The interface of `small`, whose `ensures` bounds its result, has that bound as its
postcondition, read at the result of a call: a call that returns 20 does not meet it.

`f.lsafe` holds for `mix`, which calls nothing, for `twist`, which calls `mix` twice and has
obligations that need nothing of the results, for the reference function `sum2`, for `useAdd`,
which calls an instance of the generic `addN`, and for `quad`, whose `y * 4` needs the bound that
`small`'s interface gives its result.

The interface of a function also bounds the steps and the stack bytes of one call. `mp def` infers
both from the function's term, with each callee counted by its own interface, and a bound written
with `mp cost` before the function replaces the inferred one at the arguments.

A caller defined before its callee's contract is proved, while the callee has no interface yet, is
refused with the callee named, since it would otherwise get no bounds.

The seeded bug `iface-post` gives every interface the default postcondition, and the check that
`small`'s interface rules out the result 20 catches it, as does `quadM`, which then has no `lsafe`.
The seeded bug `iface-cost` charges a call less than its static cost, which the comparison with the
static cost catches.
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
example := @quad.lsafe
example := @mix.dspec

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

-- Without the bound of `smallM`, `quadM`'s `y * 4` may overflow, and `quadM` has no `lsafe`.
set_option mp.autoSafe false in
mp def quadM (x : UInt64) : UInt64 :=
  let y := smallM x
  y * 4

run_meta do
  if (← getEnv).contains `Millipede.Tests.IfaceGen.quadM.lsafe then
    throwError "quadM.lsafe holds without the bound of smallM"

-- The inferred bounds: each call of `mix` is charged at least the static cost of its term, and a
-- call of `quad` at least the static cost of its term with `small` charged its own ceiling. The
-- interfaces carry the ceilings as constants.
example : mix.lexp.cost X64.costModel .nil .copy ≤ mix.callCost.ceil := by decide
example : quad.lexp.cost X64.costModel (.cons small.callCost .nil) .copy ≤ quad.callCost.ceil := by
  decide
example : quad.iface.cost = some (.const quad.callCost.ceil) ∧
    quad.iface.stack = some (.const quad.callStack) := ⟨rfl, rfl⟩
example : twist.callStack > mix.callStack := by decide
example : quad.iface.ceil = quad.callCost.ceil ∧ quad.iface.stackCeil = quad.callStack := ⟨rfl, rfl⟩
example : Exp.callStack (s := ⟨[.u64], .u64, fun _ => True⟩) X64.frameModel .nil mix.lexp ≤ mix.callStack :=
  mix.callStack_le

-- A function's own block in `Exp.callStack` is at least its compiled frame's own block, which
-- includes the result bytes: for a function returning two words, the bytes of the result count.
mp def pairFn : UInt64 × UInt64 := ⟨1, 1⟩

example : (Flat.fnFrameSig (SigConv.ofTypes [] (.pair .u64 .u64)) pairFn.lexp).data ≤
    Exp.ownBlock (s := ⟨[], .pair .u64 .u64, fun _ => True⟩) pairFn.lexp := by decide

-- The seeded bug: a block without the result bytes (`ret.size`) is below the compiled frame's, so
-- the comparison above catches it.
example : ¬ (Flat.fnFrameSig (SigConv.ofTypes [] (.pair .u64 .u64)) pairFn.lexp).data ≤
    8 * ((8 * 0 + 8 + pairFn.lexp.ownData + 7) / 8) := by decide

-- The seeded bug `iface-cost` charges a call of `mixC` one step less than its static cost.
#guard_msgs in
set_option mp.selftest.doMutant "iface-cost" in
mp def mixC (x : UInt64) : UInt64 := x *% 3 +% 7

example : mixC.callCost.ceil < mixC.lexp.cost X64.costModel .nil .copy := by decide

-- A bound written before the function is its interface bound, read at the arguments.
mp cost addW ≤ 200 + 3 * x := by mp_cost_static

mp def addW (x : UInt64) : UInt64 := x +% 1

example := @addW.cost
example : addW.iface.cost = some (.add (.const 200) (.mul (.const 3) (.word 0 "x"))) := rfl
example : addW.callCost.atArgs (.cons 5 .nil) = 215 := by decide
example : addW.iface.callCost.atArgs (.cons 5 .nil) = 215 ∧ addW.iface.ceil = addW.callCost.ceil := by
  decide

-- A bound below the static cost is not proved.
mp cost addBad ≤ 1 + x := by mp_cost_static

/--
error: Tactic `decide` proved that the proposition
  Exp.cost X64.costModel CostEnv.nil Hb.copy addBad.exp ≤
    CostExp.floorAt [Ty.u64] ((CostExp.const 1).add (CostExp.word 0 "x"))
is false
---
error: mp cost: `Millipede.Tests.IfaceGen.addBad.cost` is not proved
-/
#guard_msgs in
mp def addBad (x : UInt64) : UInt64 := x +% 1

-- A bound that is not linear in the arguments is refused.
mp cost addSq ≤ 200 + x * x := by mp_cost_static

/-- error: an interface bound is linear in the arguments: every product has a factor that names no argument -/
#guard_msgs in
mp def addSq (x : UInt64) : UInt64 := x +% 1

run_meta do
  for f in [`addBad, `addSq] do
    if (← getEnv).contains (`Millipede.Tests.IfaceGen ++ f ++ `cost) then
      throwError "{f}.cost was proved"

-- A function whose `ensures` is proved later in the file has no interface yet, so a caller defined
-- before the proof is refused with the callee named.
set_option mp.autoSpec false in
mp def later (x : UInt64) ensures result < 16 : UInt64 := x % 16

/-- error: `early` calls `Millipede.Tests.IfaceGen.later`, which has no interface yet, so `early` would get no bounds: prove the contract of `Millipede.Tests.IfaceGen.later` (`mp prove Millipede.Tests.IfaceGen.later.spec`) before `early` is defined -/
#guard_msgs in
mp def early (x : UInt64) : UInt64 := later x +% 1

end Millipede.Tests.IfaceGen
