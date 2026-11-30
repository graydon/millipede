module

public import Millipede.Meta.MpDef
public import Millipede.Meta.Reach
meta import Millipede.Meta.MpDef
meta import Millipede.Meta.Reach

@[expose] public section

/-!
# Tests of root invariants across callees with contracts about events

The conjuncts of an event contract that name no events, its state part, are also proved of a run
from a halted world, as `f.halt`, so `f.spec` gives them to a caller after a callee that may have
exited. A root invariant of a program whose step has an event contract is then carried from the
contract, without the body of the step.

* `bump` writes a line and increments a counter below 3. Its contract states the event and that
  the counter stays at most 3, and `bump.halt` is proved automatically.
* `capStep` calls `bump` or exits. Its state part `c' ≤ 3` follows from that of `bump` from a
  halted world, and `capP.inv_step` and `capP.safe` follow from the contract of `capStep`.
* The contract of `bumpH` needs a lemma that `grind` is not given. `mp prove bumpH.spec` proves
  it from live worlds, keeps it as `bumpH.live` and leaves `bumpH.HaltGoal`, and
  `mp prove bumpH.halt` then adds `bumpH.spec`.

Seeded bug, checked by hand: with `statePart` returning `none`, so that `f.spec` says nothing of
the result of a run from a halted world, `capP.inv_step` is not proved and this file fails.
-/

namespace Millipede.Tests.EventInv
open Millipede Std.WP

set_option experimental.vcgen true

mp extern "write" sysWrite (fd : UInt64) (buf : Bytes) : UInt64
mp extern noreturn "exit" sysExit (code : UInt64) : UInt64

/-- The bytes of `hi\n`. -/
def msg : List UInt8 := [104, 105, 10]

/-- The call `write(1, "hi\n")`. -/
def writeCall : Call := ⟨"write", [1], [msg], []⟩

mp def greet ensures events = [writeCall.event (oracle.answer history writeCall)] ∧ exited = false
    : Unit :=
  let _w := sysWrite 1 "hi\n"
  ()

mp def bump (c : &mut UInt64) requires c < 3
    ensures c' ≤ 3 ∧ events = [writeCall.event (oracle.answer history writeCall)] ∧ exited = false
    : Unit := do
  let _g := greet
  c := c + 1

/-- The state part of `bump`, from a halted world. -/
example : ∀ oracle c, ⦃fun w => c < 3 ∧ w.halted = true⦄ bump oracle c ⦃fun r _ => r.2.1 ≤ 3⦄ := bump.halt

mp def capStep (c : &mut UInt64) requires c ≤ 3 ensures c' ≤ 3 ∧ events.length = 1 : Unit := do
  if c < 3 then bump (&mut c)
  else
    let _x := sysExit 0

mp def capInit : UInt64 := 0

mp program capP (root : UInt64) init capInit step capStep invariant fun c => c ≤ 3

example : capP.Safe := capP.safe
example : ∀ oracle n, capP.invariant (capP.run oracle n).root := capP.inv

/-- A bound that `grind` does not see without the lemma below. -/
def Small (c : UInt64) : Prop := c.toNat * c.toNat ≤ 9

theorem small_of_le {c : UInt64} (h : c.toNat ≤ 3) : Small c :=
  Nat.le_trans (Nat.mul_le_mul h h) (by decide)

#guard_msgs (drop info) in
set_option mp.unfoldPreds false in
mp def bumpH (c : &mut UInt64) requires c < 3
    ensures Small c' ∧ events = [writeCall.event (oracle.answer history writeCall)] ∧ exited = false
    : Unit := do
  let _g := greet
  c := c + 1

/--
info: the contract of `bumpH` holds from live worlds, but the conjuncts that name no events were not proved of a run from a halted world, which a caller needs after a callee that may have exited; prove them with `mp prove bumpH.halt := …` (the goal is `bumpH.HaltGoal`); left:
(the proof is incomplete)
-/
#guard_msgs in
mp prove bumpH.spec := by
  intro oracle c Q; vcgen [bumpH]
  all_goals (repeat' (first | (refine ⟨?_, ?_⟩) | mp_world_branch | intro _ |
    ((try simp only [binderNameHint]); vcgen [bumpH])))
  all_goals (try simp_all)
  all_goals (rename_i hq _ _; exact hq.2 _ _ _ (small_of_le (by grind)))

example := @bumpH.live

mp prove bumpH.halt := by
  intro oracle c; vcgen [bumpH]
  refine ⟨fun h => by simp_all, fun _ _ => ?_⟩
  simp only [binderNameHint]; vcgen; exact small_of_le (by grind)

example := @bumpH.spec

end Millipede.Tests.EventInv
