module

public import Tests.Hoist
public import Tests.Differential.Main
meta import Tests.Hoist
meta import Tests.Differential.Main

@[expose] public section

/-!
# Tests of the slot-resident binders found in one pass

`Exp.sbFast` finds the answer of `Exp.slotBind` at every binder of a term in one pass, and the
lowering reads the answers from its tree instead of asking `slotBind`, which walks the binder's
scope. This suite checks three things.

On every program of the registry and every function of the differential suite, the tree of the
pass is the tree of `slotBind` asked at each binder, and the lowering with the tree is the lowering
`Flat.lowerM`.

A function of `n` nested `let`s is lowered in time about proportional to `n`. The chain of 16,000
`let`s here is lowered and checked within 20 seconds, where asking `slotBind` at each binder takes
minutes.

The tree matters: the lowering with a tree that says no binder is slot-resident differs from
`Flat.lowerM` on the chain, whose binders are all slot-resident, so a pass that got the answers
wrong would fail the equality.
-/

namespace Millipede.Tests.SlotBind

open Millipede Millipede.Flat Millipede.Tests.Differential

/-- The tree of `slotBind` asked at each binder, as `Exp.sbt` states it. -/
def naive : {varTypes : List Ty} → {t : Ty} → Exp [] varTypes t → SBT
  | _, _, .let_ e₁ e₂ => .node [e₂.slotBind] [naive e₁, naive e₂]
  | _, _, .ite _ e₁ e₂ => .node [] [naive e₁, naive e₂]
  | _, _, .match_ _ eE eO => .node [eE.slotBind, eO.slotBind] [naive eE, naive eO]
  | _, _, .extMut _ _ k => .node [k.slotBind] [naive k]
  | _, _, .assign _ _ k => .node [] [naive k]
  | _, _, .case _ _ eP eQ => .node [eP.slotBind, eQ.slotBind] [naive eP, naive eQ]
  | _, _, .put _ _ _ k => .node [] [naive k]
  | _, _, .take (dflt := _) _ _ k => .node [k.slotBind] [naive k]
  | _, _, .borrowShr _ body k => .node [] [naive body, naive k]
  | _, _, .borrowMut _ body k => .node [] [naive body, naive k]
  | _, _, .callRefB _ _ _ _ k => .node [] [naive k]
  | _, _, .loop _ _ _ c body k => .node [] [naive c, naive body, naive k]
  | _, _, _ => .node [] []

/-- Equality of trees. -/
partial def SBT.beq : SBT → SBT → Bool
  | .node bs cs, .node bs' cs' =>
    bs == bs' && cs.length == cs'.length && (cs.zip cs').all fun (a, b) => SBT.beq a b

/-- The pass and the lowering with its tree agree with `slotBind` and `Flat.lowerM` on a term. -/
def agrees {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t) (tm : Tl) (locs : List Loc) (n d : Nat) : Bool :=
  SBT.beq e.sbFast (naive e) && lowerMA e e.sbFast tm ⟨locs, n, d⟩ (slotsIn locs) == lowerM e tm ⟨locs, n, d⟩

/-- Both bodies of a program, lowered as `lowerProg` lowers them. -/
def agreesP (p : Program) : Bool :=
  agrees p.init .none [] p.State.size 0 && agrees p.step .none [.own 0] (2 * p.State.size) p.State.size

#guard Examples.registry.all fun e => agreesP e.prog
#guard allFuncs.all fun f => agreesP f.program

/-- A chain of `n` lets, each adding a constant to the previous binder, ending with the last. -/
def chain : (n : Nat) → (varTypes : List Ty) → Exp [] (Ty.u64 :: varTypes) Ty.u64
  | 0, _ => .atom (.var .here)
  | n + 1, varTypes =>
    .let_ (.prim .add (.cons (.var .here) (.cons (.lit (t := Ty.u64) (UInt64.ofNat (n % 7 + 1))) .nil)))
      (chain n (Ty.u64 :: varTypes))

/-- A program whose step is the chain of `n` lets. -/
def chainProg (n : Nat) : Program := ⟨Ty.u64, .atom (.lit (t := Ty.u64) 0), chain n []⟩

#guard agreesP (chainProg 300)

-- a tree that says no binder is slot-resident gives other code
#guard lowerMA (chainProg 300).step (.node [] []) .none ⟨[.own 0], 16, 8⟩ 0 !=
  lowerM (chainProg 300).step .none ⟨[.own 0], 16, 8⟩

-- 16,000 lets are checked, lowered inline and through the table within 20 seconds
#eval show IO Unit from do
  let p := chainProg 16000
  let t0 ← IO.monoMsNow
  unless Compile.checks p do throw (IO.userError "the chain fails the checks")
  let a := (Flat.lower p).map Flat.hoist
  let b := Flat.lowerTab [] p
  unless a == b do throw (IO.userError "the two lowerings differ")
  let dt := (← IO.monoMsNow) - t0
  unless dt < 20000 do throw (IO.userError s!"16000 lets took {dt} ms")

end Millipede.Tests.SlotBind
