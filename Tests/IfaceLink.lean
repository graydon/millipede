module

public import Millipede.Link.HeadlineI
public import Tests.RefExport
import all Tests.RefExport
public import Tests.Sep.A
import all Tests.Sep.A

@[expose] public section

/-!
# One import of a reference export, by interface

The module `libI` exports `bump` of Tests/RefExport.lean, which adds 5 to the word its `&mut`
parameter refers to, and publishes an interface whose postcondition says so. The module `useI`
imports `bump` by that interface alone. The two sources fit together (`linkSrc`): the import
resolves to the export, and the export meets its interface, which `bump.close_eq` and the meaning
of `bump.exp` give, and the export runs within the charge and stack that the interface declares,
which are its body's static cost and stack bytes. With a postcondition of `x + 6` in place of
`x + 5`, `bump_meets` and `use_bump` fail, and so does `bump_meets` with a declared charge one step
short of the body's static cost. At the link's meaning, then, `useI`'s import of `bump` leaves its referent
5 larger (`use_bump`), and a compiled part of `libI` that realizes its export gives `useI` a
machine import that meets `bump`'s interface at that meaning (`use_bump_imp`). The interface hands
the referent's final value back in place, at the address the caller lent, and returns no words.

`useI` also holds a root that bumps its state through the import at every step, and the root meets
`RootOfI` with the program `bumpProg`, which runs `bump`'s body in place of the call
(`bumpRoot_of`): the root charges the call `bump`'s declared charge and stack, which are its body's.
With a declared stack 8 bytes larger, the root's stack bound exceeds the program's and `bumpRoot_of`
fails.

A caller by interface may need the postcondition for its own obligations. `useBumpBody` divides by
the change that `bump` makes to its referent, and it meets its obligations at every meaning of the
import that meets `bump`'s postcondition (`useBump_lsafe`), because that postcondition holds at
every world, exited ones included.
-/

namespace Millipede.Tests.IfaceLink

open Millipede Millipede.Comp.X64 Millipede.Tests.RefExport

/-- The Core signature of `bump`: one word, and the pair of no result and the word's final value. -/
def bumpSig : FSig := ⟨[.u64], .pair .unit (.tup [.u64]), fun _ => True⟩

/-- `bump`'s postcondition: the world is unchanged and the referent's final value is 5 more. -/
def bumpPost : Env bumpSig.params → World → bumpSig.ret.carrier × World → Prop
  | .cons x .nil, w, r => r.2 = w ∧ r.1.2.1 = x + 5

/-- The interface `libI` publishes for `bump`, with its `&mut` parameter passed by address. Its
declared charge is the static cost of `bump`'s body, and its declared stack the bytes of one call
of that body. -/
def bumpDecl : IfaceDecl where
  name := "bump"
  fsig := bumpSig
  post := bumpPost
  conv := ⟨[.ref true], [8], RetWay.ofRef .unit, 0⟩
  decl := ⟨"Millipede.Tests.RefExport.bump", 0⟩
  cost := some (.const (bump.lexp.cost Millipede.X64.costModel .nil (Hb.of true)))
  stack := some (.const (Exp.callStack (s := bumpSig) x64Linux.frameModel .nil bump.lexp))
  ceil := bump.lexp.cost Millipede.X64.costModel .nil (Hb.of true)
  stackCeil := Exp.callStack (s := bumpSig) x64Linux.frameModel .nil bump.lexp

/-- `bump`'s interface with the split of its Core result into no result and the final value. -/
def bumpConv : IfaceConv := IfaceConv.ofRef bumpDecl (.mut .nil) rfl

/-- The module that implements and exports `bump`. -/
def libI : ModSrcI where
  name := "lib"
  imports := []
  ownSigs := [bumpSig]
  own := .cons .nil "bump" bumpSig .nil bump.lexp
  exports := [⟨bumpConv, .here⟩]
  root := none
  cImports := []
  decls := []
  stubs := .nil

/-- A reactor step that bumps the root through the import of `bump` and hands the bumped root back
in place. -/
def bumpStep : Exp [bumpSig] [.u64] .u64 :=
  .callRef .here (.mut (.var .here) .nil) (.atom (.var (.there .here)))

/-- The memory lowering accepts `bumpStep`, whose call of the import `bump` lowers to a call of
`bump`'s symbol by the convention of its interface, which pushes the frame of that convention. -/
example : bumpStep.memOk = true := by decide

example : Lin.Stmt.callBytes Millipede.X64.frameModel
    (Flat.lowerM bumpStep (.whole 0) ⟨[.own 0], 8, 0⟩ [⟨"bump", bumpConv.decl.conv⟩]) =
      Millipede.X64.frameModel.frame (Flat.sigFrame bumpConv.decl.conv [.u64] .unit) := by decide

/-- The root of `useI`: it starts at 0, and each step bumps it by calling the import. -/
def bumpRoot : LibRootI [bumpSig] := ⟨.u64, .atom (.lit 0), bumpStep⟩

/-- The module that imports `bump` by its interface alone, with a root that calls it. -/
def useI : ModSrcI where
  name := "use"
  imports := [bumpConv]
  ownSigs := IfaceConv.sigs [bumpConv]
  own := .nil
  exports := []
  root := some bumpRoot
  cImports := []
  decls := []
  stubs := .cons (.val ((), (0, ()))) .nil

/-- An environment of no functions is the empty one. -/
theorem nil_eq (a : FEnv []) : a = .nil := by cases a; rfl

/-- `libI`'s export of `bump` meets its interface. Its member means what `bump.exp` means, by
`bump.close_eq`, and that meaning, which kernel reduction computes, meets the postcondition. Its body's run takes at most the body's static cost (`Exp.exec_steps_le`), which is the declared charge,
and its stack bytes are the declared bytes. -/
theorem bump_meets : ExportIfaceOk libI ⟨bumpConv, .here⟩ := by
  refine ExportIfaceOk.of_closed _ bump.exp (fun oracle calleeSems => ?_) (fun oracle env w _ => ?_)
    ⟨_, rfl, fun oracle calleeSems _ env w _ => Nat.le_trans (Exp.exec_steps_le _ _ _ _ _) ?_⟩ ?_
  · -- the member is `bump.lexp` under the meaning of `bump.closure`'s no callees
    funext env w
    refine Eq.trans ?_ ((congrArg (fun e => e.denote oracle .nil env w) bump.close_eq).symm.trans
      (Exp.close_denote oracle bump.closure bump.lexp env w)).symm
    rw [nil_eq (bump.closure.sem oracle)]
    rfl
  · cases env with
    | cons x rest =>
      cases rest
      show bumpPost (.cons x .nil) w _
      simp only [bumpPost]; exact ⟨rfl, rfl⟩
  · simp [IfaceDecl.callCost, bumpConv, bumpDecl, IfaceConv.ofRef, CostExp.evalArgs] <;> exact Nat.le_refl _
  · decide

/-- The two modules fit together: `useI`'s import resolves to `libI`'s export, whose interface is
the import's, the export meets its interface, and `bump`'s body meets its obligations by
`bump.lsafe`, which `mp def` proves. -/
theorem linkSrc : LinkSrcI [libI, useI] where
  resolves i hi x hx := by
    match i, hi with
    | 0, _ => simp [libI] at hx
    | 1, _ =>
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, useI, List.mem_singleton] at hx
      subst hx
      exact ⟨0, by decide, ⟨bumpConv, .here⟩, List.mem_singleton_self _, IfaceDecl.Implies.refl _, rfl⟩
  meets m hm e he := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · obtain rfl := List.mem_singleton.1 he
      exact bump_meets
    · exact absurd he List.not_mem_nil
  ownSafe m hm calleeSems _ := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    intro s n B hB oracle env w hwf _
    rcases hm with rfl | rfl
    · -- `libI`'s one body is `bump`'s, whose obligations `mp def` proves
      cases n with
      | here =>
        cases hB
        rw [nil_eq (FEnv.pull _ _)]
        exact bump.lsafe oracle .nil ⟨FEnv.halts_nil, fun m => nomatch m⟩ env w ⟨hwf, trivial⟩
      | there n => nomatch n
    · simp [useI, FLib.body] at hB

/-- At the link's meaning, `useI`'s import of `bump`, called from any world, leaves its
referent 5 larger and the world unchanged. It is `bump`'s postcondition, which the link's meaning
meets (`linkSems_meets`). -/
theorem use_bump (oracle : Oracle) (x : UInt64) (w : World) :
    let r := (linkSems linkSrc 1 (by decide) oracle).get .here (.cons x .nil) w
    r.2 = w ∧ r.1.2.1 = x + 5 := by
  have h := (linkSems_meets linkSrc 1 (by decide) oracle).2 .here (.cons x .nil) w trivial
  exact h

/-- A compiled part `P` of `libI` that realizes `bump` at `libI`'s meaning gives `useI` a machine
import of `bump` that meets `bump`'s interface at the link's meaning, when `useI`'s machine imports
hold `P`'s exports. This is the per-import step of the link, from `LinkMeaning.impsIface`. -/
theorem use_bump_imp (P : Part) (libImps imps : List Export)
    (hR : ExportRealizes P libImps bumpConv fun oracle => (libI.own.sem oracle .nil).get .here)
    (hsub : ∀ ex ∈ (moduleOf P libImps).exps, ex ∈ imps) (k : Nat) :
    ImpsIface k imps useI.imports (linkSems linkSrc 1 (by decide)) := by
  refine LinkMeaning.impsIface (linkSems_meaning linkSrc) 1 (by decide) (fun _ _ => P) (fun _ => libImps)
    (fun j hj e he => ?_) imps (fun j hj => ?_) k
  · obtain rfl : j = 0 := by omega
    obtain rfl := List.mem_singleton.1 he
    have hs : ∀ oracle, linkSems linkSrc 0 (by decide) oracle = .nil := fun oracle => nil_eq _
    simpa only [hs, List.getElem_cons_zero] using hR
  · obtain rfl : j = 0 := by omega
    exact hsub

/-- A caller of `bump` by its interface: it copies `x` to `y`, bumps `y` through the import and
divides 100 by `y - x`, whose divisor is nonzero only because of `bump`'s postcondition. -/
def useBumpBody : Exp [bumpSig] [.u64] .u64 :=
  .let_ (.atom (.var .here))
    (.callRef .here (.mut (.var .here) .nil)
      (.let_ (.prim .sub (.cons (.var (.there .here)) (.cons (.var (.there (.there .here))) .nil)))
        (.prim .udivNz (.cons (.lit 100) (.cons (.var .here) .nil)))))

/-- `useBumpBody` meets its obligations at every meaning of `useI`'s import that meets `bump`'s
postcondition, from every world. The divisor `y - x` is `(x + 5) - x`, which is 5 by the
postcondition at the call's world, whether or not that world has exited. -/
theorem useBump_lsafe : MpDef.LSafe.Statement useBumpBody (fun _ => True) useI.posts := by
  intro oracle calleeSems hM env w _
  cases env with
  | cons x rest =>
    cases rest
    -- the postcondition of the call that `useBumpBody` makes, at its world
    have h : bumpPost (.cons x .nil) w (calleeSems.get .here (.cons x .nil) w) :=
      hM.2 .here (.cons x .nil) w trivial
    simp only [bumpPost] at h
    -- the divisor is `(x + 5) - x`
    simp [useBumpBody, Exp.safe, Exp.denote, RArgs.ok, Place.ok, RArgs.denote, RArgs.writeBack, Place.set,
      Place.get, Args.denote, Atom.denote, Prim.ok, Prim.denote]
    show ¬ ((calleeSems.get .here (.cons x .nil) w).1.2.1 - x = 0)
    rw [h.2]
    rw [UInt64.add_comm, UInt64.add_sub_cancel]
    decide


/-! ## A root that calls an import -/

/-- The program that `useI`'s root is in the link: its step runs `bump`'s body in place of the call. -/
def bumpProg : Program where
  State := .u64
  init := .atom (.lit 0)
  step := .callRefB "bump" (fun _ => True) bump.lexp (.mut (.var .here) .nil)
    (.atom (.var (.there .here)))

/-- `bump`'s body leaves the world unchanged, which its postcondition says (`bump_meets`). -/
theorem bump_world (oracle : Oracle) (env : Env bumpSig.params) (w : World) :
    (bump.lexp.denote oracle .nil env w).2 = w := by
  cases env with
  | cons x rest =>
    cases rest
    exact (bump_meets.meets oracle .nil ⟨trivial, fun m => nomatch m⟩).post (.cons x .nil) w trivial |>.1

/-- `bumpProg` never changes the world, because `bump`'s body does not. -/
theorem bumpProg_world (oracle : Oracle) : ∀ n, (bumpProg.run oracle n).world = World.init
  | 0 => rfl
  | n + 1 => by
    simp only [Program.run, bumpProg, Exp.denote, RunState.ofPair]
    erw [bump_world]
    exact bumpProg_world oracle n

/-- `useI`'s root never changes the world at a meaning of `bump` that meets its postcondition. -/
theorem bumpRoot_world (oracle : Oracle) (sems : FEnv [bumpSig]) (hM : sems.Meets useI.posts) :
    ∀ n, (bumpRoot.run oracle sems n).world = World.init
  | 0 => rfl
  | n + 1 => by
    -- the call leaves the world as it was, by `bump`'s postcondition
    have h : ∀ (a : Env bumpSig.params) w, (sems.get .here a w).2 = w := fun a w => by
      cases a with
      | cons x rest => cases rest; exact (hM.2 .here (.cons x .nil) w trivial).1
    simp only [LibRootI.run, bumpRoot, bumpStep, Exp.denote, RunState.ofPair]
    erw [h]
    exact bumpRoot_world oracle sems hM n

/-- `useI`'s root, which calls `bump` by its interface, is `bumpProg` at every meaning of the link:
both have no events, the root's step bound, which charges the call `bump`'s declared charge, is
`bumpProg`'s, which charges `bump`'s body, and so is its stack bound. So the headline
`modulesI_sound` applies to a root that calls an import. -/
theorem bumpRoot_of : RootOfI [libI, useI] bumpProg where
  last := ⟨1, by decide, bumpRoot, rfl, rfl, fun S _ hM => ⟨{
    events := fun oracle => funext fun n => by
      show (bumpProg.run oracle n).world.events = (bumpRoot.run oracle (S 1 _ oracle) n).world.events
      rw [bumpProg_world, bumpRoot_world oracle _ (hM 1 (by decide) oracle)]
    cost := fun k oracle => by
      cases k <;> simp only [LibRootI.stepCost, Program.stepCost] <;> decide
    stack := by decide }, fun oracle => ⟨Exp.safe_of_total oracle _ (by decide) _ _, fun n => by
      simp [bumpRoot, bumpStep, Exp.safe, RArgs.ok, Place.ok]⟩⟩⟩
  safe := fun oracle => ⟨trivial, fun n => by
    refine ⟨by simp [RArgs.ok, Place.ok], trivial, fun env' w' _ => Exp.safe_of_total oracle _ (by decide) _ _,
      Exp.safe_of_total oracle _ (by decide) _ _⟩⟩

/-! ## The stack of an `mp def` export -/

/-- The module of `mix` from Tests/Sep/A.lean alone, which exports it with the interface that
`mp def` gives it. -/
noncomputable def mixMod : ModSrcI where
  name := "mix"
  imports := []
  ownSigs := [Sep.A.mix.iface.fsig]
  own := .cons .nil "mix" Sep.A.mix.iface.fsig .nil Sep.A.mix.lexp
  exports := [⟨.ofValue Sep.A.mix.iface, .here⟩]
  root := none
  cImports := []
  decls := []
  stubs := .nil

/-- The stack bytes that the link counts for a call of `mix` are within the stack ceiling of its
interface, by the fact `mix.callStack_le` that `mp def` proves: the link counts `Exp.callStack` of
`mix`'s term, which is what `mp def` rounds up to `mix.callStack`. -/
theorem mix_stack : mixMod.stacks.get .here ≤ (IfaceConv.ofValue Sep.A.mix.iface).decl.stackCeil :=
  Sep.A.mix.callStack_le

end Millipede.Tests.IfaceLink
