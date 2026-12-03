module

public import Millipede.Compile.Lower
public import Millipede.Core.SiteFacts

@[expose] public section

/-!
# Functions with reference parameters, seen alone

A call with reference parameters, `callRefB name req body args k`, passes each `&p` and `&mut p`
argument as an address, and the callee hands its `&mut` parameters back in place and returns only
its declared result. The Core type of `body` is `pair r (tup os)`, the result followed by the updated
values of the `&mut` parameters, because the value semantics has no pointers. A function viewed
alone, without a call site, must keep this convention, so it needs the modes of its parameters as
well as its body. `RefDef` is that view: a function's name, body and parameter modes.

`RModes ps os` lists one mode per parameter, as `RArgs` does without the argument atoms and places,
and `RArgs.rmodes` forgets the atoms and places of a call's arguments. The callee's side of the
lowering of a reference call depends on the arguments only through their modes: the parameter
locations `rlocs`, the parameter bytes `RArgs.frame`, the in-place components `RArgs.comps` of the
tail mode `callTl`, and the frame `callRefFrame`. Each of these is therefore equal at any two
argument lists with the same modes (`rlocs_congr`, `callTl_congr`, `callRefFrame_congr`), and in
particular equal to its value at `varRArgs modes`, the arguments that pass the function's own
parameters. `Exp.refCalls` lists the reference call sites of a term as `RefDef`s, and each of them
is a function that `Exp.calls` lists (`Exp.refCalls_toFnDef_mem`).
-/

namespace Millipede

/-- The modes of a function's parameters, one per parameter type in `ps`, where `os` lists the
types of the `&mut` parameters in order. This is data. -/
inductive RModes : List Ty → List Ty → Type 1 where
  | nil : RModes [] []
  /-- an owned parameter -/
  | own {t : Ty} {ps os : List Ty} : RModes ps os → RModes (t :: ps) os
  /-- a shared reference parameter `&t` -/
  | shr {t : Ty} {ps os : List Ty} : RModes ps os → RModes (t :: ps) os
  /-- a mutable reference parameter `&mut t` -/
  | mut {t : Ty} {ps os : List Ty} : RModes ps os → RModes (t :: ps) (t :: os)
deriving DecidableEq

/-- The modes of the parameters, in order. -/
def RModes.kinds : {ps os : List Ty} → RModes ps os → List Mode
  | _, _, .nil => []
  | _, _, .own m => .own :: m.kinds
  | _, _, .shr m => .shr :: m.kinds
  | _, _, .mut m => .mut :: m.kinds

/-- The modes of a call's arguments, without their atoms and places. -/
def RArgs.rmodes {varTypes : List Ty} : {ps os : List Ty} → RArgs varTypes ps os → RModes ps os
  | _, _, .nil => .nil
  | _, _, .own _ as => .own as.rmodes
  | _, _, .shr _ as => .shr as.rmodes
  | _, _, .mut _ as => .mut as.rmodes

/-- The arguments that pass the parameters `ps` themselves, in scope `varTypes` through the
embedding `emb` of the parameters: each parameter is passed in its mode as the variable that `emb`
gives for it. -/
def varRArgsF {varTypes : List Ty} : {ps os : List Ty} → (emb : {t : Ty} → Mem t ps → Mem t varTypes) →
    RModes ps os → RArgs varTypes ps os
  | _, _, _, .nil => .nil
  | _, _, emb, .own m => .own (.var (emb .here)) (varRArgsF (fun x => emb (.there x)) m)
  | _, _, emb, .shr m => .shr (.var (emb .here)) (varRArgsF (fun x => emb (.there x)) m)
  | _, _, emb, .mut m => .mut (.var (emb .here)) (varRArgsF (fun x => emb (.there x)) m)

/-- The arguments of a function's call of itself with its own parameters, in the function's own
scope: parameter `i` is passed in its mode as variable `i`. -/
def varRArgs {ps os : List Ty} (modes : RModes ps os) : RArgs ps ps os := varRArgsF id modes

theorem varRArgsF_rmodes {varTypes : List Ty} : {ps os : List Ty} →
    (emb : {t : Ty} → Mem t ps → Mem t varTypes) → (m : RModes ps os) → (varRArgsF emb m).rmodes = m
  | _, _, _, .nil => rfl
  | _, _, emb, .own m => by simp [varRArgsF, RArgs.rmodes, varRArgsF_rmodes _ m]
  | _, _, emb, .shr m => by simp [varRArgsF, RArgs.rmodes, varRArgsF_rmodes _ m]
  | _, _, emb, .mut m => by simp [varRArgsF, RArgs.rmodes, varRArgsF_rmodes _ m]

/-- The arguments that pass a function's own parameters have the function's modes. -/
@[simp] theorem varRArgs_rmodes {ps os : List Ty} (m : RModes ps os) : (varRArgs m).rmodes = m :=
  varRArgsF_rmodes _ m

/-! ## The callee's layout depends on the arguments only through their modes -/

section Congr
open Flat

variable {v₁ v₂ : List Ty}

/-- The parameter locations of a reference call depend on the arguments only through their modes.
-/
theorem RArgs.locs_congr (wq : Nat → Bool) : {ps os : List Ty} → (a : RArgs v₁ ps os) →
    (b : RArgs v₂ ps os) → a.rmodes = b.rmodes → ∀ o j, a.locs wq o j = b.locs wq o j
  | _, _, .nil, .nil, _, _, _ => rfl
  | _, _, .own _ a, .own _ b, h, o, j => by
    simp only [RArgs.rmodes, RModes.own.injEq] at h; simp [RArgs.locs, RArgs.locs_congr wq a b h]
  | _, _, .shr _ a, .shr _ b, h, o, j => by
    simp only [RArgs.rmodes, RModes.shr.injEq] at h; simp [RArgs.locs, RArgs.locs_congr wq a b h]
  | _, _, .mut _ a, .mut _ b, h, o, j => by
    simp only [RArgs.rmodes, RModes.mut.injEq] at h; simp [RArgs.locs, RArgs.locs_congr wq a b h]
  | _, _, .own _ _, .shr _ _, h, _, _ => by simp [RArgs.rmodes] at h
  | _, _, .shr _ _, .own _ _, h, _, _ => by simp [RArgs.rmodes] at h
  | _, _, .own _ _, .mut _ _, h, _, _ => by simp [RArgs.rmodes] at h
  | _, _, .shr _ _, .mut _ _, h, _, _ => by simp [RArgs.rmodes] at h
  | _, _, .mut _ _, .own _ _, h, _, _ => by simp [RArgs.rmodes] at h
  | _, _, .mut _ _, .shr _ _, h, _, _ => by simp [RArgs.rmodes] at h

/-- The parameter bytes of a reference callee depend on the arguments only through their modes. -/
theorem RArgs.frame_congr (wq : Nat → Bool) : {ps os : List Ty} → (a : RArgs v₁ ps os) →
    (b : RArgs v₂ ps os) → a.rmodes = b.rmodes → ∀ j, a.frame wq j = b.frame wq j
  | _, _, .nil, .nil, _, _ => rfl
  | _, _, .own _ a, .own _ b, h, j => by
    simp only [RArgs.rmodes, RModes.own.injEq] at h; simp [RArgs.frame, RArgs.frame_congr wq a b h]
  | _, _, .shr _ a, .shr _ b, h, j => by
    simp only [RArgs.rmodes, RModes.shr.injEq] at h; simp [RArgs.frame, RArgs.frame_congr wq a b h]
  | _, _, .mut _ a, .mut _ b, h, j => by
    simp only [RArgs.rmodes, RModes.mut.injEq] at h; simp [RArgs.frame, RArgs.frame_congr wq a b h]
  | _, _, .own _ _, .shr _ _, h, _ => by simp [RArgs.rmodes] at h
  | _, _, .shr _ _, .own _ _, h, _ => by simp [RArgs.rmodes] at h
  | _, _, .own _ _, .mut _ _, h, _ => by simp [RArgs.rmodes] at h
  | _, _, .shr _ _, .mut _ _, h, _ => by simp [RArgs.rmodes] at h
  | _, _, .mut _ _, .own _ _, h, _ => by simp [RArgs.rmodes] at h
  | _, _, .mut _ _, .shr _ _, h, _ => by simp [RArgs.rmodes] at h

/-- The caller's temporaries of a reference call depend on the arguments only through their modes.
-/
theorem RArgs.temps_congr (wq : Nat → Bool) : {ps os : List Ty} → (a : RArgs v₁ ps os) →
    (b : RArgs v₂ ps os) → a.rmodes = b.rmodes → ∀ j, a.temps wq j = b.temps wq j
  | _, _, .nil, .nil, _, _ => rfl
  | _, _, .own _ a, .own _ b, h, j => by
    simp only [RArgs.rmodes, RModes.own.injEq] at h; simp [RArgs.temps, RArgs.temps_congr wq a b h]
  | _, _, .shr _ a, .shr _ b, h, j => by
    simp only [RArgs.rmodes, RModes.shr.injEq] at h; simp [RArgs.temps, RArgs.temps_congr wq a b h]
  | _, _, .mut _ a, .mut _ b, h, j => by
    simp only [RArgs.rmodes, RModes.mut.injEq] at h; simp [RArgs.temps, RArgs.temps_congr wq a b h]
  | _, _, .own _ _, .shr _ _, h, _ => by simp [RArgs.rmodes] at h
  | _, _, .shr _ _, .own _ _, h, _ => by simp [RArgs.rmodes] at h
  | _, _, .own _ _, .mut _ _, h, _ => by simp [RArgs.rmodes] at h
  | _, _, .shr _ _, .mut _ _, h, _ => by simp [RArgs.rmodes] at h
  | _, _, .mut _ _, .own _ _, h, _ => by simp [RArgs.rmodes] at h
  | _, _, .mut _ _, .shr _ _, h, _ => by simp [RArgs.rmodes] at h

/-- The parameter numbers of the `&mut` arguments depend on the arguments only through their
modes. -/
theorem RArgs.mutIdx_congr : {ps os : List Ty} → (a : RArgs v₁ ps os) →
    (b : RArgs v₂ ps os) → a.rmodes = b.rmodes → ∀ i, a.mutIdx i = b.mutIdx i
  | _, _, .nil, .nil, _, _ => rfl
  | _, _, .own _ a, .own _ b, h, i => by
    simp only [RArgs.rmodes, RModes.own.injEq] at h; simp [RArgs.mutIdx, RArgs.mutIdx_congr a b h]
  | _, _, .shr _ a, .shr _ b, h, i => by
    simp only [RArgs.rmodes, RModes.shr.injEq] at h; simp [RArgs.mutIdx, RArgs.mutIdx_congr a b h]
  | _, _, .mut _ a, .mut _ b, h, i => by
    simp only [RArgs.rmodes, RModes.mut.injEq] at h; simp [RArgs.mutIdx, RArgs.mutIdx_congr a b h]
  | _, _, .own _ _, .shr _ _, h, _ => by simp [RArgs.rmodes] at h
  | _, _, .shr _ _, .own _ _, h, _ => by simp [RArgs.rmodes] at h
  | _, _, .own _ _, .mut _ _, h, _ => by simp [RArgs.rmodes] at h
  | _, _, .shr _ _, .mut _ _, h, _ => by simp [RArgs.rmodes] at h
  | _, _, .mut _ _, .own _ _, h, _ => by simp [RArgs.rmodes] at h
  | _, _, .mut _ _, .shr _ _, h, _ => by simp [RArgs.rmodes] at h

/-- The in-place components of a callee's tail mode depend on the arguments only through their
modes. -/
theorem RArgs.comps_congr {ps os : List Ty} (r : Ty) (a : RArgs v₁ ps os) (b : RArgs v₂ ps os)
    (h : a.rmodes = b.rmodes) : a.comps r = b.comps r := by
  simp only [RArgs.comps, RArgs.mutIdx_congr a b h]

/-- The parameter locations of a reference callee depend on the arguments only through their
modes. -/
theorem rlocs_congr {ps os : List Ty} {r : Ty} (body : Exp [] ps (.pair r (.tup os)))
    (a : RArgs v₁ ps os) (b : RArgs v₂ ps os) (h : a.rmodes = b.rmodes) : rlocs body a = rlocs body b := by
  simp only [rlocs, RArgs.locs_congr _ a b h]

/-- The tail mode of a reference callee depends on the arguments only through their modes. -/
theorem callTl_congr {ps os : List Ty} (r : Ty) (a : RArgs v₁ ps os) (b : RArgs v₂ ps os)
    (h : a.rmodes = b.rmodes) : callTl r a = callTl r b := by
  simp only [callTl, RArgs.comps_congr r a b h]

/-- The frame of a reference callee depends on the arguments only through their modes. -/
theorem callRefFrame_congr {ps os : List Ty} {r : Ty} (body : Exp [] ps (.pair r (.tup os)))
    (a : RArgs v₁ ps os) (b : RArgs v₂ ps os) (h : a.rmodes = b.rmodes) :
    callRefFrame body a = callRefFrame body b := by
  simp only [callRefFrame, rlocs_congr body a b h, RArgs.frame_congr _ a b h]

end Congr

/-! ## The view of a function with reference parameters -/

/-- A named function with reference parameters, seen without a call site: its name, the modes of
its parameters, its contract's precondition and its closed body, which returns its result `ret`
followed by the final values of its `&mut` parameters. This is data, which the compiler lowers by
the convention of its call sites: every reference is passed as an address, and the callee returns
only `ret`. -/
structure RefDef where
  /-- the name that the function's call sites carry, which is its symbol -/
  name : String
  /-- the parameter types -/
  params : List Ty
  /-- the types of the `&mut` parameters, in order -/
  outs : List Ty
  /-- the declared result type -/
  ret : Ty
  /-- the precondition that call sites carry -/
  req : Env params → Prop
  /-- the mode of each parameter -/
  modes : RModes params outs
  /-- the closed body, returning the result and the final values of the `&mut` parameters -/
  body : Exp [] params (.pair ret (.tup outs))

/-- A reference function as a function of the table, whose result type is the pair that its body
returns in the value semantics. -/
def RefDef.toFnDef (d : RefDef) : FnDef := ⟨d.name, d.params, .pair d.ret (.tup d.outs), d.body⟩

/-- The arguments of a reference function's call of itself with its own parameters. -/
abbrev RefDef.selfArgs (d : RefDef) : RArgs d.params d.params d.outs := varRArgs d.modes

/-- The callee frame of a reference function, which every call site of the function computes. -/
abbrev RefDef.frame (d : RefDef) : Flat.CalleeFrame := Flat.callRefFrame d.body d.selfArgs

/-- The tail mode of a reference function's body, which every call site of the function uses. -/
abbrev RefDef.tl (d : RefDef) : Flat.Tl := Flat.callTl d.ret d.selfArgs

/-- The callee frame of a call site with arguments `args` is its callee's frame. -/
theorem RefDef.frame_eq (d : RefDef) {varTypes : List Ty} (args : RArgs varTypes d.params d.outs)
    (h : args.rmodes = d.modes) : Flat.callRefFrame d.body args = d.frame :=
  callRefFrame_congr _ _ _ (by simp [h])

/-- The tail mode of a call site with arguments `args` is its callee's. -/
theorem RefDef.tl_eq (d : RefDef) {varTypes : List Ty} (args : RArgs varTypes d.params d.outs)
    (h : args.rmodes = d.modes) : Flat.callTl d.ret args = d.tl :=
  callTl_congr _ _ _ (by simp [h])

/-- The reference call sites of a term, each as the function it calls with the modes of its
arguments, in the order of `Exp.calls`, without entering callee bodies. -/
def Exp.refCalls : {varTypes : List Ty} → {t : Ty} → Exp [] varTypes t → List RefDef
  | _, _, .let_ e₁ e₂ => e₁.refCalls ++ e₂.refCalls
  | _, _, .ite _ e₁ e₂ => e₁.refCalls ++ e₂.refCalls
  | _, _, .match_ _ eE eO => eE.refCalls ++ eO.refCalls
  | _, _, .extMut _ _ k => k.refCalls
  | _, _, .assign _ _ k => k.refCalls
  | _, _, .case _ _ eP eQ => eP.refCalls ++ eQ.refCalls
  | _, _, .put _ _ _ k => k.refCalls
  | _, _, .take (dflt := _) _ _ k => k.refCalls
  | _, _, .borrowShr _ body k => body.refCalls ++ k.refCalls
  | _, _, .borrowMut _ body k => body.refCalls ++ k.refCalls
  | _, _, .borrowMut2 _ body k => body.refCalls ++ k.refCalls
  | _, _, .callRefB (ps := ps) (os := os) (r := r) name req body args k =>
    ⟨name, ps, os, r, req, args.rmodes, body⟩ :: k.refCalls
  | _, _, .loop _ _ _ c body k => c.refCalls ++ body.refCalls ++ k.refCalls
  | _, _, _ => []

/-- Every reference call site of a term is, as a function of the table, one of the term's call
sites. -/
theorem Exp.refCalls_toFnDef_mem {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t) :
    ∀ d ∈ e.refCalls, d.toFnDef ∈ e.calls := by
  induction e <;> simp_all [Exp.refCalls, Exp.calls, RefDef.toFnDef] <;> grind

end Millipede
