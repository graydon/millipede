module

public import Millipede.Compile.LowerSigSim

@[expose] public section

/-!
# The contract of a call with reference arguments by signature

A module calls a function of another module with reference arguments knowing only its signature.
The call passes each argument in one word, as the callee's convention says: an owned word argument
by value, any other owned argument as the address of a copy that the caller makes at its watermark,
and a reference argument as the address of its place. The callee writes each `&mut` referent in
place, so nothing is copied back after the call, and an open run runs the call in one step as the
callee's hook. The run sees the same callee as for a call by signature with the declared result
(`importCallee`).

`RefSigHookSound` is the contract of such a hook. From every entry whose argument words and memory
hold an environment of the callee's parameters (`ArgsHold`) that meets the callee's precondition,
and whose writable ranges (`refLent`, the copies, the `&mut` referents and the result's bytes) are
apart from each other and from the shared referents, the hook leaves the world of the callee's
meaning, costs at most its charge, keeps every byte outside the writable ranges, returns the
declared result as a call by signature does (`SigRetAt`), and leaves each `&mut` parameter's final
value at its referent (`RModes.FinalAt`).

`CallRefSigOk` says that a run hooks the callee of a member of the callee signatures with such a
hook. `LowerCallRefSig.Statement`, that the lowered call then simulates the Core call, is open
(doc/open-claims.md).
-/

namespace Millipede.Flat

variable {fnSigs : List FSig}

/-- The ranges that the parameters of modes `modes` from number `j`, with argument words `ws`, lend
their callee to write, each as an address and a size: the copy of each owned parameter that `wp`
does not mark as a word, and the referent of each `&mut` parameter. -/
def _root_.Millipede.RModes.mutRanges (wp : Nat → Bool) :
    {ps os : List Ty} → RModes ps os → List UInt64 → Nat → List (Nat × Nat)
  | _, _, .own (t := t) m, w :: ws, j =>
    (if wp j then [] else [(w.toNat, t.size)]) ++ m.mutRanges wp ws (j + 1)
  | _, _, .shr m, _ :: ws, j => m.mutRanges wp ws (j + 1)
  | _, _, .mut (t := t) m, w :: ws, j => (w.toNat, t.size) :: m.mutRanges wp ws (j + 1)
  | _, _, _, _, _ => []

/-- The referents of the shared reference parameters of modes `modes`, with argument words `ws`,
each as an address and a size. The callee reads them and does not write them. -/
def _root_.Millipede.RModes.shrRanges :
    {ps os : List Ty} → RModes ps os → List UInt64 → List (Nat × Nat)
  | _, _, .own m, _ :: ws => m.shrRanges ws
  | _, _, .shr (t := t) m, w :: ws => (w.toNat, t.size) :: m.shrRanges ws
  | _, _, .mut m, _ :: ws => m.shrRanges ws
  | _, _, _, _ => []

/-- The memory `h` holds the final values `outs` of the `&mut` parameters of modes `modes` at the
referents whose addresses are their argument words `ws`. -/
def _root_.Millipede.RModes.FinalAt (h : Heap) :
    {ps os : List Ty} → RModes ps os → (Ty.tup os).carrier → List UInt64 → Prop
  | _, _, .nil, _, _ => True
  | _, _, .own m, outs, _ :: ws => m.FinalAt h outs ws
  | _, _, .shr m, outs, _ :: ws => m.FinalAt h outs ws
  | _, _, .mut (t := t) m, outs, w :: ws =>
    Data.reprBytes outs.1 (rd h w.toNat t.size) ∧ m.FinalAt h outs.2 ws
  | _, _, _, _, _ => False

/-- The ranges that a call with reference arguments of convention `c` and modes `modes` lends its
callee to write: the result's bytes at `rp` when the result comes back through memory, and the
writable ranges of the parameters (`RModes.mutRanges`). -/
def refLent (c : SigConv) {ps os : List Ty} (modes : RModes ps os) (r : Ty) (ws : List UInt64)
    (rp : UInt64) : List (Nat × Nat) :=
  (if c.retPtr then [(rp.toNat, r.size)] else []) ++ modes.mutRanges c.wordParam ws 0

/-- The writable ranges `lent` are pairwise apart and apart from each read-only range `shared`, and
no range runs past the top of the address space. Read-only ranges may overlap each other. -/
def RefRangesApart (lent shared : List (Nat × Nat)) : Prop :=
  RangesApart lent ∧ (∀ x ∈ lent, ∀ y ∈ shared, x.1 + x.2 ≤ y.1 ∨ y.1 + y.2 ≤ x.1) ∧
    ∀ y ∈ shared, y.1 + y.2 ≤ 2 ^ 64

/-- What the hook `hk` gives back from the argument words `vs`, memory `h` and world `w` of a call
with reference arguments of convention `c`, modes `modes` and parameter words `ws`, when the
callee's meaning gives `out` there: the hook's precondition holds, the hook leaves the meaning's
world and costs at most `bound`, and in a running world it keeps every byte outside the writable
ranges `lent`, returns the declared result, and holds each `&mut` parameter's final value at its
referent. This is proof-only evidence. -/
structure RefSigHookAnswers (c : SigConv) {ps os : List Ty} (modes : RModes ps os) (r : Ty)
    (hk : CallHook) (out : (Ty.pair r (.tup os)).carrier × World) (bound : Nat)
    (lent : List (Nat × Nat)) (ws : List UInt64) (rp : UInt64) (vs : List UInt64) (h : Heap)
    (w : World) : Prop where
  /-- the call meets the hook's precondition -/
  pre : hk.pre vs h w
  /-- the hook leaves the world of the callee's meaning -/
  world : (hk.out vs h w).world = out.2
  /-- the hook costs at most the callee's bound -/
  cost : hk.cost vs h w ≤ bound
  /-- in a running world the hook keeps every byte outside the writable ranges -/
  keeps : (hk.out vs h w).world.halted = false → ∀ a, a < 2 ^ 64 → (∀ x ∈ lent, ¬ InR x.1 x.2 a) →
    (hk.out vs h w).mem (UInt64.ofNat a) = h (UInt64.ofNat a)
  /-- in a running world the hook returns the meaning's declared result -/
  result : (hk.out vs h w).world.halted = false → SigRetAt c r out.1.1 rp (hk.out vs h w)
  /-- in a running world each `&mut` parameter's final value is at its referent -/
  outs : (hk.out vs h w).world.halted = false → modes.FinalAt (hk.out vs h w).mem out.1.2 ws

/-- The hook `hk` realizes the meaning `sem` of a function with parameters `ps` of modes `modes`,
declared result `r`, precondition `req`, convention `c` and call charge `bound`. From every running
entry whose parameter words `ws` and memory hold an environment `penv` that meets `req`, where a
reference parameter's word is the address of bytes that represent its referent, and whose writable
ranges are apart from each other and from the shared referents, the hook answers as the meaning
does (`RefSigHookAnswers`) within the charge at `penv`. This is proof-only evidence. -/
def RefSigHookSound (c : SigConv) {ps os : List Ty} {r : Ty} (modes : RModes ps os)
    (req : Env ps → Prop) (sem : Env ps → World → (Ty.pair r (.tup os)).carrier × World)
    (bound : CallCost ps) (hk : CallHook) : Prop :=
  ∀ (penv : Env ps) (ws : List UInt64) (rp : UInt64) (h : Heap) (w : World),
    ArgsHold c.wordParam h penv ws 0 → req penv → w.halted = false →
    RefRangesApart (refLent c modes r ws rp) (modes.shrRanges ws) →
    RefSigHookAnswers c modes r hk (sem penv w) (min (bound.atArgs penv) bound.ceil)
      (refLent c modes r ws rp) ws rp (sigWords c ws rp) h w

/-- The convention `c` passes as a word only owned parameters of modes `modes`, since the call
passes a reference argument as the address of its place. -/
def RefConvFits (c : SigConv) {ps os : List Ty} (modes : RModes ps os) : Prop :=
  ∀ j, c.wordParam j = true → modes.kinds[j]? = some .own

/-- The run setting `run` hooks the callee of a call with reference arguments of modes `modes` of
member `m`, at the member's target in `cs`, with a hook that realizes the member's meaning within
its charge (`RefSigHookSound`), and the target's convention fits the member's types and the modes.
This is proof-only evidence. -/
def CallRefSigOk (run : RunSetting) (cs : Callees fnSigs) {ps os : List Ty} {r : Ty}
    {req : Env ps → Prop} (m : FMem ⟨ps, .pair r (.tup os), req⟩ fnSigs) (modes : RModes ps os) :
    Prop :=
  (cs.targets.getD m.idx default).conv.Fits ps r ∧ RefConvFits (cs.targets.getD m.idx default).conv modes ∧
    ∃ hk, run.callHook (importCallee (cs.targets.getD m.idx default) ps r) = some hk ∧
      RefSigHookSound (cs.targets.getD m.idx default).conv modes req (cs.sems.get m) (cs.costs.get m) hk

/-- The lowered call with reference arguments by signature of member `m` simulates the Core call
`.callRef m args k`, as `MSoundAt` asks, when the memory lowering accepts it, the run hooks its
callee as `CallRefSigOk` says at the arguments' modes, and the continuation simulates. -/
def LowerCallRefSig.Statement : Prop :=
  ∀ (run : RunSetting) {fnSigs : List FSig} (cs : Callees fnSigs) {varTypes ps os : List Ty}
    {r u : Ty} {req : Env ps → Prop} (m : FMem ⟨ps, .pair r (.tup os), req⟩ fnSigs)
    (args : RArgs varTypes ps os) (k : Exp fnSigs (r :: varTypes) u),
    (Exp.callRef m args k).memOk = true → CallRefSigOk run cs m args.rmodes → MSoundAt run k cs →
    MSoundAt run (.callRef m args k) cs

end Millipede.Flat
