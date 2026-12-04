module

public import Millipede.Compile.LowerSig
public import Millipede.Compile.LowerCalls

@[expose] public section

/-!
# The simulation of a call by signature

A call by signature (`callSigCode`) names a callee that an open run hooks, so the call runs in one
step as the hook (`MSimAt.hook_step`). This module states what the hook must do for the call to
simulate the Core call `.call m args`, whose meaning is the callee environment's
`calleeSems.get m` and whose cost is the call's own charge plus `calleeCosts.get m`.

The hook receives the call's argument words. Its contract (`SigHookSound`) speaks of every entry
whose argument words and memory hold an environment of the callee's parameters (`ArgsHold`) that
meets the callee's precondition, and whose writable lent ranges (`sigLent`) are apart and do not
wrap. A word parameter's word holds its value, and any other parameter's word is the address of
bytes that represent it. From such an entry the hook meets its own precondition, leaves the world
of the callee's meaning, costs at most the callee's bound, keeps every byte outside the lent
ranges, and leaves the meaning's result in its returned words or at the result address
(`SigRetAt`).

`LowerCallSig.Statement` says that under that contract the lowered call simulates the Core call,
from every call site that meets `CallSiteHyp`, the part of the lowering's hypotheses `MHyp` that a
call reads.
-/

namespace Millipede.Flat

/-- The callee of a call of `tg` with parameters `ps` and result `r`, as an open run's hooks see
it. Its body is empty, because the open run runs the call as its hook. -/
def importCallee (tg : CallTarget) (ps : List Ty) (r : Ty) : Callee :=
  ⟨tg.sym, sigFrame tg.conv ps r, .skip, sigRet tg.conv r⟩

/-- The argument words `ws`, parameter number `j` first, and the memory `h` hold the environment
`penv`: a word parameter's word holds its value, and any other parameter's word is the address of
bytes that represent it. Parameter `i` of the list is parameter `j + i` of the callee, and `wp`
says which parameters are words. -/
def ArgsHold (wp : Nat → Bool) (h : Heap) : {ps : List Ty} → Env ps → List UInt64 → Nat → Prop
  | _, .nil, [], _ => True
  | _, .cons (t := t) v env, w :: ws, j =>
    (if wp j then WordRel t v w else Data.reprBytes v (rd h w.toNat t.size)) ∧
      ArgsHold wp h env ws (j + 1)
  | _, _, _, _ => False

/-- The argument words of a call by signature of convention `c`, from the parameters' words `ws`,
parameter 0 first, and the result address `rp`: zero in the fixed slots, the result address when
the result comes back through memory, and the parameters' words, the last parameter's first. -/
def sigWords (c : SigConv) (ws : List UInt64) (rp : UInt64) : List UInt64 :=
  List.replicate FR 0 ++ ((if c.retPtr then [rp] else []) ++ ws.reverse)

/-- The copies that a call passes by address, each as its address and its size, for the
parameters `ps` from number `j` with words `ws`. -/
def copyRanges (wp : Nat → Bool) : List Ty → List UInt64 → Nat → List (Nat × Nat)
  | t :: ts, w :: ws, j => (if wp j then [] else [(w.toNat, t.size)]) ++ copyRanges wp ts ws (j + 1)
  | _, _, _ => []

/-- The ranges that a call by signature of convention `c` lends its callee to write: the result's
bytes at `rp` when the result comes back through memory, and the copies of the parameters passed
by address. -/
def sigLent (c : SigConv) (ps : List Ty) (r : Ty) (ws : List UInt64) (rp : UInt64) :
    List (Nat × Nat) :=
  (if c.retPtr then [(rp.toNat, r.size)] else []) ++ copyRanges c.wordParam ps ws 0

/-- The ranges are pairwise apart and none runs past the top of the address space. -/
def RangesApart (ranges : List (Nat × Nat)) : Prop :=
  ranges.Pairwise (fun x y => x.1 + x.2 ≤ y.1 ∨ y.1 + y.2 ≤ x.1) ∧ ∀ x ∈ ranges, x.1 + x.2 ≤ 2 ^ 64

/-- The outcome `out` of a call by signature of convention `c` holds the result `v` of type `r`: in
the bytes at the result address `rp` when the result comes back through memory, and otherwise in
its returned words. -/
def SigRetAt (c : SigConv) (r : Ty) (v : r.carrier) (rp : UInt64) (out : HookOut) : Prop :=
  if c.retPtr then Data.reprBytes v (rd out.mem rp.toNat r.size)
  else out.rets.length = r.slotN ∧ WordsRel r v (Frame.ofList out.rets) 0

/-- What the hook `hk` gives back from the argument words `vs`, memory `h` and world `w` of a call
by signature of convention `c`, when the callee's meaning gives `out` there: the hook's precondition
holds, the hook leaves the meaning's world and costs at most `bound`, and in a running world it
keeps every byte outside the lent ranges `lent` and holds the meaning's result. This is proof-only
evidence. -/
structure SigHookAnswers (c : SigConv) (r : Ty) (hk : CallHook) (out : r.carrier × World)
    (bound : Nat) (lent : List (Nat × Nat)) (rp : UInt64) (vs : List UInt64) (h : Heap) (w : World) :
    Prop where
  /-- the call meets the hook's precondition -/
  pre : hk.pre vs h w
  /-- the hook leaves the world of the callee's meaning -/
  world : (hk.out vs h w).world = out.2
  /-- the hook costs at most the callee's bound -/
  cost : hk.cost vs h w ≤ bound
  /-- in a running world the hook keeps every byte outside the lent ranges -/
  keeps : (hk.out vs h w).world.halted = false → ∀ a, a < 2 ^ 64 → (∀ x ∈ lent, ¬ InR x.1 x.2 a) →
    (hk.out vs h w).mem (UInt64.ofNat a) = h (UInt64.ofNat a)
  /-- in a running world the hook holds the meaning's result -/
  result : (hk.out vs h w).world.halted = false → SigRetAt c r out.1 rp (hk.out vs h w)

/-- The hook `hk` realizes the meaning `sem` of a function with parameters `ps`, result `r`,
precondition `req`, convention `c` and call charge `bound`. From every running entry whose parameter
words `ws` and memory hold an environment `penv` that meets `req`, and whose lent ranges are apart,
the hook answers as the meaning does (`SigHookAnswers`) within the charge at `penv`, the smaller of
`bound.atArgs penv` and `bound.ceil`. This is proof-only evidence. -/
def SigHookSound (c : SigConv) {ps : List Ty} {r : Ty} (req : Env ps → Prop)
    (sem : Env ps → World → r.carrier × World) (bound : CallCost ps) (hk : CallHook) : Prop :=
  ∀ (penv : Env ps) (ws : List UInt64) (rp : UInt64) (h : Heap) (w : World),
    ArgsHold c.wordParam h penv ws 0 → req penv → w.halted = false →
    RangesApart (sigLent c ps r ws rp) →
    SigHookAnswers c r hk (sem penv w) (min (bound.atArgs penv) bound.ceil) (sigLent c ps r ws rp) rp (sigWords c ws rp) h w

/-- The facts at a call site of a call by signature with arguments `args`, result `r` and callee
precondition `req`, delivered in tail mode `tm` at destination `dest` of a frame `shape`, from the
frame `frame`, memory `heap` and world `world` in the block state `bl`. They are the facts of
`MHyp` that a call reads, with the callee's precondition in place of the term's safety. This is
proof-only evidence. -/
structure CallSiteHyp (bl : Blocks) {varTypes ps : List Ty} (r : Ty) (req : Env ps → Prop)
    (args : Args varTypes ps) (tm : Tl) (shape : FrameShape) (dest : Nat) (env : Env varTypes)
    (frame : Frame) (heap : Heap) (world : World) : Prop where
  /-- the frame lies in the running block as the layout invariant says -/
  layout : FrameLayout bl varTypes shape
  /-- the call delivers its value at the destination, or into slots when its type is
  slot-resident -/
  tail : tm = .none ∨ ∃ k, tm = .word k ∧ r.slotTy = true
  /-- a word destination is free -/
  tmOk : tm.Ok shape.writable shape.locations
  /-- the destination lies below the watermark -/
  dn : dest + tm.dsz r ≤ shape.frameBytes
  /-- the destination overlaps no variable's storage -/
  away : Away shape.frameBase dest (tm.dsz r) varTypes shape.locations shape.slotInfo
  /-- slot `BP` holds the frame base -/
  bpOk : frame BP = UInt64.ofNat shape.frameBase
  /-- memory represents the values of the variables that live in memory -/
  envRel : MEnvRel heap shape.frameBase env shape.locations shape.slotInfo
  /-- the slot-resident variables are numbered from `FR` in binding order -/
  slots : SlotsOk shape.locations
  /-- the frame slots represent the slot-resident variables -/
  frameRel : FEnvRel frame env shape.locations shape.slotInfo
  /-- no argument reads a variable with a hole -/
  noHole : args.NoHole shape.slotInfo
  /-- no argument is a slice view -/
  noExt : args.NoExt shape.slotInfo
  /-- the arguments meet the callee's precondition -/
  req : req (args.denote env)
  /-- the program has not halted -/
  notHalted : world.halted = false
  /-- the copies of the arguments and the result fit in the running block above the watermark -/
  room : shape.frameBytes + ctxBytes ps + r.size ≤ bl.cur.size

/-- The lowered call by signature of member `m` of the callee signatures simulates the Core call
`.call m args` in every open run whose hook for the callee realizes the member's meaning
`calleeSems.get m` within its charge `calleeCosts.get m` (`SigHookSound`), when the convention fits
the member's types, from every call site that meets `CallSiteHyp`. The simulation is the one that
`MSoundAt` asks of a term. -/
def LowerCallSig.Statement : Prop :=
  ∀ (run : RunSetting) (hooks : Callee → Option CallHook), run.hooks = some hooks →
  ∀ {fnSigs : List FSig} {varTypes ps : List Ty} {r : Ty} {req : Env ps → Prop}
    (calleeSems : FEnv fnSigs) (calleeCosts : CostEnv fnSigs) (m : FMem ⟨ps, r, req⟩ fnSigs)
    (args : Args varTypes ps) (tg : CallTarget) (hk : CallHook),
    tg.conv.Fits ps r → hooks (importCallee tg ps r) = some hk →
    SigHookSound tg.conv req (calleeSems.get m) (calleeCosts.get m) hk →
    ∀ (tm : Tl) (shape : FrameShape) (d : Nat) (env : Env varTypes) (k : List Kont) (f : Frame)
      (h : Heap) (w : World) (cl : Nat) (bl : Blocks),
      CallSiteHyp bl r req args tm shape d env f h w →
      MSimAt run bl ⟨callSigCode tg r args tm (shape.code d), k, f, h, w, cl, Blocks.any⟩ k
        (TQ tm shape.frameBase d shape.locations shape.slotInfo r)
        (Prot shape.frameBase shape.frameBytes bl.cur.size d (tm.dsz r) varTypes shape.slotInfo
          shape.writable)
        ((Exp.call m args).exec run.oracle calleeSems run.costModel calleeCosts tm.hb env w)
        (SProt shape.locations shape.writable)

end Millipede.Flat
