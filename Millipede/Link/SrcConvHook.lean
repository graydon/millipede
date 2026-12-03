module

public import Millipede.Link.SrcConv
public import Millipede.Link.SrcImps
public import Millipede.Link.SrcOpen
public import Millipede.Compile.LowerCallRef

@[expose] public section

/-!
# The import side of a call with reference arguments

An importing module runs a call of an import in one step, by the hook of the import's meaning
(`Imp.hook`). A call with reference arguments passes each reference as an address, and the callee
leaves each `&mut` parameter's final value in place, so the hook's memory holds those values and the
caller's other live bytes keep theirs. `RefHookSoundK` says that a hook answers in this way for a
callee whose result comes back in one or two words, from every call site whose arguments have the
given parameter kinds. `importRefHook.Statement` says that the hook of an import that meets the
contract `ImpSrcC` of a reference function answers so; it is the reference analogue of
`ImpSrc.hookSound`, which proves the same of a word-only import.

`RefHookSoundK` is `RefHookSound` of the reference-function stream with the call site's argument
modes read as parameter kinds (`RArgs.paramKinds`), stated here until that stream lands and the two
are one definition.
-/

namespace Millipede.Comp.X64

open Millipede.Flat

/-- The kind of each parameter that a call's arguments pass: an owned argument is a word, `&p` a
read-only reference and `&mut p` a writable one. This is data. -/
def _root_.Millipede.RArgs.paramKinds {varTypes : List Ty} :
    {ps os : List Ty} → RArgs varTypes ps os → List ParamKind
  | _, _, .nil => []
  | _, _, .own _ as => .word :: as.paramKinds
  | _, _, .shr _ as => .ref false :: as.paramKinds
  | _, _, .mut _ as => .ref true :: as.paramKinds

/-- What a hooked reference call of `body` gives back when the hook `hk` runs on the argument words
`vs`, memory `h` and world `w`, and its parameters denote `penv`. The caller meets the hook's
precondition, the hook leaves the world of `body`'s Core run and costs at most its steps, and in a
running world it keeps every byte that `keep` marks and some callee frame reads the returned words
from the scratch slots from `RX` and, with the hook's memory, has the Core value as `Res` says.
This is proof-only evidence. -/
structure RefHookAnswersK (run : RunSetting) {ps os : List Ty} {r : Ty}
    (body : Exp [] ps (.pair r (.tup os))) (hk : CallHook) (keep : Nat → Prop)
    (Res : (Ty.pair r (.tup os)).carrier → Frame → Heap → Prop)
    (penv : Env ps) (vs : List UInt64) (h : Heap) (w : World) : Prop where
  /-- the call meets the hook's precondition -/
  pre : hk.pre vs h w
  /-- the hook leaves the world of the Core run -/
  world : (hk.out vs h w).world =
    (body.exec run.oracle .nil run.costModel .nil (Hb.of !os.isEmpty) penv w).world
  /-- the hook costs at most the steps of the Core run -/
  cost : hk.cost vs h w ≤ (body.exec run.oracle .nil run.costModel .nil (Hb.of !os.isEmpty) penv w).steps
  /-- a hook that leaves the world running keeps every byte that `keep` marks -/
  keeps : (hk.out vs h w).world.halted = false →
    ∀ a, keep a → (hk.out vs h w).mem (UInt64.ofNat a) = h (UInt64.ofNat a)
  /-- in a running world, the returned words and memory hold the Core value as `Res` says -/
  result : (hk.out vs h w).world.halted = false → ∃ f₁ : Frame,
    (retSlots RX r.slotN).map (Operand.eval f₁) = (hk.out vs h w).rets ∧
    Res (body.exec run.oracle .nil run.costModel .nil (Hb.of !os.isEmpty) penv w).val f₁ (hk.out vs h w).mem

/-- The hook `hk` answers for a reference callee `body` whose parameters have kinds `kinds` and whose
result comes back in words, from every call site with arguments of these kinds whose callee meets
the lowering's hypotheses in the block that the call pushes. It keeps the caller's live bytes outside
its free part and outside the `&mut` arguments' places, returns the result's words, and leaves each
`&mut` parameter's final value in place. This is proof-only evidence. -/
def RefHookSoundK (run : RunSetting) {ps os : List Ty} {r : Ty} (body : Exp [] ps (.pair r (.tup os)))
    (kinds : List ParamKind) (hk : CallHook) : Prop :=
  ∀ {varTypes : List Ty} (args : RArgs varTypes ps os) (shape : FrameShape) (env : Env varTypes)
    (bl : Blocks) (vs : List UInt64) (h : Heap) (w : World),
    args.paramKinds = kinds →
    MHyp run (bl.push (callRefFrame body args).data) body (callTl r args)
      (shape.refCallee args body.wordParam (fun _ => true) env
        (bl.push (callRefFrame body args).data).cur.base.toNat (shape.frameBase + shape.frameBytes)
        ((callRefFrame body args).paramBytes + r.size))
      (callRefFrame body args).paramBytes (args.denote env)
      ((Frame.ofList vs).set BP (bl.push (callRefFrame body args).data).cur.base) h w →
    RefHookAnswersK run body hk
      (fun a => InLive bl a ∧ (a < shape.frameBase + shape.frameBytes ∨ shape.frameBase + bl.cur.size ≤ a) ∧
        ¬ args.InMut shape.slotInfo env a)
      (fun v f m => (∃ fq : Frame,
        TQ (callTl r args) (bl.push (callRefFrame body args).data).cur.base.toNat
          (callRefFrame body args).paramBytes (callRefFrame body args).paramLocs
          (args.semS body.wordParam (bl.push (callRefFrame body args).data).cur.base.toNat shape.slotInfo env
            0 (shape.frameBase + shape.frameBytes) 0) (.pair r (.tup os)) v fq m) ∧
        WordsRel r v.1 f RX)
      (args.denote env) vs h w

/-- The hook of an import that meets the contract of a reference function answers for the
function's body. The import is a compiled export of `src`, whose Core function `name` has parameters
`ps`, one word each, and the Core result of the declared result `r` and the `&mut` values of types
`os`; the declared result comes back in one or two words. The import reads its words at the
locations of the entry map `E`, which pins each parameter to its C argument register. -/
def importRefHook.Statement : Prop :=
  ∀ (k : Nat) (src : ExportSrc) {ps os : List Ty} {r : Ty} (name : String)
    (body : Exp [] ps (.pair r (.tup os))) (hfn : src.fn = ⟨name, ps, .pair r (.tup os), body⟩)
    (im : Imp) (E : RegAlloc.LocMap) (n : Nat) (run : RunSetting),
    ImpSrcC k (.ofRef src (show src.fn.ret = .pair r (.tup os) by rw [hfn]) .words) im → im.ReadsAt E n →
    (∀ p ∈ E, EntryPin k ps.length p) → ps.length ≤ 6 → refWordRet r = true →
    run.costModel = Millipede.X64.costModel →
    RefHookSoundK run body src.kinds ((im.before E).hook run.oracle)

end Millipede.Comp.X64
