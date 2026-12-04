module

public import Millipede.Core.Stack

@[expose] public section

/-!
# The stack of calls by signature

A call by signature runs a function whose body the caller does not see, so the caller's stack
bound counts the stack that the callee declares. A stack environment (`StackEnv`) gives each member
of the callee signatures those bytes, counted from the stack pointer at the call, and
`Exp.stackBytesSig` is `Exp.stackBytes` with each call by signature counting its callee's bytes.
Over no signatures it is `Exp.stackBytes` (`Exp.stackBytesSig_nil`).
-/

namespace Millipede

variable {fnSigs : List FSig}

/-- A stack environment gives each member of `fnSigs` the stack bytes that one call of it uses,
counted from the stack pointer at the call, which a caller counts in place of the callee's body. -/
inductive StackEnv : List FSig → Type 1 where
  | nil : StackEnv []
  | cons {s : FSig} {fnSigs : List FSig} : Nat → StackEnv fnSigs → StackEnv (s :: fnSigs)

/-- The stack bytes of one member. -/
def StackEnv.get : {s : FSig} → {fnSigs : List FSig} → StackEnv fnSigs → FMem s fnSigs → Nat
  | _, _, .cons n _, .here => n
  | _, _, .cons _ S, .there m => S.get m

/-- The stack bytes used by the calls inside `e` beyond the frame that runs `e`, as
`Exp.stackBytes` counts them, with each call by signature counting the bytes that `stacks` gives its
callee. -/
def Exp.stackBytesSig (frameModel : FrameModel) (stacks : StackEnv fnSigs) : {varTypes : List Ty} → {t : Ty} → Exp fnSigs varTypes t → Nat
  | _, _, .atom _ => 0
  | _, _, .let_ e₁ e₂ => max (e₁.stackBytesSig frameModel stacks) (e₂.stackBytesSig frameModel stacks)
  | _, _, .ite _ e₁ e₂ => max (e₁.stackBytesSig frameModel stacks) (e₂.stackBytesSig frameModel stacks)
  | _, _, .prim _ _ => 0
  | _, _, .callB _ body _ =>
    frameModel.frame (frameWords (calleeWords body)) + body.stackBytesSig frameModel stacks
  | _, _, .ok _ => 0
  | _, _, .err _ => 0
  | _, _, .match_ _ eE eO => max (eE.stackBytesSig frameModel stacks) (eO.stackBytesSig frameModel stacks)
  | _, _, .ext sig _ => sig.cStack
  | _, _, .extMut sig _ k => max sig.cStack (k.stackBytesSig frameModel stacks)
  | _, _, .mk _ _ => 0
  | _, _, .read _ => 0
  | _, _, .assign _ _ k => k.stackBytesSig frameModel stacks
  | _, _, .case _ _ eP eQ => max (eP.stackBytesSig frameModel stacks) (eQ.stackBytesSig frameModel stacks)
  | _, _, .put _ _ _ k => k.stackBytesSig frameModel stacks
  | _, _, .take (dflt := _) _ _ k => k.stackBytesSig frameModel stacks
  | _, _, .borrowShr _ body k => max (body.stackBytesSig frameModel stacks) (k.stackBytesSig frameModel stacks)
  | _, _, .borrowMut _ body k => max (body.stackBytesSig frameModel stacks) (k.stackBytesSig frameModel stacks)
  | _, _, .borrowMut2 _ body k => max (body.stackBytesSig frameModel stacks) (k.stackBytesSig frameModel stacks)
  | _, _, .callRefB _ _ body _ k =>
    max (frameModel.frame (frameWords (calleeWords body)) + body.stackBytesSig frameModel stacks) (k.stackBytesSig frameModel stacks)
  | _, _, .call m _ => stacks.get m
  | _, _, .callRef m _ k => max (stacks.get m) (k.stackBytesSig frameModel stacks)
  | _, _, .guard _ => 0
  | _, _, .loop _ _ _ c body k => max (max (c.stackBytesSig frameModel stacks) (body.stackBytesSig frameModel stacks)) (k.stackBytesSig frameModel stacks)

/-- `Exp.stack` with each call by signature counting the bytes that `stacks` gives its callee. -/
def Exp.stackSig {varTypes : List Ty} {t : Ty} (frameModel : FrameModel) (stacks : StackEnv fnSigs)
    (e : Exp fnSigs varTypes t) : Nat :=
  frameModel.frame (frameWords (ctxSlotW varTypes + e.slotWords)) + e.stackBytesSig frameModel stacks

/-- Over no signatures, the stack bytes of calls by signature are those of `Exp.stackBytes`. The
proof is an induction over the term, case by case the same sum. -/
theorem Exp.stackBytesSig_nil (frameModel : FrameModel) {varTypes : List Ty} {t : Ty}
    (e : Exp [] varTypes t) : e.stackBytesSig frameModel .nil = e.stackBytes frameModel := by
  induction e
  all_goals try exact nomatch (‹FMem _ []›)
  all_goals simp_all [Exp.stackBytesSig, Exp.stackBytes]

/-- Over no signatures, `Exp.stackSig` is `Exp.stack`. -/
theorem Exp.stackSig_nil (frameModel : FrameModel) {varTypes : List Ty} {t : Ty}
    (e : Exp [] varTypes t) : e.stackSig frameModel .nil = e.stack frameModel := by
  simp only [Exp.stackSig, Exp.stack, Exp.stackBytesSig_nil]

end Millipede
