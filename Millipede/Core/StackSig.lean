module

public import Millipede.Core.Stack

@[expose] public section

/-!
# The stack of calls by signature

A call by signature runs a function whose body the caller does not see, so the caller's stack
bound counts the stack that the callee declares. A stack environment (`StackEnv`) gives each member
of the callee signatures those bytes, counted from the stack pointer at the call, and
`Exp.ownStackBytesSig` is `Exp.ownStackBytes` with each call by signature charged its callee's
bytes.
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

/-- `Exp.ownStackBytes` with each call by signature counting the bytes that `stacks` gives its
callee, which cover the frame the call pushes and everything the callee uses below it. -/
def Exp.ownStackBytesSig (frameModel : FrameModel) (stacks : StackEnv fnSigs) :
    {varTypes : List Ty} → {t : Ty} → Exp fnSigs varTypes t → Nat
  | _, _, .atom _ => 0
  | _, _, .let_ e₁ e₂ => max (e₁.ownStackBytesSig frameModel stacks) (e₂.ownStackBytesSig frameModel stacks)
  | _, _, .ite _ e₁ e₂ => max (e₁.ownStackBytesSig frameModel stacks) (e₂.ownStackBytesSig frameModel stacks)
  | _, _, .prim _ _ => 0
  | _, _, .callB (ps := ps) (r := r) _ body _ =>
    frameModel.frame (frameWords (calleeWords body)) +
      8 * ((8 * ps.length + 8 + r.size + body.ownData + 7) / 8) + body.ownStackBytesSig frameModel stacks
  | _, _, .ok _ => 0
  | _, _, .err _ => 0
  | _, _, .match_ _ eE eO => max (eE.ownStackBytesSig frameModel stacks) (eO.ownStackBytesSig frameModel stacks)
  | _, _, .ext sig _ => sig.cStack
  | _, _, .extMut sig _ k => max sig.cStack (k.ownStackBytesSig frameModel stacks)
  | _, _, .mk _ _ => 0
  | _, _, .read _ => 0
  | _, _, .assign _ _ k => k.ownStackBytesSig frameModel stacks
  | _, _, .case _ _ eP eQ => max (eP.ownStackBytesSig frameModel stacks) (eQ.ownStackBytesSig frameModel stacks)
  | _, _, .put _ _ _ k => k.ownStackBytesSig frameModel stacks
  | _, _, .take (dflt := _) _ _ k => k.ownStackBytesSig frameModel stacks
  | _, _, .borrowShr _ body k => max (body.ownStackBytesSig frameModel stacks) (k.ownStackBytesSig frameModel stacks)
  | _, _, .borrowMut _ body k => max (body.ownStackBytesSig frameModel stacks) (k.ownStackBytesSig frameModel stacks)
  | _, _, .borrowMut2 _ body k => max (body.ownStackBytesSig frameModel stacks) (k.ownStackBytesSig frameModel stacks)
  | _, _, .callRefB (r := r) _ _ body args k =>
    max (frameModel.frame (frameWords (calleeWords body)) +
        8 * ((args.ptrBytes + 8 + r.size + body.ownData + 7) / 8) + body.ownStackBytesSig frameModel stacks)
      (k.ownStackBytesSig frameModel stacks)
  | _, _, .call m _ => stacks.get m
  | _, _, .callRef m _ k => max (stacks.get m) (k.ownStackBytesSig frameModel stacks)
  | _, _, .guard _ => 0
  | _, _, .loop _ _ _ c body k =>
    max (max (c.ownStackBytesSig frameModel stacks) (body.ownStackBytesSig frameModel stacks))
      (k.ownStackBytesSig frameModel stacks)

end Millipede
