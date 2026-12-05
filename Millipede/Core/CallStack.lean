module

public import Millipede.Core.StackSig

@[expose] public section

/-!
# The stack bytes of one call

`Exp.callStack` is the stack that one call of a function uses: its frame, its own block of
parameters, result address and data, and the deepest call inside it, where a call by signature
counts the bytes its callee declares. `mp def` records it for each function as `f.callStack`, and
the link proof counts each member of a module by it.
-/

namespace Millipede

/-- The stack bytes used by the calls inside `e` beyond the frame and own data of the activation
that runs `e`, as `Exp.ownStackBytes` counts them, with each call by signature counting the bytes
that `stacks` gives its callee. A callee called by signature keeps its own data in its own stack,
which its declared bytes include. -/
def Exp.ownStackBytesSig {fnSigs : List FSig} (frameModel : FrameModel) (stacks : StackEnv fnSigs) :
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

/-- The stack bytes of one call of a function of signature `s` with body `b`, when the calls inside
`b` by signature use `stacks`: its frame, its own block rounded up to whole words, which holds at
most two words per parameter, the address of the result and the body's own data, and the calls
inside it. The caller holds the arguments and the result in its own data. -/
def Exp.callStack {fnSigs : List FSig} {s : FSig} (frameModel : FrameModel) (stacks : StackEnv fnSigs)
    (b : Exp fnSigs s.params s.ret) : Nat :=
  frameModel.frame (frameWords (calleeWords b)) +
    8 * ((16 * s.params.length + 8 + b.ownData + 7) / 8) + b.ownStackBytesSig frameModel stacks

end Millipede
