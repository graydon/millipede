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

/-- The bytes of a function's own block, rounded up to whole words: at most a word per parameter,
the address of the result, the result's bytes and the body's own data. It is at least the `data` of
the function's compiled frame. -/
def Exp.ownBlock {fnSigs : List FSig} {s : FSig} (b : Exp fnSigs s.params s.ret) : Nat :=
  8 * ((8 * s.params.length + 8 + s.ret.size + b.ownData + 7) / 8)

/-- The stack bytes of one call of a function of signature `s` with body `b`, when the calls inside
`b` by signature use `stacks`: its frame, its own block (`Exp.ownBlock`) and the calls inside it.
The caller holds the arguments and the result in its own data. -/
def Exp.callStack {fnSigs : List FSig} {s : FSig} (frameModel : FrameModel) (stacks : StackEnv fnSigs)
    (b : Exp fnSigs s.params s.ret) : Nat :=
  frameModel.frame (frameWords (calleeWords b)) + b.ownBlock + b.ownStackBytesSig frameModel stacks

end Millipede
