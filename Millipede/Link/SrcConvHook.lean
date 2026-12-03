module

public import Millipede.Link.SrcConv
public import Millipede.Link.SrcImps
public import Millipede.Link.SrcOpen
public import Millipede.Compile.LowerCallRefHook

@[expose] public section

/-!
# The import side of a call with reference arguments

An importing module runs a call of an import in one step, by the hook of the import's meaning
(`Imp.hook`). A call with reference arguments passes each reference as an address, and the callee
leaves each `&mut` parameter's final value in place, so the hook's memory holds those values and the
caller's other live bytes keep theirs. `Flat.RefHookSound` says that a hook answers in this way for
a callee whose result comes back in one or two words, from every call site whose arguments have
given modes, and `Flat.callRefHook` proves that a call through such a hook simulates the Core call.
`importRefHook.Statement` says that the hook of an import that meets the contract `ImpSrcC` of a
reference function answers so, for the modes that the export's parameter kinds spell
(`RModes.paramKinds`); it is the reference analogue of `ImpSrc.hookSound`, which proves the same of
a word-only import.
-/

namespace Millipede.Comp.X64

open Millipede.Flat

/-- The kind of each parameter of modes `modes`: an owned parameter is a word, `&t` a read-only
reference and `&mut t` a writable one. This is data. -/
def _root_.Millipede.RModes.paramKinds : {ps os : List Ty} → RModes ps os → List ParamKind
  | _, _, .nil => []
  | _, _, .own m => .word :: m.paramKinds
  | _, _, .shr m => .ref false :: m.paramKinds
  | _, _, .mut m => .ref true :: m.paramKinds

/-- The hook of an import that meets the contract of a reference function answers for the
function's body. The import is a compiled export of `src`, whose Core function `name` has parameters
`ps`, whose kinds are those of the modes `modes`, and the Core result of the declared result `r`
and the `&mut` values of types `os`; the declared result comes back in one or two words. The
import reads its words at the
locations of the entry map `E`, which pins each parameter to its C argument register. -/
def importRefHook.Statement : Prop :=
  ∀ (k : Nat) (src : ExportSrc) {ps os : List Ty} {r : Ty} (name : String)
    (body : Exp [] ps (.pair r (.tup os))) (hfn : src.fn = ⟨name, ps, .pair r (.tup os), body⟩)
    (modes : RModes ps os) (im : Imp) (E : RegAlloc.LocMap) (n : Nat) (run : RunSetting),
    modes.paramKinds = src.kinds →
    ImpSrcC k (.ofRef src (show src.fn.ret = .pair r (.tup os) by rw [hfn]) .words) im → im.ReadsAt E n →
    (∀ p ∈ E, EntryPin k ps.length p) → ps.length ≤ 6 → refWordRet r = true →
    run.costModel = Millipede.X64.costModel →
    RefHookSound run body modes ((im.before E).hook run.oracle)

end Millipede.Comp.X64
