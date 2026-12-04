module

public import Millipede.Link.SrcImps
public import Millipede.Link.SrcHoist
public import Millipede.Compile.RefDef

@[expose] public section

/-!
# What the driver gives of the function an export runs

A module of the driver's split exports a function that the driver either adds as it is or lowers
from the optimised program. `ExportCode` collects what the link proofs read of that function: its
body passes the compile's checks, its name is one the modules can find again, and the table
lowering holds its hoisted body under its name.
-/

namespace Millipede.Comp.X64

open Millipede.Flat

/-- What the driver gives of the function `f` that an export runs (proof-only evidence): its body
passes `memOk`, the borrow checker and the certificate check and calls each added function with
that function's body, its name is one the modules can find again, and the table lowering with the
added functions holds its hoisted body as a table function of its name. An added function has these
facts from the driver's checks (`ExportCode.of_added`). -/
structure ExportCode (o : Compile.Options) (modOf : String → String) (top : String)
    (extras : FnTable) (p : Program) (f : FnDef) : Prop where
  /-- the body passes `memOk` -/
  memOk : f.body.memOk = true
  /-- the borrow checker accepts the body -/
  wf : f.body.wf = true
  /-- the body's building blocks carry their certificates -/
  certified : f.body.certified = true
  /-- the body calls each added function with that function's body -/
  coh : f.body.Coh extras
  /-- the name is not empty -/
  nonempty : f.name ≠ ""
  /-- the name is not the entry function's -/
  entry : f.name ≠ Mod.entrySym
  /-- the name holds no `#` -/
  hash : '#' ∉ f.name.toList
  /-- the name holds no `%` -/
  pct : '%' ∉ f.name.toList
  /-- the table lowering holds the hoisted body of a call of `f` as table function `g` of its name,
  with the words, frame and block of that call -/
  hoist : f.body.wordRet = true → ∀ l : Compile.Lowered,
    Compile.lowerAt (Mod.optimized o x64Linux p (extras.map (·.name))) = .ok l →
    ∃ (g : Nat) (fn : Flat.Tab.Fn) (fs : List Flat.Tab.Fn),
      Flat.Tab.nameFns fs = (Mod.withExtras [] extras l).tab.funs ∧ fs[g]? = some fn ∧
      (Flat.Tab.hoistS (calleeOf f.name f.body).body fs).2 = fs ∧
      fn.body = (Flat.Tab.hoistS (calleeOf f.name f.body).body fs).1 ∧
      fn.name = f.name ∧ fn.ret = (calleeOf f.name f.body).ret ∧
      fn.words = (callOpsB false f.params).length ∧ fn.frame = (calleeOf f.name f.body).frame ∧
      fn.data = (callFrame f.body).data

end Millipede.Comp.X64
