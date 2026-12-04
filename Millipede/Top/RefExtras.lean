module

public import Millipede.Top.Modules
public import Millipede.Compile.RefDef
public import Millipede.Compile.LowerTab
public import Millipede.Compile.PadStores

@[expose] public section

/-!
# Added functions with reference parameters

A library module's exports reach the table lowering as added functions, which `Mod.withExtras`
lowers as the callee of a call by value. A function with reference parameters takes the address of
each referent instead, writes its `&mut` referents in place and returns only its declared result,
which is the code its call sites hoist. `Mod.withRefExtras` lowers each added function that has a
reference view in that form, as the callee of a reference call of it from its own parameters, and
every other added function as `Mod.withExtras` does. `Mod.driverSplitRef` is `Mod.driverSplit`
with that lowering, and without reference views it is `Mod.driverSplit` (`Mod.driverSplitRef_nil`).
-/

namespace Millipede

namespace Comp.X64

open Millipede.Flat

/-- The key that the table lowering builds for a reference call of `name` with body `body` and
arguments `args`, as `lowerTA` builds it for `.callRefB`: the callee's name, tail mode and parameter
locations, the watermark past the parameters and the result, the frame, return operands and
argument words of a reference call, and the code around the body for a result through a pointer,
in words, or neither. This is data. -/
def callRefKey {varTypes ps os : List Ty} {r : Ty} (name : String) (body : Exp [] ps (.pair r (.tup os)))
    (args : RArgs varTypes ps os) : CallKey :=
  let callee : CalleeFrame := callRefFrame body args
  let P := callee.paramBytes
  let ops := callOpsR r ps
  if resPtr r then
    ⟨name, callTl r args, callee.paramLocs, P + r.size, P,
      max ops.length (callee.firstFree + body.slotNeed), [.slot RA], ops.length, true,
      ops.length - FR - 1, none, []⟩
  else if refWordRet r then
    ⟨name, callTl r args, callee.paramLocs, P + r.size, P,
      max ops.length (callee.firstFree + body.slotNeed), retSlots RX r.slotN, ops.length, false, 0,
      some (RX, r.slotN), []⟩
  else
    ⟨name, callTl r args, callee.paramLocs, P + r.size, P,
      max ops.length (callee.firstFree + body.slotNeed), [], ops.length, false, 0, none, []⟩

/-- The key of the call of the reference function `d` from its own parameters. -/
abbrev refKey (d : RefDef) : CallKey := callRefKey d.name d.body d.selfArgs

/-- The key of the function that an added function with reference view `d` becomes: the key of
`d`'s self call, with the exit stores `RefDef.padExit` when `exits` holds, which zero the padding
that an export leaves in its caller's memory. A call in a program never has exit stores, so a call
of `d` from its own module reaches this function only when `d` has none. This is data. -/
def refExportKey (d : RefDef) (exits : Bool) : CallKey :=
  { refKey d with exit := if exits then d.padExit else [] }

end Comp.X64

/-- The name of the module that the front gives the imported functions and the functions their
interface definitions call. No module of a link has it, because it is not an identifier. -/
def Mod.importsModule : String := "<imports>"

/-- Whether the added function named `n` is one of the module's own, when `modOf` places each
function in its module: an own function's export runs the exit stores, and an imported function is
lowered as the callee its module's calls reach. -/
def Mod.exitsOf (modOf : String → String) (n : String) : Bool := modOf n != Mod.importsModule

/-- The reference view among `refs` of the function named `n`. -/
def RefDef.find? (refs : List RefDef) (n : String) : Option RefDef := refs.find? (·.name == n)

/-- One step of the fold of `Mod.withRefExtras`: a function `f` with a reference view `d` in `refs`
whose body passes `memOk` is lowered as the callee of the key `refExportKey d`, the self call of `d`
with its exit stores when `own` marks it as one of the module's own, and a function without one as
the callee of a plain call of it. This is data. -/
def Mod.refExtrasStep (T : FnTable) (refs : List RefDef) (own : String → Bool) (st : Flat.LSt)
    (f : FnDef) : Flat.LSt :=
  match RefDef.find? refs f.name with
  | some d =>
    if d.body.memOk then
      let k := Comp.X64.refExportKey d (own d.name)
      (Flat.callM T k d.body.ownData (Flat.lowerTA T d.body d.body.sbt k.tm ⟨k.locs, k.n, k.d⟩ (Flat.slotsIn k.locs))
        (Flat.callOpsR d.ret d.params) 0 st).2
    else st
  | none =>
    if f.body.memOk then
      (Flat.lowerT T (.callB f.name f.body (varArgs f.params f.params id)) .none
        ⟨Flat.paramLocs f.body.wordParam f.params 0 0, Flat.ctxSize f.params, 0⟩ st).2
    else st

/-- The lowered program `l` with the functions `extras` added as `Mod.withExtras` adds them, except
that a function with a reference view in `refs` is added as the callee of a reference call, whose
code takes each reference parameter's address and returns only the declared result. -/
def Mod.withRefExtras (T : FnTable) (extras : FnTable) (refs : List RefDef) (own : String → Bool)
    (l : Compile.Lowered) :
    Compile.Lowered :=
  let st0 : Flat.LSt := ⟨l.tab.funs.foldl (fun t f =>
    (Flat.Tab.addFnT { f with name := (f.name.splitOn "#").headD f.name } t).2) ⟨#[], ∅⟩, ∅⟩
  let st := extras.foldl (Mod.refExtrasStep (T ++ extras) refs own) st0
  { l with tab := { l.tab with funs := Flat.Tab.nameFns st.t.fns.toList } }

/-- Without reference views, `Mod.withRefExtras` adds the functions as `Mod.withExtras` does. -/
theorem Mod.withRefExtras_nil (T extras : FnTable) (own : String → Bool) (l : Compile.Lowered) :
    Mod.withRefExtras T extras [] own l = Mod.withExtras T extras l := (rfl)

/-- The names that the added functions `extras` call with reference arguments and that have no
reference view in `refs`, which a module may not import, because its import is the callee by value
(`Mod.openImpsNamed`). A function with a reference view is added as the callee of a reference
call, so a module may import it. This is data. -/
def Mod.byValueCallees (extras : FnTable) (refs : List RefDef) : List String :=
  (extras.flatMap fun f => f.body.refCallees extras).filter fun n => (RefDef.find? refs n).isNone

/-- Without reference views, every name the added functions call with reference arguments is a
callee by value. -/
theorem Mod.byValueCallees_nil (extras : FnTable) :
    Mod.byValueCallees extras [] = extras.flatMap fun f => f.body.refCallees extras :=
  List.filter_eq_self.2 fun _ _ => rfl

/-- Whether the program `q` calls with reference arguments, in its `init` or `step` and outside the
bodies of the added functions it calls, only added functions of `extras` that have a reference view
in `refs`, which `Mod.withRefExtras` lowers as the callee such a call hoists. -/
def Mod.extrasByRef (extras : FnTable) (refs : List RefDef) (q : Program) : Bool :=
  (q.init.refCallees extras ++ q.step.refCallees extras).all fun n =>
    (extras.get? n).isNone || (RefDef.find? refs n).isSome

/-- Without reference views, `Mod.extrasByRef` is `Mod.extrasByValue`. -/
theorem Mod.extrasByRef_nil (extras : FnTable) (q : Program) :
    Mod.extrasByRef extras [] q = Mod.extrasByValue extras q := by
  simp [Mod.extrasByRef, Mod.extrasByValue, RefDef.find?]

/-- `Mod.driverSplit` with the added functions that have a reference view in `refs` lowered in
their reference form (`Mod.withRefExtras`), so that the program may also call those with reference
arguments (`Mod.extrasByRef`). -/
def Mod.driverSplitRef (o : Compile.Options) (modOf : String → String) (top : String)
    (extras : FnTable) (refs : List RefDef) (p : Program) (t : Target) : Except String (List Src) := do
  let q := Mod.optimized o t p (extras.map (·.name))
  let l ← Compile.lowerAt q
  Mod.checkExtras extras
  let cp := Mod.privatize modOf top o.opt.noInline (Mod.withRefExtras [] extras refs (Mod.exitsOf modOf) l)
  let srcs ← Mod.split (cp.modOf modOf) top "program" ⟨"", "", [], []⟩ cp.lowered (extras ++ Mod.coreDefs q)
  unless Mod.foldCheck l (Mod.combined srcs).1 cp.origOf do
    throw "modules: the modules' functions do not renumber the program's"
  unless srcs.getLast?.any (·.top.isSome) do
    throw "modules: the last module does not hold the entry function"
  let tab := (Mod.withRefExtras [] extras refs (Mod.exitsOf modOf) l).tab
  let funs := (Lin.linearizeTab tab l.mainData).funs
  let idx := Mod.openIdx funs
  let rcs := Mod.byValueCallees extras refs
  unless Mod.keepsTab l tab && Mod.extrasByRef extras refs q do
    throw "modules: the added functions move a function of the program, or the program passes references to one"
  unless srcs.all (fun s => Mod.openCheck funs tab.funs.length idx cp.origOf rcs s &&
      Mod.openEntryCheck funs tab.funs.length idx cp.origOf s) do
    throw "modules: a module's functions do not renumber the program's with the added functions"
  pure srcs

/-- Without reference views, `Mod.driverSplitRef` is `Mod.driverSplit`. -/
theorem Mod.driverSplitRef_nil (o : Compile.Options) (modOf : String → String) (top : String)
    (extras : FnTable) (p : Program) (t : Target) :
    Mod.driverSplitRef o modOf top extras [] p t = Mod.driverSplit o modOf top extras p t := by
  simp [Mod.driverSplitRef, Mod.driverSplit, Mod.withRefExtras_nil, Mod.extrasByRef_nil,
    Mod.byValueCallees_nil]

end Millipede
