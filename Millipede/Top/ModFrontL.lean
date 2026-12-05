module

public import Millipede.Top.ModFrontI

@[expose] public section

/-!
# The compiler of one module, lowering its library by signature

`Mod.buildL` compiles one module from a `ModSrcI` and from the signatures that the earlier modules'
compiles recorded for their exports, without reading any body of another module. Every call, of an
own member or of an import, is lowered by the callee's signature and convention (`callSigCode`, and
for a call with reference arguments its sibling in `Flat.lowerMA`), and every own member of the
module's library is compiled once, as a function whose entry and result follow the convention its
types give it.

`Mod.frontL` is the part before the backend. It first optimises the library and the root with the
local Core passes (`ModSrcI.optimize` at `Mod.libOptL`), which inline no call, and compiles the source module when the optimised one is refused.
It then builds the table of the module's functions in four steps. The empty callee of each import
(`Flat.importFn`) takes the first numbers. Each own member follows in definition order: a member
without a reference view by `Flat.addFnSig` at its type convention (`SigConv.ofTypes`), and a member
with one by `Mod.addRefMember`, which takes each reference parameter as the address of its referent
and writes the `&mut` referents in place, at the convention of its modes (`SigConv.ofModes`). Each
function that returns its result through memory, or has `&mut` referents, ends with the stores that
zero their padding. The root's `init` and `step` form the entry function. A call by signature hoists
an empty callee of the callee's symbol, so last `Flat.resolveOwn` sends each call of an own member to
the compiled function and drops the empty callee.

The front refuses a module that declares C functions, a root module that exports, a module whose own
functions or imports share a name, an export whose interface names another member or records another
convention than the member's types give, a reference member whose body keeps another set of owned
parameters in frame slots than its types give, an export that may leave padding in its caller's memory
that no exit store zeroes, a term outside the lowered fragment, and a table in which a call of an
import is lowered at another signature than its interface's. `Mod.buildL` also refuses an import whose
recorded signature has another convention than its interface or more stack than its ceiling
(`ModSrcI.firstSigOff`) and an export that another module could not call because its bound is not
certified or it returns more than two words (`Mod.exportCallable`).

## Theorem map

`Mod.buildL_run` says what a successful build ran: the front of the optimised or the source module
(`Mod.frontL_ok`), then `Mod.compile`, whose exports passed `Mod.exportCallable`. `Mod.frontLOf_shape` is the inversion of a successful front: the
unit's functions are the resolved table without the imports' callees, its imports are the interfaces'
names, the table begins with the imports' callees, and each own member's function is the one its
compile step made. `Mod.frontL_top` says that a module with a root program keeps the entry function.
-/

namespace Millipede

open Flat

/-! ## Members of a library -/

/-- The symbol of member `mem` of a library, or `none` for an import. -/
def FLib.name? {importSigs : List FSig} : {fnSigs : List FSig} → {s : FSig} → FLib importSigs fnSigs → FMem s fnSigs → Option String
  | _, _, .nil, _ => none
  | _, _, .cons _ n _ _ _, .here => some n
  | _, _, .cons L _ _ _ _, .there m => L.name? m

/-- Every member of a signature list with its signature, by index. This is data. -/
def FMem.all : (fnSigs : List FSig) → List ((s : FSig) × FMem s fnSigs)
  | [] => []
  | s :: fnSigs => ⟨s, .here⟩ :: (FMem.all fnSigs).map fun ⟨s', m⟩ => ⟨s', .there m⟩

/-- The call targets of a body's callees, each the target of the member it is renamed to. -/
def FRen.targets {fnSigs : List FSig} (targets : List CallTarget) :
    {bodySigs : List FSig} → FRen bodySigs fnSigs → List CallTarget
  | _, .nil => []
  | _, .cons m ρ => targets.getD m.idx default :: FRen.targets targets ρ

theorem FRen.targets_getD {fnSigs : List FSig} (targets : List CallTarget) :
    ∀ {bodySigs : List FSig} (ρ : FRen bodySigs fnSigs) {s : FSig} (c : FMem s bodySigs),
      (FRen.targets targets ρ).getD c.idx default = targets.getD (ρ.get c).idx default
  | _, .cons _ _, _, .here => by simp [FRen.targets, FMem.idx, FRen.get]
  | _, .cons _ ρ, _, .there c => by
    simpa [FRen.targets, FMem.idx, FRen.get] using FRen.targets_getD targets ρ c

namespace ModSrcI

/-- The reference view of the member numbered `i`, if the module has one. -/
def refAt (m : ModSrcI) (i : Nat) : Option (RefView m.ownSigs) := m.refs.find? (·.mem.idx == i)

/-- The convention that the types of member `mem` give it: that of the modes of its reference view
when it has one, and that of its parameter and result types otherwise. -/
def typeConv (m : ModSrcI) {s : FSig} (mem : FMem s m.ownSigs) : SigConv :=
  match m.refAt mem.idx with
  | some v => SigConv.ofModes v.modes v.ret
  | none => SigConv.ofTypes s.params s.ret

/-- The call target of each member of the module's signatures, by index: an own member's symbol at
its type convention, and an import's symbol at its interface's convention. -/
def targetsL (m : ModSrcI) : List CallTarget :=
  (FMem.all m.ownSigs).map fun ⟨_, mem⟩ =>
    match m.own.name? mem with
    | some n => ⟨n, m.typeConv mem⟩
    | none =>
      match m.imports[mem.idx - (m.ownSigs.length - m.imports.length)]? with
      | some x => ⟨x.decl.name, x.decl.conv⟩
      | none => default

/-- The empty callee that a call by signature of each import hoists, in order. A call with reference
arguments receives the declared result, so the callee has the interface's declared result type. -/
def importFns (m : ModSrcI) : List Tab.Fn :=
  m.imports.map fun x => importFn ⟨x.decl.name, x.decl.conv⟩ x.decl.fsig.params x.res

/-- The names of the module's own members, in index order. -/
def ownNames (m : ModSrcI) : List String := (FMem.all m.ownSigs).filterMap fun ⟨_, mem⟩ => m.own.name? mem

end ModSrcI

/-! ## Compiling a member -/

/-- The stores at the exit of a function whose result of type `r` comes back through the result
pointer, which is then in `RA`, that zero the padding of the result in its caller's memory. -/
def resultExit (retPtr : Bool) (r : Ty) : List Stmt :=
  if retPtr && !r.data.shape.padFree then padStores (Shape.padBits r.data.shape) (.slot RA) else []

/-- `Flat.addFnSig` with the stores `exit` run after the function's code, which is `addFnSig` itself
when there are none. -/
def addFnSigExit (targets : List CallTarget) (tg : CallTarget) {fnSigs : List FSig} {ps : List Ty} {r : Ty}
    (body : Exp fnSigs ps r) (exit : List Stmt) (st : LSt) : Nat × LSt :=
  if exit.isEmpty then addFnSig [] targets tg body st else
  let fr := fnFrameSig tg.conv body
  let rb := seqM (fnCodeSig [] targets tg.conv body) (emitM (seqAll exit)) st
  let frame := max (sigOps tg.conv ps).length
    (fr.firstFree + max (if tg.conv.retPtr then 1 else r.slotN) body.slotNeed)
  let ret := if tg.conv.retPtr then [.slot RA] else retSlots fr.firstFree r.slotN
  let added := Tab.addFnT ⟨tg.sym, frame, rb.1, ret, (sigOps tg.conv ps).length, fr.data⟩ rb.2.t
  (added.1, { rb.2 with t := added.2 })

/-- The key of the function compiled for a reference member with symbol `name`, body `body` and
the modes of `args`, its own parameters: the key of a reference call of the member from its own
parameters, with the exit stores `exit`. Each parameter arrives in one word, the value of a word
parameter and otherwise the address of its referent, the `&mut` referents are written in place and
only the declared result comes back. This is data. -/
def refMemberKey {fnSigs : List FSig} {ps os : List Ty} {r : Ty} (name : String)
    (body : Exp fnSigs ps (.pair r (.tup os))) (args : RArgs ps ps os) (exit : List Stmt) : CallKey :=
  let callee : CalleeFrame := callRefFrame body args
  let P := callee.paramBytes
  let ops := callOpsR r ps
  let fr := max ops.length (callee.firstFree + body.slotNeed)
  if resPtr r then
    ⟨name, callTl r args, callee.paramLocs, P + r.size, P, fr, [.slot RA], ops.length, true,
      ops.length - FR - 1, none, exit⟩
  else if refWordRet r then
    ⟨name, callTl r args, callee.paramLocs, P + r.size, P, fr, retSlots RX r.slotN, ops.length, false, 0,
      some (RX, r.slotN), exit⟩
  else
    ⟨name, callTl r args, callee.paramLocs, P + r.size, P, fr, [], ops.length, false, 0, none, exit⟩

/-- The stores at the exit of a reference member with modes `modes` and declared result `r` that
zero the padding of its `&mut` referents and of a result through memory. -/
def refExit {ps os : List Ty} (modes : RModes ps os) (r : Ty) : List Stmt :=
  modes.padExit ++ resultExit (resPtr r) r

namespace Mod

/-- The function of a reference member with symbol `name`, modes `modes` and body `body`, added to
the functions made so far unless an equal one is there, with its index. Its code is the code of the
callee of the key `refMemberKey`, with its body lowered by signature at the call targets `targets`. -/
def addRefMember (targets : List CallTarget) (name : String) {fnSigs : List FSig} {ps os : List Ty} {r : Ty}
    (modes : RModes ps os) (body : Exp fnSigs ps (.pair r (.tup os))) (st : LSt) : Nat × LSt :=
  let k := refMemberKey name body (varRArgs modes) (refExit modes r)
  addKeyM k (k.n + body.ownData)
    (k.codeM (lowerTA (targets := targets) [] body body.sbt k.tm ⟨k.locs, k.n, k.d⟩ (slotsIn k.locs))) st

/-- Whether the body `body` of a reference member with modes `modes` keeps in frame slots exactly
the owned parameters that the types give as words, so the reference member's code takes its
arguments at the convention of its modes. -/
def refWordsOk {fnSigs : List FSig} {ps os : List Ty} {t : Ty} (modes : RModes ps os) (body : Exp fnSigs ps t) : Bool :=
  modes.convKinds body.wordParam 0 == modes.convKinds (Ty.wordAt ps) 0

/-- The compile of member `mem` of module `m`, which has the body `B`, into the table `st`: its
index, or a refusal. -/
def addMember (m : ModSrcI) {s : FSig} (mem : FMem s m.ownSigs) (name : String) (B : BodyAt m.ownSigs s)
    (st : LSt) : Except String (Nat × LSt) := do
  let targets := FRen.targets m.targetsL B.fnRen
  unless B.body.memOk && B.body.certified do
    throw s!"module {m.name}: function {name} is outside the lowered fragment: {(B.body.memWhy).getD "a term without a certificate of its law"}"
  match m.refAt mem.idx with
  | some v =>
    match m.own.body v.mem with
    | some Bv =>
      unless refWordsOk v.modes Bv.body do
        throw s!"module {m.name}: reference function {name} keeps other parameters in frame slots than its types give"
      pure (addRefMember (FRen.targets m.targetsL Bv.fnRen) name v.modes Bv.body st)
    | none => throw s!"module {m.name}: the reference view of {name} names an import"
  | none =>
    unless decide (REXT + s.params.length ≤ FR) do
      throw s!"module {m.name}: function {name} has more parameters than the fixed slots pass"
    let c := SigConv.ofTypes s.params s.ret
    pure (addFnSigExit targets ⟨name, c⟩ B.body (resultExit c.retPtr s.ret) st)

/-- The own members of module `m` compiled into the table `st` in definition order, each with its
symbol and index, or the first refusal. -/
def addMembers (m : ModSrcI) (st : LSt) : Except String (List (String × Nat) × LSt) :=
  (FMem.all m.ownSigs).reverse.foldlM (fun (acc, st) ⟨_, mem⟩ =>
    match m.own.name? mem, m.own.body mem with
    | some n, some B => do
      let r ← addMember m mem n B st
      pure (acc ++ [(n, r.1)], r.2)
    | _, _ => pure (acc, st)) ([], st)

/-- The main statement of the entry function of root `r` into the table form, at the call targets
`targets`: the root's block, `init`, then the steps forever, each handing back the root in place
when it can and through a temporary otherwise. -/
def mainL {ownSigs : List FSig} (targets : List CallTarget) (r : LibRootI ownSigs) : LM :=
  let S := r.State.size
  let step : LM :=
    if r.step.Conf (.whole 0) then lowerTA (targets := targets) [] r.step r.step.sbt (.whole 0) ⟨[.own 0], S, 0⟩ (slotsIn [.own 0])
    else seqM (lowerTA (targets := targets) [] r.step r.step.sbt .none ⟨[.own 0], S + S, S⟩ (slotsIn [.own 0]))
      (emitM (copyM S 0 S))
  seqM (emitM (.block BP))
    (seqM (lowerTA (targets := targets) [] r.init r.init.sbt .none ⟨[], S, 0⟩ (slotsIn []))
      (whileM (emitM .skip) (.imm 1) step))

/-- The data bytes of the entry function of root `r`: the root, and the larger of `init`'s data and
a step's data above a second copy of the root. -/
def LibRootI.mainData {ownSigs : List FSig} (r : LibRootI ownSigs) : Nat :=
  r.State.size + max r.init.ownData (r.State.size + r.step.ownData)

/-- The unfinished table of module `m`: the imports' callees at the first numbers, each own member's
function, and the entry function's main statement when the module has a root, or the first refusal.
This is data. -/
structure TableL where
  /-- the functions, before own calls are resolved -/
  funs : List Tab.Fn
  /-- the symbol of each own member and the number of its function -/
  members : List (String × Nat)
  /-- the entry function, when the module has a root -/
  top : Option Top

/-- The table of module `m` (`Mod.TableL`). -/
def tableL (m : ModSrcI) : Except String TableL := do
  let st0 : LSt := ⟨m.importFns.foldl (fun t f => (Tab.addFnT f t).2) ⟨#[], ∅⟩, ∅⟩
  let (members, st) ← addMembers m st0
  match m.root with
  | none => pure ⟨st.t.fns.toList, members, none⟩
  | some r =>
    unless r.init.memOk && r.step.memOk && r.init.certified && r.step.certified do
      throw s!"module {m.name}: the root program is outside the lowered fragment"
    let rm := mainL m.targetsL r st
    pure ⟨rm.2.t.fns.toList, members,
      some ⟨rm.1, FR + max r.init.slotNeed r.step.slotNeed, LibRootI.mainData r⟩⟩

/-- The functions `fns` named for the module's objects (`Tab.nameFns`), with the function numbered
`j` of each pair `(n, j)` of `names` named `n`, so each own member keeps its symbol. -/
def nameL (fns : List Tab.Fn) (names : List (String × Nat)) : List Tab.Fn :=
  names.foldl (fun fs (n, j) => fs.modify j fun f => { f with name := n }) (Tab.nameFns fns)

/-- Whether the export `e` of module `m` is the member its interface names, at the convention its
types give, hands back `&mut` referents exactly when the member's reference view has some, and
leaves no padding in its caller's memory that its exit stores do not zero. -/
def exportOk (m : ModSrcI) (e : ExportI m.ownSigs) : Bool :=
  m.own.name? e.mem == some e.conv.decl.name && e.conv.decl.conv == m.typeConv e.mem &&
    e.conv.outs.isEmpty == ((m.refAt e.mem.idx).map (·.outs.isEmpty)).getD true &&
    match m.refAt e.mem.idx with
    | some v => v.outs.all referentCanon && resultCanon v.ret
    | none => resultCanon e.conv.decl.fsig.ret

/-- The unit of module `m` before the backend, without the Core passes (`Mod.frontL` adds them). -/
def frontLOf (m : ModSrcI) : Except String Src := do
  unless m.cImports.isEmpty do
    throw s!"module {m.name}: it declares C functions, which this build does not compile"
  if m.root.isSome && !m.exports.isEmpty then
    throw s!"module {m.name}: the module with the root program exports"
  let names := m.ownNames ++ m.imports.map (·.decl.name)
  unless names.Nodup do
    throw s!"module {m.name}: two of its functions or imports have the same name"
  if let some e := m.exports.find? (!exportOk m ·) then
    throw s!"module {m.name}: export {e.conv.decl.name} is another member, has another convention than its types give, or may leave padding in its caller's memory"
  let tab ← tableL m
  let n := m.imports.length
  let fns := resolveOwn tab.funs
  unless fns.take n == m.importFns && (fns.drop n).all (!·.isImport) do
    throw s!"module {m.name}: a call of an import is lowered at another signature than its interface's"
  let named := nameL fns (tab.members.map fun (s, j) => (s, resolveIdx tab.funs j))
  pure { prog := "program", name := m.name, fns := named.drop n, imports := m.imports.map (·.decl.name),
         deps := [], top := tab.top.map fun t => { t with main := t.main.mapCalls (resolveIdx tab.funs) },
         info := none, decls := m.decls,
         convs := tab.members.map fun (s, _) => (s, ((m.targetsL.find? (·.sym == s)).map (·.conv)).getD {}) }

/-- The library optimiser of a module compiled under options `o`: the enabled local passes at the
x64 cost model, without inlining. A call of an own member stays a call, as a call of an import does. -/
def libOptL (o : Compile.Options) : Opt.LibOpt := { libOpt o with inline := false }

/-- The unit of module `m` before the backend, under options `o`: `Mod.frontLOf` of the module
optimised by `Mod.libOptL o`, or of the source module when that refuses the optimised one. -/
def frontL (o : Compile.Options) (m : ModSrcI) : Except String Src :=
  match frontLOf (m.optimize (libOptL o)) with
  | .ok s => .ok s
  | .error _ => frontLOf m

/-- Whether the compiled signature `sg` may be called from another module when it carries the name
of one of the exports of `m`: its bound is certified and it returns at most two words. -/
def exportCallable (m : ModSrcI) (sg : Sig) : Bool :=
  !m.exports.any (·.conv.decl.name == sg.name) || (sg.pot.isSome && decide (sg.rets ≤ 2))

/-- The compiler of one module for x64 Linux that lowers its library by signature: from options `o`,
the module's source `m` and the signatures `sigs` of the functions that earlier modules export, it
refuses an import whose signature has another convention than its interface or more stack than its
interface's ceiling, compiles the unit that `Mod.frontL` gives with `Mod.compile`, refuses an export
that another module could not call (`Mod.exportCallable`) and records the declarations `m.decls` in
the output. -/
def buildL (o : Compile.Options) (m : ModSrcI) (sigs : String → Option Sig) : Except String Out := do
  if let some n := m.firstSigOff sigs then
    throw s!"module {m.name}: the signature of import {n} records another convention or more stack than its interface"
  let s ← frontL o m
  let out ← compile (x64Tgt o) o s sigs
  unless out.exports.all (exportCallable m) do
    throw s!"module {m.name}: an export has no certified bound or returns more than two words"
  pure (out.recordDecls m.decls)

/-- The modules `ms` compiled in order by `Mod.buildL` under options `o`, each against the
signatures that the modules before it export, or the first refusal. -/
def buildAllL (o : Compile.Options) (ms : List ModSrcI) : Except String (List Out) :=
  ms.foldlM (fun outs m => do pure (outs ++ [← buildL o m (sigsOf outs)])) []

/-- What a successful `Mod.frontLOf` of module `m` gives as the unit `s`, from the table `tab` of
`Mod.tableL` (proof-only evidence). -/
structure FrontLShape (m : ModSrcI) (s : Src) (tab : TableL) : Prop where
  /-- the table is the module's -/
  table : tableL m = .ok tab
  /-- the module declares no C function -/
  noC : m.cImports = []
  /-- a module with a root program exports nothing -/
  rootNoExports : m.root.isSome = true → m.exports = []
  /-- the module's own functions and imports have distinct names -/
  nodup : (m.ownNames ++ m.imports.map (·.decl.name)).Nodup
  /-- every export is its interface's member at its type convention, and leaves no padding -/
  exportsOk : ∀ e ∈ m.exports, exportOk m e = true
  /-- the resolved table begins with the imports' callees -/
  importFns : (resolveOwn tab.funs).take m.imports.length = m.importFns
  /-- no other function of the resolved table is the empty callee of a call by signature -/
  noStub : ∀ f ∈ (resolveOwn tab.funs).drop m.imports.length, f.isImport = false
  /-- the unit's imports are the interfaces' names -/
  imports : s.imports = m.imports.map (·.decl.name)
  /-- the unit's functions are the resolved table, named, without the imports' callees -/
  fns : s.fns = (nameL (resolveOwn tab.funs) (tab.members.map fun (n, j) => (n, resolveIdx tab.funs j))).drop
    m.imports.length
  /-- the unit's entry function is the table's, with its calls resolved -/
  top : s.top = tab.top.map fun t => { t with main := t.main.mapCalls (resolveIdx tab.funs) }
  /-- the unit records for each own member's symbol the convention of its call target -/
  convs : s.convs = tab.members.map fun (n, _) => (n, ((m.targetsL.find? (·.sym == n)).map (·.conv)).getD {})

/-- A successful `Mod.frontLOf` is the unit of its table, after its checks passed (`FrontLShape`). -/
theorem frontLOf_shape {m : ModSrcI} {s : Src} (h : frontLOf m = .ok s) : ∃ tab, FrontLShape m s tab := by
  unfold frontLOf at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  -- the checks before the table pass
  have hc : m.cImports.isEmpty = true := by
    cases hc : m.cImports.isEmpty
    · simp only [hc, Bool.false_eq_true, ite_false] at h; cases h
    · rfl
  have hr : (m.root.isSome && !m.exports.isEmpty) = false := by
    cases hr : (m.root.isSome && !m.exports.isEmpty)
    · rfl
    · simp only [hc, hr, ite_true] at h; cases h
  have hn : (m.ownNames ++ m.imports.map (·.decl.name)).Nodup := by
    by_cases hn : (m.ownNames ++ m.imports.map (·.decl.name)).Nodup
    · exact hn
    · simp only [hc, hr, hn, ite_true, ite_false, Bool.false_eq_true] at h; cases h
  simp only [hc, hr, hn, ite_true, ite_false, Bool.false_eq_true] at h
  have he : ∀ e ∈ m.exports, exportOk m e = true := fun e he' => by
    cases hx : exportOk m e with
    | true => rfl
    | false =>
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1
        ((List.find?_isSome (p := fun x => !exportOk m x)).2 ⟨e, he', by simp [hx]⟩)
      simp only [ha] at h; cases h
  have hf : List.find? (fun x => !exportOk m x) m.exports = none :=
    List.find?_eq_none.2 fun e he' => by simp [he e he']
  simp only [hf] at h
  -- the table, then the check of its imports' callees
  cases ht : tableL m with
  | error e => simp only [ht] at h; cases h
  | ok tab =>
    simp only [ht] at h
    split at h
    · rename_i hi
      cases h
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.not_eq_true'] at hi
      refine ⟨tab, ht, by simpa using hc, fun h' => ?_, hn, he, hi.1, hi.2, rfl, rfl, rfl, rfl⟩
      cases hx : m.exports with
      | nil => rfl
      | cons e es => simp [hx, h'] at hr
    · cases h

/-- A successful `Mod.frontL` is `Mod.frontLOf` of the module optimised by `Mod.libOptL o` or of
the source module, either of which has the source's meaning (`ModSrcI.optimize_sem`). -/
theorem frontL_ok {o : Compile.Options} {m : ModSrcI} {s : Src} (h : frontL o m = .ok s) :
    ∃ m', (m' = m.optimize (libOptL o) ∨ m' = m) ∧ frontLOf m' = .ok s := by
  unfold frontL at h
  split at h
  · rename_i h'; cases h; exact ⟨_, .inl rfl, h'⟩
  · exact ⟨m, .inr rfl, h⟩

/-- A successful build compiled the unit of a successful front with `Mod.compile` and recorded the
module's declarations in the compile's output. -/
theorem buildL_run {o : Compile.Options} {m : ModSrcI} {sigs : String → Option Sig} {out : Out}
    (h : buildL o m sigs = .ok out) : m.firstSigOff sigs = none ∧ ∃ s out₀, frontL o m = .ok s ∧
      compile (x64Tgt o) o s sigs = .ok out₀ ∧ out₀.exports.all (exportCallable m) = true ∧
      out = out₀.recordDecls m.decls := by
  unfold buildL at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h; · cases h
  rename_i hs
  have hs0 : m.firstSigOff sigs = none := by
    cases hs' : m.firstSigOff sigs
    · rfl
    · exact (hs _ hs').elim
  refine ⟨hs0, ?_⟩
  cases hf : frontL o m with
  | error e => simp [hf] at h
  | ok s =>
    simp only [hf] at h
    cases hc : compile (x64Tgt o) o s sigs with
    | error e => simp [hc] at h
    | ok out₀ =>
      simp only [hc] at h
      split at h
      · rename_i hx
        exact ⟨s, out₀, rfl, hc, hx, by cases h; rfl⟩
      · cases h

/-- A module with a root program that passed the front keeps the entry function in its unit. -/
theorem frontL_top {o : Compile.Options} {m : ModSrcI} {s : Src} (h : frontL o m = .ok s)
    (hr : m.root.isSome = true) : s.top.isSome = true := by
  obtain ⟨m', hm', hf⟩ := frontL_ok h
  have hr' : m'.root.isSome = true := by rcases hm' with rfl | rfl <;> simp [ModSrcI.optimize, hr]
  obtain ⟨tab, F⟩ := frontLOf_shape hf
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hr'
  have ht := F.table
  unfold tableL at ht
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, hr] at ht
  rw [F.top]
  split at ht; · cases ht
  split at ht
  · cases ht; simp
  · cases ht

end Mod

end Millipede
