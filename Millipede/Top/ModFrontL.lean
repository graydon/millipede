module

public import Millipede.Top.ModFrontI
public import Millipede.Core.CallStack

@[expose] public section

/-!
# The compiler of one module, lowering its library by signature

`Mod.build` compiles one module from a `ModSrcI` and from the signatures that the earlier modules'
compiles recorded for their exports, without reading any body of another module. It splits the
module into parts (`ModSrcI.parts`): one for each own member, in definition order, and one for the
root program. A member's part is a module of its own whose imports are the interfaces of the
member's callees and which exports the member, so a call of an own member is lowered and linked
exactly as a call of an import is. An own member that the module does not export gets an interface
of its own (`ModSrcI.memberIface`) under a symbol prefixed with the module's name, at the convention
its types give and with the module's static charge and stack for it. The parts are compiled in
order by `Mod.buildPart`, each against the signatures of the parts before it.

`Mod.front` is the part of `Mod.buildPart` before the backend. It first optimises the library and
the root with the local Core passes (`ModSrcI.optimize` at `Mod.libOptL`), which inline no call, and
compiles the source part when the optimised one is refused. It then builds the table of the part's
functions. The empty callee of each import (`Flat.importFn`) takes the first numbers. The member
follows: a member without a reference view by `Flat.addFnSig` at its type convention
(`SigConv.ofTypes`), and a member with one by `Mod.addRefMember`, which takes each reference
parameter as the address of its referent and writes the `&mut` referents in place, at the
convention of its modes (`SigConv.ofModes`). A function that returns its result through memory, or
has `&mut` referents, ends with the stores that zero their padding. The root's `init` and `step`
form the entry function.

`Mod.checkModule` refuses a module that declares C functions, a root module that exports, a module
whose own functions or imports share a name, an export whose interface names another member, and a
call by body that names one of the module's functions or imports.
`Mod.checkModule` also refuses an export that may leave padding in its caller's memory that no exit
store zeroes. The front refuses an export that records another convention than the member's types
give, a term outside the lowered fragment,
and a table in which a call is lowered at another signature than its callee's interface.
`Mod.buildPart` also refuses an import whose recorded signature has another convention than its
interface or more stack than its ceiling (`ModSrcI.firstSigOff`) and an export that another module
could not call because its bound is not certified or it returns more than two words
(`Mod.exportCallable`).

## Theorem map

`Mod.buildPart_run` says what a successful build of a part ran: the front of the optimised or the
source part (`Mod.front_ok`), then `Mod.compile`, whose exports passed `Mod.exportCallable`.
`Mod.frontOf_shape` is the inversion of a successful front: the unit's functions are the table
without the imports' callees, its imports are the interfaces' names, and the table begins with the
imports' callees. `Mod.front_top` says that a part with a root program keeps the entry function.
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

/-- Two members of one signature list at the same index are the same member. -/
theorem FMem.eq_of_idx : ∀ {fnSigs : List FSig} {s s' : FSig} (a : FMem s fnSigs) (b : FMem s' fnSigs),
    a.idx = b.idx → (⟨s, a⟩ : (s : FSig) × FMem s fnSigs) = ⟨s', b⟩
  | _ :: _, _, _, .here, .here, _ => rfl
  | _ :: _, _, _, .there a, .there b, h => by
    have := FMem.eq_of_idx a b (by simpa [FMem.idx] using h)
    cases this; rfl
  | _ :: _, _, _, .here, .there b, h => by simp [FMem.idx] at h
  | _ :: _, _, _, .there a, .here, h => by simp [FMem.idx] at h

/-- Where member `mem` of a library lives: among the imports, or as the own member of a name. -/
def FLib.locate {importSigs : List FSig} : {fnSigs : List FSig} → {s : FSig} → FLib importSigs fnSigs →
    FMem s fnSigs → FMem s importSigs ⊕ String
  | _, _, .nil, i => .inl i
  | _, _, .cons _ n _ _ _, .here => .inr n
  | _, _, .cons L _ _ _ _, .there i => L.locate i

/-- The interface at member `i` of the signatures of the interfaces `xs`, with its signature. -/
def IfaceConv.at : (xs : List IfaceConv) → {s : FSig} → FMem s (IfaceConv.sigs xs) →
    {x : IfaceConv // x.decl.fsig = s}
  | x :: _, _, .here => ⟨x, rfl⟩
  | _ :: xs, _, .there i => IfaceConv.at xs i

/-! ## Declared bounds -/

/-- The charges that interfaces `xs` declare, aligned with their signatures. -/
def IfaceConv.costs : (xs : List IfaceConv) → CostEnv (IfaceConv.sigs xs)
  | [] => .nil
  | x :: xs => .cons x.decl.callCost (IfaceConv.costs xs)

/-- The stack bytes per call that interfaces `xs` declare, aligned with their signatures. -/
def IfaceConv.stacks : (xs : List IfaceConv) → StackEnv (IfaceConv.sigs xs)
  | [] => .nil
  | x :: xs => .cons x.decl.stackCeil (IfaceConv.stacks xs)

/-- The stack bytes of each member of `fnSigs` read through the renaming `fnRen` into `fnSigs'`. -/
def StackEnv.pull {fnSigs' : List FSig} (stacks : StackEnv fnSigs') :
    {fnSigs : List FSig} → FRen fnSigs fnSigs' → StackEnv fnSigs
  | _, .nil => .nil
  | _, .cons m fnRen => .cons (stacks.get m) (stacks.pull fnRen)

/-- The stack bytes of one call of each member of a library (`Exp.callStack`), under the stack bytes
of the members before it and of the imports' `stacks`. -/
def FLib.stacks {importSigs : List FSig} (frameModel : FrameModel) :
    {fnSigs : List FSig} → FLib importSigs fnSigs → StackEnv importSigs → StackEnv fnSigs
  | _, .nil, stacks => stacks
  | _, .cons L _ _ fnRen b, stacks => .cons (b.callStack frameModel ((L.stacks frameModel stacks).pull fnRen))
      (L.stacks frameModel stacks)

/-- The charge for one call of each function of module `m`, under the x64 cost model: each import's
declared charge (`IfaceConv.costs`) and each own member's static bound under them (`FLib.cost`). -/
def ModSrcI.costs (m : ModSrcI) : CostEnv m.ownSigs :=
  m.own.cost Millipede.X64.costModel (IfaceConv.costs m.imports)

/-- The stack bytes of one call of each function of module `m`, under the x64 frame model: each
import's declared bytes (`IfaceConv.stacks`) and each own member's under them (`FLib.stacks`). -/
def ModSrcI.stacks (m : ModSrcI) : StackEnv m.ownSigs :=
  m.own.stacks x64Linux.frameModel (IfaceConv.stacks m.imports)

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

/-- The names of the callees that term `e` calls by body, its own calls and those inside the
bodies it calls. This is data. -/
def _root_.Millipede.Exp.byBodyNames {fnSigs : List FSig} : {varTypes : List Ty} → {t : Ty} → Exp fnSigs varTypes t → List String
  | _, _, .let_ e₁ e₂ => e₁.byBodyNames ++ e₂.byBodyNames
  | _, _, .ite _ e₁ e₂ => e₁.byBodyNames ++ e₂.byBodyNames
  | _, _, .match_ _ eE eO => eE.byBodyNames ++ eO.byBodyNames
  | _, _, .extMut _ _ kont => kont.byBodyNames
  | _, _, .callB name body _ => name :: body.byBodyNames
  | _, _, .put _ _ _ kont => kont.byBodyNames
  | _, _, .take (dflt := _) _ _ kont => kont.byBodyNames
  | _, _, .borrowShr _ body kont => body.byBodyNames ++ kont.byBodyNames
  | _, _, .borrowMut _ body kont => body.byBodyNames ++ kont.byBodyNames
  | _, _, .borrowMut2 _ body kont => body.byBodyNames ++ kont.byBodyNames
  | _, _, .assign _ _ kont => kont.byBodyNames
  | _, _, .case _ _ eP eQ => eP.byBodyNames ++ eQ.byBodyNames
  | _, _, .callRefB name _ body _ kont => name :: (body.byBodyNames ++ kont.byBodyNames)
  | _, _, .loop _ _ _ c body kont => c.byBodyNames ++ body.byBodyNames ++ kont.byBodyNames
  | _, _, .callRef _ _ kont => kont.byBodyNames
  | _, _, _ => []

/-- The first name that a call by body in module `m`, in a member's body or in the root, gives its
callee and that is the name of one of the module's own functions or imports, if any. -/
def byBodyClash (m : ModSrcI) : Option String :=
  let names := m.ownNames ++ m.imports.map (·.decl.name)
  let bodies := (FMem.all m.ownSigs).flatMap fun ⟨_, mem⟩ =>
    ((m.own.body mem).map (·.body.byBodyNames)).getD []
  let root := ((m.root.map fun r => r.init.byBodyNames ++ r.step.byBodyNames)).getD []
  (bodies ++ root).find? (· ∈ names)

/-! ## Members as parts -/

/-- The symbol of own member `n`: its name when the module exports it, and otherwise the name after
the module's name, so that the members of different modules have distinct symbols. -/
def memberSym (m : ModSrcI) (n : String) : String :=
  if m.exports.any (·.conv.decl.name == n) then n else m.name ++ "." ++ n

/-- The interface under which the other parts of module `m` call own member `mem` named `n`. An
exported member's is its published interface. Any other member's has the member's symbol, the
convention its types give, a postcondition that always holds, and the module's static charge and
stack for it (`ModSrcI.costs`, `ModSrcI.stacks`), split as its reference view says when it has one. -/
def memberIface (m : ModSrcI) {s : FSig} (mem : FMem s m.ownSigs) (n : String) :
    {x : IfaceConv // x.decl.fsig = s} :=
  match he : m.exports.find? (·.mem.idx == mem.idx) with
  | some e => ⟨e.conv, congrArg Sigma.fst (FMem.eq_of_idx e.mem mem (by simpa using List.find?_some he))⟩
  | none =>
    let decl (fsig : FSig) : IfaceDecl :=
      { name := m.memberSym n, fsig, post := fun _ _ _ => True, conv := m.typeConv mem,
        decl := (m.decls.lookup n).getD ⟨n, 0⟩, ceil := (m.costs.get mem).ceil,
        stackCeil := m.stacks.get mem }
    match hv : m.refAt mem.idx with
    | some v => ⟨.ofRef (decl ⟨v.params, .pair v.ret (.tup v.outs), v.req⟩) v.modes rfl,
        congrArg Sigma.fst (FMem.eq_of_idx v.mem mem (by simpa using List.find?_some hv))⟩
    | none => ⟨.ofValue (decl s), rfl⟩

/-- The interface of member `mem` of the signatures of module `m`: an import's own interface, or
the interface of an own member (`ModSrcI.memberIface`). -/
def ifaceAt (m : ModSrcI) {s : FSig} (mem : FMem s m.ownSigs) : {x : IfaceConv // x.decl.fsig = s} :=
  match m.own.locate mem with
  | .inl i => IfaceConv.at m.imports i
  | .inr n => m.memberIface mem n

/-- The interfaces of the callees of a body, renamed into the signatures of module `m` by `fnRen`. -/
def calleeIfaces (m : ModSrcI) : {bodySigs : List FSig} → FRen bodySigs m.ownSigs →
    {xs : List IfaceConv // IfaceConv.sigs xs = bodySigs}
  | _, .nil => ⟨[], rfl⟩
  | _, .cons mem fnRen =>
    let x := m.ifaceAt mem
    let xs := m.calleeIfaces fnRen
    ⟨x.1 :: xs.1, by simp only [IfaceConv.sigs, x.2, xs.2]⟩

/-- The declarations of module `m`, each own member's also under its symbol. -/
def partDecls (m : ModSrcI) : List (String × Mod.Decl) :=
  m.decls.map (fun (n, d) => (m.memberSym n, d)) ++ m.decls

/-- The part of module `m` that holds own member `mem`, named `n`, with body `B`: a module whose
imports are the interfaces of the body's callees, whose one member is the body under the member's
symbol, and which exports it under the member's interface. -/
def memberPart (m : ModSrcI) {s : FSig} (mem : FMem s m.ownSigs) (n : String) (B : BodyAt m.ownSigs s) :
    ModSrcI :=
  let xs := m.calleeIfaces B.fnRen
  let self := m.memberIface mem n
  { name := self.1.decl.name
    imports := xs.1
    ownSigs := s :: IfaceConv.sigs xs.1
    own := .cons .nil self.1.decl.name s (by rw [xs.2]; exact FRen.id _) B.body
    exports := [⟨self.1, by rw [self.2]; exact .here⟩]
    root := none
    cImports := []
    decls := m.partDecls
    refs := match hv : m.refAt mem.idx with
      | some v => [⟨v.params, v.outs, v.ret, v.req, v.modes, by
          have h : (⟨v.params, .pair v.ret (.tup v.outs), v.req⟩ : FSig) = s :=
            congrArg Sigma.fst (FMem.eq_of_idx v.mem mem (by simpa using List.find?_some hv))
          rw [h]; exact .here⟩]
      | none => [] }

/-- The part of module `m` that holds its root program `r`: a module whose imports are the
interfaces of all the module's members and imports and which holds the root. -/
def rootPart (m : ModSrcI) (r : LibRootI m.ownSigs) : ModSrcI :=
  let xs := m.calleeIfaces (FRen.id m.ownSigs)
  { name := m.name
    imports := xs.1
    ownSigs := IfaceConv.sigs xs.1
    own := .nil
    exports := []
    root := some (by rw [xs.2]; exact r)
    cImports := []
    decls := m.partDecls }

/-- The parts of module `m`: one per own member, in definition order, then the root's part. -/
def parts (m : ModSrcI) : List ModSrcI :=
  ((FMem.all m.ownSigs).reverse.filterMap fun ⟨_, mem⟩ =>
    match m.own.name? mem, m.own.body mem with
    | some n, some B => some (m.memberPart mem n B)
    | _, _ => none) ++ (m.root.map m.rootPart).toList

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

/-- The key of the function compiled for a reference member with symbol `name`, convention `c`,
body `body` and the modes of `args`, its own parameters, with the exit stores `exit`. Each parameter
arrives in one word as `c` says, the value of a word parameter and otherwise the address of its
referent or of the caller's copy. A word parameter that the body keeps in a slot stays in a slot, one
that the body addresses lives in the function's own memory (`paramLocsSig`), the `&mut` referents
are written in place and only the declared result comes back. This is data. -/
def refMemberKey {fnSigs : List FSig} {ps os : List Ty} {r : Ty} (name : String) (c : SigConv)
    (body : Exp fnSigs ps (.pair r (.tup os))) (args : RArgs ps ps os) (exit : List Stmt) : CallKey :=
  let locs := paramLocsSig c.wordParam body.wordParam ps 0 0
  let P := ptrFrame c.wordParam ps 0 + if resPtr r then 8 else 0
  let ops := callOpsR r ps
  let fr := max ops.length (FR + slotsIn locs + body.slotNeed)
  if resPtr r then
    ⟨name, callTl r args, locs, P + r.size, P, fr, [.slot RA], ops.length, true,
      ops.length - FR - 1, none, exit⟩
  else if refWordRet r then
    ⟨name, callTl r args, locs, P + r.size, P, fr, retSlots RX r.slotN, ops.length, false, 0,
      some (RX, r.slotN), exit⟩
  else
    ⟨name, callTl r args, locs, P + r.size, P, fr, [], ops.length, false, 0, none, exit⟩

/-- The stores at the exit of a reference member with modes `modes` and declared result `r` that
zero the padding of its `&mut` referents and of a result through memory. -/
def refExit {ps os : List Ty} (modes : RModes ps os) (r : Ty) : List Stmt :=
  modes.padExit ++ resultExit (resPtr r) r

namespace Mod

/-- The function of a reference member with symbol `name`, modes `modes` and body `body`, added to
the functions made so far unless an equal one is there, with its index. It takes its arguments at
the convention of its modes (`SigConv.ofModes`) whatever its body does: its entry code moves each
word to where the body keeps it and stores a word parameter that the body addresses to its own
memory (`paramEntry`), and then runs its body lowered by signature at the call targets `targets`. -/
def addRefMember (targets : List CallTarget) (name : String) {fnSigs : List FSig} {ps os : List Ty} {r : Ty}
    (modes : RModes ps os) (body : Exp fnSigs ps (.pair r (.tup os))) (st : LSt) : Nat × LSt :=
  let c := SigConv.ofModes modes r
  let k := refMemberKey name c body (varRArgs modes) (refExit modes r)
  addKeyM k (k.n + body.ownData)
    (k.codeM (seqM (emitM (paramEntry c.wordParam body.wordParam ps 0 0))
      (lowerTA (targets := targets) [] body body.sbt k.tm ⟨k.locs, k.n, k.d⟩ (slotsIn k.locs)))) st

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
types give, and hands back `&mut` referents exactly when the member's reference view has some. -/
def exportOk (m : ModSrcI) (e : ExportI m.ownSigs) : Bool :=
  m.own.name? e.mem == some e.conv.decl.name && e.conv.decl.conv == m.typeConv e.mem &&
    e.conv.outs.isEmpty == ((m.refAt e.mem.idx).map (·.outs.isEmpty)).getD true

/-- Whether the export `e` of module `m` leaves no padding in its caller's memory that its exit
stores do not zero. -/
def exportCanon (m : ModSrcI) (e : ExportI m.ownSigs) : Bool :=
  match m.refAt e.mem.idx with
  | some v => v.outs.all referentCanon && resultCanon v.ret
  | none => resultCanon e.conv.decl.fsig.ret

/-- The unit of module `m` before the backend, without the Core passes (`Mod.front` adds them). -/
def frontOf (m : ModSrcI) : Except String Src := do
  unless m.cImports.isEmpty do
    throw s!"module {m.name}: it declares C functions, which this build does not compile"
  if m.root.isSome && !m.exports.isEmpty then
    throw s!"module {m.name}: the module with the root program exports"
  let names := m.ownNames ++ m.imports.map (·.decl.name)
  unless names.Nodup do
    throw s!"module {m.name}: two of its functions or imports have the same name"
  if let some e := m.exports.find? (!exportOk m ·) then
    throw s!"module {m.name}: export {e.conv.decl.name} is another member or has another convention than its types give"
  let tab ← tableL m
  let n := m.imports.length
  unless tab.funs.take n == m.importFns && (tab.funs.drop n).all (!·.isImport) do
    throw s!"module {m.name}: a call is lowered at another signature than its callee's interface"
  pure { prog := "program", name := m.name, fns := (nameL tab.funs tab.members).drop n,
         imports := m.imports.map (·.decl.name), deps := [], top := tab.top, info := none, decls := m.decls,
         convs := tab.members.map fun (s, _) => (s, ((m.targetsL.find? (·.sym == s)).map (·.conv)).getD {}) }

/-- The library optimiser of a module compiled under options `o`: the enabled local passes at the
x64 cost model, without inlining. A call of an own member stays a call, as a call of an import does. -/
def libOptL (o : Compile.Options) : Opt.LibOpt := { libOpt o with inline := false }

/-- The unit of module `m` before the backend, under options `o`: `Mod.frontOf` of the module
optimised by `Mod.libOptL o`, or of the source module when that refuses the optimised one. -/
def front (o : Compile.Options) (m : ModSrcI) : Except String Src :=
  match frontOf (m.optimize (libOptL o)) with
  | .ok s => .ok s
  | .error _ => frontOf m

/-- Whether the compiled signature `sg` may be called from another module when it carries the name
of one of the exports of `m`: its bound is certified and it returns at most two words. -/
def exportCallable (m : ModSrcI) (sg : Sig) : Bool :=
  !m.exports.any (·.conv.decl.name == sg.name) || (sg.pot.isSome && decide (sg.rets ≤ 2))

/-- The compiler of one module for x64 Linux that lowers its library by signature: from options `o`,
the module's source `m` and the signatures `sigs` of the functions that earlier modules export, it
refuses an import whose signature has another convention than its interface or more stack than its
interface's ceiling, compiles the unit that `Mod.front` gives with `Mod.compile`, refuses an export
that another module could not call (`Mod.exportCallable`) and records the declarations `m.decls` in
the output. -/
def buildPart (o : Compile.Options) (m : ModSrcI) (sigs : String → Option Sig) : Except String Out := do
  if let some n := m.firstSigOff sigs then
    throw s!"module {m.name}: the signature of import {n} records another convention or more stack than its interface"
  let s ← front o m
  let out ← compile (x64Tgt o) o s sigs
  unless out.exports.all (exportCallable m) do
    throw s!"module {m.name}: an export has no certified bound or returns more than two words"
  pure (out.recordDecls m.decls)

/-- The checks of module `m` as a whole, before its parts are compiled: it declares no C functions,
it holds a root program only if it exports nothing, its own functions and imports have distinct
names, each export's interface names its member and leaves no padding in its caller's memory
(`Mod.exportCanon`), and no call by body names one of its functions
or imports (`ModSrcI.byBodyClash`). -/
def checkModule (m : ModSrcI) : Except String Unit := do
  unless m.cImports.isEmpty do
    throw s!"module {m.name}: it declares C functions, which this build does not compile"
  if m.root.isSome && !m.exports.isEmpty then
    throw s!"module {m.name}: the module with the root program exports"
  unless (m.ownNames ++ m.imports.map (·.decl.name)).Nodup do
    throw s!"module {m.name}: two of its functions or imports have the same name"
  if let some e := m.exports.find? fun e => m.own.name? e.mem != some e.conv.decl.name then
    throw s!"module {m.name}: export {e.conv.decl.name} is another member"
  if let some e := m.exports.find? (!exportCanon m ·) then
    throw s!"module {m.name}: export {e.conv.decl.name} may leave padding in its caller's memory"
  if let some n := m.byBodyClash then
    throw s!"module {m.name}: a call by body names {n}, which is one of its functions or imports"

/-- The parts `ps` compiled in order by `Mod.buildPart` under options `o`, each against the
signatures `sigs` and those that the parts before it export. -/
def buildParts (o : Compile.Options) (ps : List ModSrcI) (sigs : String → Option Sig) :
    Except String (List Out) :=
  ps.foldlM (fun outs p => do pure (outs ++ [← buildPart o p fun n => (sigs n).orElse fun _ => sigsOf outs n])) []

/-- The compiler of one module for x64 Linux under options `o`, against the signatures `sigs` of
the functions that earlier modules export: the module's checks (`Mod.checkModule`), then its parts
(`ModSrcI.parts`) compiled in order. -/
def build (o : Compile.Options) (m : ModSrcI) (sigs : String → Option Sig) : Except String (List Out) := do
  checkModule m
  buildParts o m.parts sigs

/-- The modules `ms` compiled under options `o`: each module's checks, then the parts of all of
them compiled in order, each against the signatures that the parts before it export. -/
def buildAll (o : Compile.Options) (ms : List ModSrcI) : Except String (List Out) := do
  ms.forM checkModule
  buildParts o (ms.flatMap ModSrcI.parts) fun _ => none

/-- What a successful `Mod.frontOf` of module `m` gives as the unit `s`, from the table `tab` of
`Mod.tableL` (proof-only evidence). -/
structure FrontShape (m : ModSrcI) (s : Src) (tab : TableL) : Prop where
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
  /-- the table begins with the imports' callees -/
  importFns : tab.funs.take m.imports.length = m.importFns
  /-- no other function of the table is the empty callee of a call by signature -/
  noStub : ∀ f ∈ tab.funs.drop m.imports.length, f.isImport = false
  /-- the unit's imports are the interfaces' names -/
  imports : s.imports = m.imports.map (·.decl.name)
  /-- the unit's functions are the table, named, without the imports' callees -/
  fns : s.fns = (nameL tab.funs tab.members).drop m.imports.length
  /-- the unit's entry function is the table's -/
  top : s.top = tab.top
  /-- the unit records for each own member's symbol the convention of its call target -/
  convs : s.convs = tab.members.map fun (n, _) => (n, ((m.targetsL.find? (·.sym == n)).map (·.conv)).getD {})

/-- A successful `Mod.frontOf` is the unit of its table, after its checks passed (`FrontShape`). -/
theorem frontOf_shape {m : ModSrcI} {s : Src} (h : frontOf m = .ok s) : ∃ tab, FrontShape m s tab := by
  unfold frontOf at h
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

/-- A successful `Mod.front` is `Mod.frontOf` of the module optimised by `Mod.libOptL o` or of
the source module, either of which has the source's meaning (`ModSrcI.optimize_sem`). -/
theorem front_ok {o : Compile.Options} {m : ModSrcI} {s : Src} (h : front o m = .ok s) :
    ∃ m', (m' = m.optimize (libOptL o) ∨ m' = m) ∧ frontOf m' = .ok s := by
  unfold front at h
  split at h
  · rename_i h'; cases h; exact ⟨_, .inl rfl, h'⟩
  · exact ⟨m, .inr rfl, h⟩

/-- A successful build compiled the unit of a successful front with `Mod.compile` and recorded the
module's declarations in the compile's output. -/
theorem buildPart_run {o : Compile.Options} {m : ModSrcI} {sigs : String → Option Sig} {out : Out}
    (h : buildPart o m sigs = .ok out) : m.firstSigOff sigs = none ∧ ∃ s out₀, front o m = .ok s ∧
      compile (x64Tgt o) o s sigs = .ok out₀ ∧ out₀.exports.all (exportCallable m) = true ∧
      out = out₀.recordDecls m.decls := by
  unfold buildPart at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h; · cases h
  rename_i hs
  have hs0 : m.firstSigOff sigs = none := by
    cases hs' : m.firstSigOff sigs
    · rfl
    · exact (hs _ hs').elim
  refine ⟨hs0, ?_⟩
  cases hf : front o m with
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
theorem front_top {o : Compile.Options} {m : ModSrcI} {s : Src} (h : front o m = .ok s)
    (hr : m.root.isSome = true) : s.top.isSome = true := by
  obtain ⟨m', hm', hf⟩ := front_ok h
  have hr' : m'.root.isSome = true := by rcases hm' with rfl | rfl <;> simp [ModSrcI.optimize, hr]
  obtain ⟨tab, F⟩ := frontOf_shape hf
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
