module

public import Millipede.Top.ModFrontI
public import Millipede.Object.ModuleC
public import Millipede.Core.CallStack

@[expose] public section

/-!
# The compiler of one module, lowering its library by signature

`Mod.build` compiles one module from a `ModSrcI` and from the signatures that the earlier modules'
compiles recorded for their exports, without reading any body of another module. It splits the
module into parts (`ModSrcI.parts`): one for each own member, in definition order, and one for the
root program. A member's part is a module of its own whose imports are the interfaces of the
member's callees and which exports the member, so a call of an own member is lowered and linked
exactly as a call of an import is. Every own member is called by its own interface, its `f.iface`
(`ModSrcI.memberIface`), under a symbol prefixed with the module's name when the module does not
export it. The parts are compiled in order by `Mod.buildPart`, each against the signatures of the
parts before it.

`Mod.front` is the part of `Mod.buildPart` before the backend. It first optimises the library and
the root with the local Core passes (`ModSrcI.optimize` at `Mod.libOpt`), which inline the calls of the module's inlined functions, and
compiles the source part when the optimised one is refused. It then builds the table of the part's
functions. The empty callee of each import (`Flat.importFn`) takes the first numbers. The member
follows, compiled by `Mod.addFn` at the convention its signature gives, which handles each parameter
by its kind: a word arrives in its register and is stored on entry only when the body takes its
address, a reference parameter or a slice is the address of its referent and is never copied, and
any other parameter is the address of the caller's copy. A function with `&mut` parameters writes
their referents in place and returns only its declared result, and a function that returns its
result through memory, or has `&mut` referents, ends with the stores that zero their padding. The
root's `init` and `step` form the entry function.

`Mod.checkModule` refuses a root module that exports, a module
whose own functions or imports share a name, an export whose interface names another member, and a
call by body that names one of the module's functions or imports.
`Mod.checkModule` also refuses an export that may leave padding in its caller's memory that no exit
store zeroes, and an export that declares less stack than its body's static bound. The front refuses an export that records another convention than the member's types
give, a term outside the lowered fragment,
and a table in which a call is lowered at another signature than its callee's interface.
`Mod.buildPart` compiles a part against the signatures that its imports' interfaces give
(`ModSrcI.importDecls`, `Mod.Tgt.importSigs`), so no part reads another part's compile output. It
refuses an export without a compiled function of its name and an export that another module could not
call because it returns more than two words (`Mod.exportCallable`). Last it compares the stack the compile records for each function with
the static stack the source allows (`Mod.stackLimits`): an export's, rounded up to whole words,
with its member's stack under the imports' declared stacks, and in the root's part each function's
with the root's bound. The part's contract promises the static stack, and no theorem relates the
register allocator's frames to it, so the build refuses a part whose compiled stack is larger. Each part of a module that declares C functions carries the declarations and
compiles on the target `Mod.x64TgtC`, which selects each C call as a System V `call` of the
function's symbol, and `Mod.cCallsOkFns` checks the calls against the declarations.

## Theorem map

`Mod.buildPart_run` says what a successful build of a part without C functions ran: the front of the optimised or the
source part (`Mod.front_ok`), then `Mod.compile`, whose exports passed `Mod.exportCallable` and whose
stacks passed `Mod.StackLimits.check`.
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

/-- The interface of the own function at member index `i`, if the module has one. -/
def memberAt (m : ModSrcI) (i : Nat) : Option (MemberI m.ownSigs) := m.members.find? (·.mem.idx == i)

/-- The interface of the own function at the index of member `mem` has the member's signature. -/
theorem memberAt_sig {m : ModSrcI} {s : FSig} {mem : FMem s m.ownSigs} {e : MemberI m.ownSigs}
    (h : m.memberAt mem.idx = some e) : e.conv.decl.fsig = s :=
  congrArg Sigma.fst (FMem.eq_of_idx e.mem mem (by simpa using List.find?_some h))

/-- The reference shape of member `mem`'s signature, when its interface takes references. -/
def memberRef (m : ModSrcI) {s : FSig} (mem : FMem s m.ownSigs) : Option (RefShape s) :=
  match he : m.memberAt mem.idx with
  | some e => e.ref?.map fun v => memberAt_sig he ▸ v
  | none => none

/-- Whether the own function at member index `i` hands back `&mut` referents. -/
def outsAt (m : ModSrcI) (i : Nat) : Bool :=
  match m.memberAt i with
  | some e => e.ref?.any (!·.outs.isEmpty)
  | none => false

/-- The convention that the types of member `mem` give it: that of its modes when it takes
references, and that of its parameter and result types otherwise. -/
def typeConv (m : ModSrcI) {s : FSig} (mem : FMem s m.ownSigs) : SigConv :=
  match m.memberRef mem with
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

/-- The interface under which the other parts of module `m` call own member `mem` named `n`: the
member's own interface under the member's symbol. An exported member keeps its declared ceilings,
which other modules import: `Mod.checkModule` refuses a declared stack below the static one, and the
member's proof of its contract bounds its steps by the declared charge. A member the
module keeps to itself gets ceilings at least the module's static charge and stack for it
(`ModSrcI.costs`, `ModSrcI.stacks`), so its interface may leave them at zero. A member that a
hand-written module gives no interface gets one whose postcondition always holds, at the convention
its types give and with the static ceilings. -/
def memberIface (m : ModSrcI) {s : FSig} (mem : FMem s m.ownSigs) (n : String) :
    {x : IfaceConv // x.decl.fsig = s} :=
  match he : m.memberAt mem.idx with
  | some e =>
    let d := e.conv.decl
    ⟨{ e.conv with decl := { d with
        name := m.memberSym n
        ceil := if e.exported then d.ceil else max d.ceil (m.costs.get mem).ceil
        stackCeil := if e.exported then d.stackCeil else max d.stackCeil (m.stacks.get mem) } },
      memberAt_sig he⟩
  | none => ⟨.ofValue (IfaceDecl.mk (m.memberSym n) s (fun _ _ _ => True) (SigConv.ofTypes s.params s.ret)
      ((m.decls.lookup n).getD ⟨n, 0⟩) none none (m.costs.get mem).ceil (m.stacks.get mem) none), rfl⟩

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

/-- The functions that the part of a body with callees `fnRen` imports besides those callees: the
callees of the inline bodies of the functions it calls, each once and not among the callees. -/
def inlCallees (m : ModSrcI) {bodySigs : List FSig} (fnRen : FRen bodySigs m.ownSigs) :
    List ((s : FSig) × FMem s m.ownSigs) :=
  let callees := fnRen.toList
  let inner := callees.flatMap fun c => ((InlTable.ofList m.inl c.2).map (·.fnRen.toList)).getD []
  inner.foldl (fun acc c => if (callees ++ acc).any (·.2.idx == c.2.idx) then acc else acc ++ [c]) []

/-- The inlined functions of module `m` that the renaming `partRen` reaches, each with its body's
callees, which `partRen` must reach too, read back through it. -/
def partInl (m : ModSrcI) {partSigs : List FSig} (partRen : FRen partSigs m.ownSigs) : List (InlFn partSigs) :=
  m.inl.filterMap fun e => do
    pure ⟨← partRen.lookup e.mem, ⟨_, ← partRen.lookupAll e.body.fnRen, e.body.body⟩⟩

/-- The part of module `m` that holds own member `mem`, named `n`, with body `B`: a module whose
imports are the interfaces of the body's callees and of the callees of their inline bodies, whose
one member is the body under the member's symbol, which exports it under the member's interface,
and which inlines the module's inlined functions among its imports. -/
def memberPart (m : ModSrcI) {s : FSig} (mem : FMem s m.ownSigs) (n : String) (B : BodyAt m.ownSigs s) :
    ModSrcI :=
  let more := m.inlCallees B.fnRen
  let partRen := B.fnRen.append (FRen.ofList more)
  let xs := m.calleeIfaces partRen
  let self := m.memberIface mem n
  { name := self.1.decl.name
    imports := xs.1
    ownSigs := s :: IfaceConv.sigs xs.1
    own := .cons .nil self.1.decl.name s (by rw [xs.2]; exact FRen.inl _ _) B.body
    members := [⟨self.1, cast (congrArg (FMem · _) self.2).symm FMem.here,
      (m.memberRef mem).map (cast (congrArg RefShape self.2).symm), true⟩]
    root := none
    cImports := m.cImports
    decls := m.partDecls
    inl := by rw [xs.2]; exact (m.partInl partRen).map fun e => ⟨.there e.mem, e.body.weaken⟩ }

/-- The part of module `m` that holds its root program `r`: a module whose imports are the
interfaces of all the module's members and imports, which holds the root and inlines the module's
inlined functions. -/
def rootPart (m : ModSrcI) (r : LibRootI m.ownSigs) : ModSrcI :=
  let xs := m.calleeIfaces (FRen.id m.ownSigs)
  { name := m.name
    imports := xs.1
    ownSigs := IfaceConv.sigs xs.1
    own := .nil
    members := []
    root := some (by rw [xs.2]; exact r)
    cImports := m.cImports
    decls := m.partDecls
    inl := by rw [xs.2]; exact m.inl }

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

/-- What a member's lowering depends on besides its body: its symbol, the tail mode, the locations
of its parameters, the watermark and destination of its result, its frame size, its return
operands, the number of argument words a call passes, and the code around its body. This is data. -/
structure _root_.Millipede.Flat.CallKey where
  /-- the function's symbol -/
  name : String
  /-- the tail mode of the body -/
  tm : Tl
  /-- the locations of the parameters -/
  locs : List Loc
  /-- the watermark of the body's memory -/
  n : Nat
  /-- the destination of the result in the function's memory -/
  d : Nat
  /-- the frame size -/
  fr : Nat
  /-- the return operands -/
  ret : List Operand
  /-- the number of argument words a call passes -/
  words : Nat
  /-- whether the result comes back through a hidden pointer -/
  sret : Bool
  /-- the number of parameters, which the hidden pointer follows -/
  sretQ : Nat
  /-- the slot and number of the result words into which the function loads the `n - d` bytes at
  `d` after its body, or `none` -/
  loadRet : Option (Nat × Nat)
  /-- the stores the function runs last, which zero the padding it leaves in its caller's memory -/
  exit : List Stmt
deriving DecidableEq

/-- The code of the function of key `k` around its lowered body: the function sets `BP` to its own
block, a function that returns its result as words loads them after its body, and a function that
returns its result through a hidden pointer saves the pointer and copies its result, the
`k.n - k.d` bytes at `k.d`, through it, and a function with exit stores runs them last. -/
def _root_.Millipede.Flat.CallKey.code (k : CallKey) (body : Stmt) : Stmt :=
  let inner := match k.loadRet with
    | none => body
    | some (K, nw) => .seq body (ldSlots (scalarWidth (k.n - k.d)) K (.slot BP) k.d nw)
  let main : Stmt := .seq (.block BP) (if k.sret then sretBody k.sretQ (k.d - 8) k.d (k.n - k.d) inner else inner)
  if k.exit.isEmpty then main else .seq main (k.exit.foldr .seq .skip)

/-- The key of the function compiled for a member with call target `tg`, the reference shape `ref?`
of its signature `s` and body `body`, which `Mod.addFn` adds. Each parameter arrives in one word as
`tg.conv` says, and lives where `paramLocsSig` places it. The declared result, which is the whole
Core result without a reference shape, comes back through the caller's address, or in words: in
the first free slots when the body computes it there, and otherwise loaded into the result slots
from `RX` after the body. The `&mut` referents are written in place. The exit stores zero the padding of the
referents and of a result through memory. This is data. -/
def fnKey (tg : CallTarget) {fnSigs : List FSig} {s : FSig} (ref? : Option (RefShape s))
    (body : Exp fnSigs s.params s.ret) : CallKey :=
  let c := tg.conv
  let r := (ref?.map (·.ret)).getD s.ret
  let locs := paramLocsSig c.wordParam body.wordParam s.params 0 0
  let pb := ptrFrame c.wordParam s.params 0 + if c.retPtr then 8 else 0
  let ff := FR + slotsIn locs
  let words := (sigOps c s.params).length
  let tm : Tl := match ref? with
    | some v => callTl v.ret (varRArgs v.modes)
    | none => if !c.retPtr && body.Conf (.word FR) then .word ff else .none
  let inSlots := tm matches .word _
  { name := tg.sym, tm, locs, n := pb + r.size, d := pb
    fr := max words (ff + max (if c.retPtr then 1 else if inSlots then r.slotN else 0) body.slotNeed)
    ret := if c.retPtr then [.slot RA] else retSlots (if inSlots then ff else RX) r.slotN
    words, sret := c.retPtr, sretQ := s.params.length
    loadRet := if c.retPtr || inSlots then none else some (RX, r.slotN)
    exit := (ref?.map (·.modes.padExit)).getD [] ++ resultExit c.retPtr r }

namespace Mod

/-- The function of a member with call target `tg`, the reference shape `ref?` of its signature and
body `body`, added to the functions made so far unless an equal one is there, with its index. Its
entry code moves each parameter's word to where the body keeps it and stores a word that the body
addresses to the function's own memory (`paramEntry`), and then it runs the body lowered by
signature at the call targets `targets`, as its key `fnKey` says. -/
def addFn (targets : List CallTarget) (tg : CallTarget) {fnSigs : List FSig} {s : FSig}
    (ref? : Option (RefShape s)) (body : Exp fnSigs s.params s.ret) (t : Tab.FnTab) : Nat × Tab.FnTab :=
  let k := fnKey tg ref? body
  let r := Tab.hoistT (k.code (.seq (paramEntry tg.conv.wordParam body.wordParam s.params 0 0)
    (lowerMA body body.sbt k.tm ⟨k.locs, k.n, k.d⟩ (slotsIn k.locs) targets))) t
  Tab.addFnT ⟨k.name, k.fr, r.1, k.ret, k.words, k.n + body.ownData⟩ r.2

/-- The compile of member `mem` of module `m`, which has the body `B`, into the table `st`: its
index, or a refusal. -/
def addMember (m : ModSrcI) {s : FSig} (mem : FMem s m.ownSigs) (name : String) (B : BodyAt m.ownSigs s)
    (st : Tab.FnTab) : Except String (Nat × Tab.FnTab) := do
  unless B.body.memOk && B.body.certified do
    throw s!"module {m.name}: function {name} is outside the lowered fragment: {(B.body.memWhy).getD "a term without a certificate of its law"}"
  unless decide (REXT + s.params.length ≤ FR) do
    throw s!"module {m.name}: function {name} has more parameters than the fixed slots pass"
  pure (addFn (FRen.targets m.targetsL B.fnRen) ⟨name, m.typeConv mem⟩ (m.memberRef mem) B.body st)

/-- The own members of module `m` compiled into the table `st` in definition order, each with its
symbol and index, or the first refusal. -/
def addMembers (m : ModSrcI) (st : Tab.FnTab) : Except String (List (String × Nat) × Tab.FnTab) :=
  (FMem.all m.ownSigs).reverse.foldlM (fun (acc, st) ⟨_, mem⟩ =>
    match m.own.name? mem, m.own.body mem with
    | some n, some B => do
      let r ← addMember m mem n B st
      pure (acc ++ [(n, r.1)], r.2)
    | _, _ => pure (acc, st)) ([], st)

/-- The main statement of the entry function of root `r` into the table form, at the call targets
`targets`: the root's block, `init`, then the steps forever, each handing back the root in place
when it can and through a temporary otherwise. -/
def mainL {ownSigs : List FSig} (targets : List CallTarget) (r : LibRootI ownSigs) : Stmt :=
  let S := r.State.size
  let step : Stmt :=
    if r.step.Conf (.whole 0) then lowerMA r.step r.step.sbt (.whole 0) ⟨[.own 0], S, 0⟩ (slotsIn [.own 0]) targets
    else .seq (lowerMA r.step r.step.sbt .none ⟨[.own 0], S + S, S⟩ (slotsIn [.own 0]) targets) (copyM S 0 S)
  .seq (.block BP) (.seq (lowerMA r.init r.init.sbt .none ⟨[], S, 0⟩ (slotsIn []) targets) (.while .skip (.imm 1) step))

/-- The data bytes of the entry function of root `r`: the root, and the larger of `init`'s data and
a step's data above a second copy of the root. -/
def _root_.Millipede.LibRootI.mainData {ownSigs : List FSig} (r : LibRootI ownSigs) : Nat :=
  r.State.size + max r.init.ownData (r.State.size + r.step.ownData)

/-- The static stack bound of a root whose library members use the stack bytes `stacks` per call,
as `Program.stackOwn` counts a program's: the frame of `init` or a step, the entry function's own
block rounded up to whole words, and the calls inside `init` or a step with their frames and own
blocks. -/
def _root_.Millipede.LibRootI.stackBound {ownSigs : List FSig} (r : LibRootI ownSigs) (frameModel : FrameModel)
    (stacks : StackEnv ownSigs) : Nat :=
  frameModel.frame (frameWords (max r.init.slotWords r.step.slotWords)) + 8 * ((r.mainData + 7) / 8) +
    max (r.init.ownStackBytesSig frameModel stacks) (r.step.ownStackBytesSig frameModel stacks)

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
  let st0 : Tab.FnTab := m.importFns.foldl (fun t f => (Tab.addFnT f t).2) ⟨#[], ∅⟩
  let (members, st) ← addMembers m st0
  match m.root with
  | none => pure ⟨st.fns.toList, members, none⟩
  | some r =>
    unless r.init.memOk && r.step.memOk && r.init.certified && r.step.certified do
      throw s!"module {m.name}: the root program is outside the lowered fragment"
    let rm := Tab.hoistT (mainL m.targetsL r) st
    pure ⟨rm.2.fns.toList, members,
      some ⟨rm.1, FR + max r.init.slotNeed r.step.slotNeed, r.mainData⟩⟩

/-- The functions `fns` named for the module's objects (`Tab.nameFns`), with the function numbered
`j` of each pair `(n, j)` of `names` named `n`, so each own member keeps its symbol. -/
def nameL (fns : List Tab.Fn) (names : List (String × Nat)) : List Tab.Fn :=
  names.foldl (fun fs (n, j) => fs.modify j fun f => { f with name := n }) (Tab.nameFns fns)

/-- Whether own function `e` of module `m` is the member its interface names, at the convention its
types give, and hands back `&mut` referents exactly when its reference shape has some. -/
def memberOk (m : ModSrcI) (e : MemberI m.ownSigs) : Bool :=
  m.own.name? e.mem == some e.conv.decl.name && e.conv.decl.conv == m.typeConv e.mem &&
    e.conv.outs.isEmpty == !m.outsAt e.mem.idx

/-- Whether own function `e` leaves no padding in its caller's memory that its exit stores do not
zero. -/
def exportCanon {ownSigs : List FSig} (e : MemberI ownSigs) : Bool :=
  match e.ref? with
  | some v => v.outs.all referentCanon && resultCanon v.ret
  | none => resultCanon e.conv.decl.fsig.ret

/-- The C argument words of export `e`: the result address when its result comes back through
memory, and one word per parameter. -/
def exportWords {ownSigs : List FSig} (e : MemberI ownSigs) : Nat := e.conv.decl.conv.argWords

/-- Whether export `e` takes at most six C argument words, which a call between modules passes in
registers, and each function of `fns` of its name takes the fixed words and those. -/
def exportWordsOk {ownSigs : List FSig} (fns : List Tab.Fn) (e : MemberI ownSigs) : Bool :=
  decide (exportWords e ≤ 6) && fns.all fun f => f.name != e.conv.decl.name || f.words == FR + exportWords e

/-- The unit of module `m` before the backend, without the Core passes (`Mod.front` adds them). -/
def frontOf (m : ModSrcI) : Except String Src := do
  if m.root.isSome && !m.exports.isEmpty then
    throw s!"module {m.name}: the module with the root program exports"
  let names := m.ownNames ++ m.imports.map (·.decl.name)
  unless names.Nodup do
    throw s!"module {m.name}: two of its functions or imports have the same name"
  unless names.all (fun n => '#' ∉ n.toList) do
    throw s!"module {m.name}: a function or import name contains `#`, which names the table's functions"
  if let some e := m.members.find? (!memberOk m ·) then
    throw s!"module {m.name}: the interface of {e.conv.decl.name} names another member or has another convention than its types give"
  let tab ← tableL m
  let n := m.imports.length
  unless tab.funs.take n == m.importFns && (tab.funs.drop n).all (!·.isImport) do
    throw s!"module {m.name}: a call is lowered at another signature than its callee's interface"
  let fns := (nameL tab.funs tab.members).drop n
  if let some e := m.exports.find? (!exportWordsOk fns ·) then
    throw (if 6 < exportWords e then
      s!"module {m.name}: export {e.conv.decl.name} takes {exportWords e} argument words, above the six that a call between modules passes"
      else s!"module {m.name}: the function compiled for export {e.conv.decl.name} takes another number of argument words than its interface")
  pure { prog := "program", name := m.name, fns,
         imports := m.imports.map (·.decl.name), deps := [], top := tab.top, info := none, decls := m.decls,
         convs := tab.members.map fun (s, _) => (s, ((m.targetsL.find? (·.sym == s)).map (·.conv)).getD {}) }

/-- The unit of module `m` before the backend, under options `o`: `Mod.frontOf` of the module
optimised by `Mod.libOpt o`, or of the source module when that refuses the optimised one. -/
def front (o : Compile.Options) (m : ModSrcI) : Except String Src :=
  match frontOf (m.optimize (libOpt o)) with
  | .ok s => .ok s
  | .error _ => frontOf m

/-- Whether the compiled signature `sg` may be called from another module when it carries the name
of one of the exports of `m`: it returns at most two words. -/
def exportCallable (m : ModSrcI) (sg : Sig) : Bool :=
  !m.exports.any (·.conv.decl.name == sg.name) || decide (sg.rets ≤ 2)

/-- The static stack that the source of a part allows its compiled functions, which the build
checks the stacks of its compile output against (`StackLimits.check`). This is data. -/
structure StackLimits where
  /-- the root's static bound, when the part holds the root, which every function must meet -/
  all : Option Nat
  /-- each export's name with the smaller of its member's static stack and its declared ceiling,
  which the export's recorded stack, rounded up to whole words as an importer counts it, must meet -/
  exports : List (String × Nat)

/-- The static stacks of part `m`: the root's bound (`LibRootI.stackBound`) when it holds the root,
and otherwise for each export the smaller of its member's static stack (`ModSrcI.stacks`) and its
declared ceiling, so a part whose stack exceeds what its importers count it at is refused when it
is compiled. -/
def stackLimits (m : ModSrcI) : StackLimits :=
  match m.root with
  | some r => ⟨some (r.stackBound x64Linux.frameModel m.stacks), []⟩
  | none => ⟨none, m.exports.map fun e => (e.conv.decl.name, min (m.stacks.get e.mem) e.conv.decl.stackCeil)⟩

/-- Each function of compile output `out` that `limits` bounds, with the stack it records and its
limit. -/
def StackLimits.checks (limits : StackLimits) (out : Out) : List (String × Nat × Nat) :=
  (limits.all.toList.flatMap fun b => out.exports.map fun sg => (sg.name, sg.stack, b)) ++
  limits.exports.flatMap fun x =>
    (out.exports.filter (·.name == x.1)).map fun sg => (sg.name, 8 * ((sg.stack - 1) / 8 + 1), x.2)

/-- Refuses compile output `out` of module `mod` when a function's recorded stack exceeds its limit,
naming the first such function with both numbers. -/
def StackLimits.check (limits : StackLimits) (mod : String) (out : Out) : Except String Unit := do
  unless (limits.checks out).all (fun c => decide (c.2.1 ≤ c.2.2)) do
    let (n, c, b) := (((limits.checks out).find? fun c => decide (c.2.2 < c.2.1))).getD ("", 0, 0)
    throw s!"module {mod}: function {n} uses {c} bytes of stack, above its static bound of {b} bytes"

/-- The compiler of one module for x64 Linux that lowers its library by signature: from options `o`
and the module's source `m`, it compiles the unit that `Mod.front` gives with `Mod.compile` against
the signatures that the imports' interfaces give, refuses an export
without a compiled function of its name or that another module could not call
(`Mod.exportCallable`), records the declarations `m.decls` in the output and refuses a function
whose recorded stack exceeds its source's static stack (`Mod.StackLimits.check`). -/
def buildPart (o : Compile.Options) (m : ModSrcI) : Except String Out := do
  let s ← front o m
  let out ← if m.cImports.isEmpty then compile (x64Tgt o) o s ((x64Tgt o).importSigs m.importDecls)
    else compileCalls (x64TgtC o) o (cCallsOkFns m.cImports) s ((x64TgtC o).importSigs m.importDecls)
  unless out.exports.all (exportCallable m) && m.exportNames.all (fun n => out.exports.any (·.name == n)) do
    throw s!"module {m.name}: an export has no compiled function or more than two result words"
  (stackLimits m).check m.name out
  pure (out.recordDecls m.decls)

/-- The checks of module `m` as a whole, before its parts are compiled: it holds a root program only
if it exports nothing, its own functions and imports have distinct names, each own function's
interface names its member at the convention its types give (`Mod.memberOk`), each export leaves no
padding in its caller's memory
(`Mod.exportCanon`), each export declares at least its static stack (`ModSrcI.stacks`), and no call
by body names one of its functions
or imports (`ModSrcI.byBodyClash`), no two interfaces name the same function, and each inline
function calls only imports and functions defined before it. -/
def checkModule (m : ModSrcI) : Except String Unit := do
  if m.root.isSome && !m.exports.isEmpty then
    throw s!"module {m.name}: the module with the root program exports"
  unless (m.ownNames ++ m.imports.map (·.decl.name)).Nodup do
    throw s!"module {m.name}: two of its functions or imports have the same name"
  if let some e := m.members.find? (!memberOk m ·) then
    throw s!"module {m.name}: the interface of {e.conv.decl.name} names another member or has another convention than its types give"
  if let some e := m.exports.find? (!exportCanon ·) then
    throw s!"module {m.name}: export {e.conv.decl.name} may leave padding in its caller's memory"
  if let some e := m.exports.find? fun e => !decide (m.stacks.get e.mem ≤ e.conv.decl.stackCeil) then
    throw s!"module {m.name}: export {e.conv.decl.name} declares {e.conv.decl.stackCeil} bytes of stack, below its static bound of {m.stacks.get e.mem} bytes"
  if let some n := m.byBodyClash then
    throw s!"module {m.name}: a call by body names {n}, which is one of its functions or imports"
  unless (m.members.map (·.mem.idx)).Nodup do
    throw s!"module {m.name}: two interfaces name the same function"
  if let some e := m.inl.find? (fun e => !e.body.fnRen.toList.all fun c =>
      e.mem.idx < c.2.idx || (m.own.locate c.2).isLeft) then
    throw s!"module {m.name}: inline function {(m.own.name? e.mem).getD "import"} calls an own function not defined before it"

/-- The parts `ps` compiled by `Mod.buildPart` under options `o`, each on its own. -/
def buildParts (o : Compile.Options) (ps : List ModSrcI) : Except String (List Out) :=
  ps.mapM (buildPart o)

/-- The compiler of one module for x64 Linux under options `o`: the module's checks
(`Mod.checkModule`), then its parts (`ModSrcI.parts`), each compiled on its own. -/
def build (o : Compile.Options) (m : ModSrcI) : Except String (List Out) := do
  checkModule m
  buildParts o m.parts

/-- The modules `ms` compiled under options `o`: each module's checks, then the parts of all of
them, each compiled on its own. -/
def buildAll (o : Compile.Options) (ms : List ModSrcI) : Except String (List Out) := do
  ms.forM checkModule
  buildParts o (ms.flatMap ModSrcI.parts)

/-- What a successful `Mod.frontOf` of module `m` gives as the unit `s`, from the table `tab` of
`Mod.tableL` (proof-only evidence). -/
structure FrontShape (m : ModSrcI) (s : Src) (tab : TableL) : Prop where
  /-- the table is the module's -/
  table : tableL m = .ok tab
  /-- a module with a root program exports nothing -/
  rootNoExports : m.root.isSome = true → m.exports = []
  /-- the module's own functions and imports have distinct names -/
  nodup : (m.ownNames ++ m.imports.map (·.decl.name)).Nodup
  /-- no own function or import name holds `#`, which the table's own names of functions use -/
  noHash : ∀ n ∈ m.ownNames ++ m.imports.map (·.decl.name), '#' ∉ n.toList
  /-- every own function's interface names its member at its type convention -/
  membersOk : ∀ e ∈ m.members, memberOk m e = true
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
  /-- each export takes at most six C argument words, and each function of its name takes those -/
  exportWords : ∀ e ∈ m.exports, exportWordsOk s.fns e = true

/-- A successful `Mod.frontOf` is the unit of its table, after its checks passed (`FrontShape`). -/
theorem frontOf_shape {m : ModSrcI} {s : Src} (h : frontOf m = .ok s) : ∃ tab, FrontShape m s tab := by
  unfold frontOf at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  -- the checks before the table pass
  have hr : (m.root.isSome && !m.exports.isEmpty) = false := by
    cases hr : (m.root.isSome && !m.exports.isEmpty)
    · rfl
    · simp only [hr, ite_true] at h; cases h
  have hn : (m.ownNames ++ m.imports.map (·.decl.name)).Nodup := by
    by_cases hn : (m.ownNames ++ m.imports.map (·.decl.name)).Nodup
    · exact hn
    · simp only [hr, hn, ite_true, ite_false, Bool.false_eq_true] at h; cases h
  simp only [hr, hn, ite_true, ite_false, Bool.false_eq_true] at h
  have hh : ((m.ownNames ++ m.imports.map (·.decl.name)).all fun n => '#' ∉ n.toList) = true := by
    cases hh : ((m.ownNames ++ m.imports.map (·.decl.name)).all fun n => '#' ∉ n.toList)
    · simp only [hh, ite_true, ite_false, Bool.false_eq_true] at h; cases h
    · rfl
  simp only [hh, ite_true, ite_false, Bool.false_eq_true] at h
  have he : ∀ e ∈ m.members, memberOk m e = true := fun e he' => by
    cases hx : memberOk m e with
    | true => rfl
    | false =>
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1
        ((List.find?_isSome (p := fun x => !memberOk m x)).2 ⟨e, he', by simp [hx]⟩)
      simp only [ha] at h; cases h
  have hf : List.find? (fun x => !memberOk m x) m.members = none :=
    List.find?_eq_none.2 fun e he' => by simp [he e he']
  simp only [hf] at h
  -- the table, then the check of its imports' callees
  cases ht : tableL m with
  | error e => simp only [ht] at h; cases h
  | ok tab =>
    simp only [ht] at h
    split at h
    · rename_i hi
      -- the check of the exports' argument words
      generalize hfs : List.drop m.imports.length (nameL tab.funs tab.members) = fns at h
      have hw : ∀ e ∈ m.exports, exportWordsOk fns e = true := fun e he' => by
        cases hx : exportWordsOk fns e with
        | true => rfl
        | false =>
          obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1
            ((List.find?_isSome (p := fun x => !exportWordsOk fns x)).2 ⟨e, he', by simp [hx]⟩)
          simp only [ha] at h; cases h
      have hw' : List.find? (fun x => !exportWordsOk fns x) m.exports = none :=
        List.find?_eq_none.2 fun e he' => by simp [hw e he']
      simp only [hw'] at h
      cases h
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.not_eq_true'] at hi
      refine ⟨tab, ht, fun h' => ?_, hn, fun n hn' => by simpa using List.all_eq_true.1 hh n hn', he, hi.1, hi.2, rfl, hfs.symm, rfl, rfl, hw⟩
      cases hx : m.exports with
      | nil => rfl
      | cons e es => simp [hx, h'] at hr
    · cases h

/-- A successful `Mod.front` is `Mod.frontOf` of the module optimised by `Mod.libOpt o` or of
the source module, either of which has the source's meaning (`ModSrcI.optimize_sem`). -/
theorem front_ok {o : Compile.Options} {m : ModSrcI} {s : Src} (h : front o m = .ok s) :
    ∃ m', (m' = m.optimize (libOpt o) ∨ m' = m) ∧ frontOf m' = .ok s := by
  unfold front at h
  split at h
  · rename_i h'; cases h; exact ⟨_, .inl rfl, h'⟩
  · exact ⟨m, .inr rfl, h⟩

/-- Each export of a module whose front succeeds takes at most six C argument words, and each
function of the unit of its name takes the fixed words and those. The optimised module has the
source's exports. -/
theorem front_exportWords {o : Compile.Options} {m : ModSrcI} {s : Src} (h : front o m = .ok s) :
    ∀ e ∈ m.exports, exportWordsOk s.fns e = true := by
  obtain ⟨m', hm | hm, hf⟩ := front_ok h <;> subst hm <;> exact (frontOf_shape hf).choose_spec.exportWords

/-- A successful build compiled the unit of a successful front with `Mod.compile` and recorded the
module's declarations in the compile's output. -/
theorem buildPart_run {o : Compile.Options} {m : ModSrcI} {out : Out}
    (h : buildPart o m = .ok out) (hc : m.cImports = []) : ∃ s out₀, front o m = .ok s ∧
      compile (x64Tgt o) o s ((x64Tgt o).importSigs m.importDecls) = .ok out₀ ∧
      (out₀.exports.all (exportCallable m) && m.exportNames.all (fun n => out₀.exports.any (·.name == n))) = true ∧
      out = out₀.recordDecls m.decls ∧ ((stackLimits m).checks out₀).all (fun c => decide (c.2.1 ≤ c.2.2)) = true := by
  unfold buildPart StackLimits.check at h
  simp only [hc, List.isEmpty_nil, ite_true, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  cases hf : front o m with
  | error e => simp [hf] at h
  | ok s =>
    simp only [hf] at h
    cases hc : compile (x64Tgt o) o s ((x64Tgt o).importSigs m.importDecls) with
    | error e => simp [hc] at h
    | ok out₀ =>
      simp only [hc] at h
      split at h
      · rename_i hx
        cases hk : ((stackLimits m).checks out₀).all (fun c => decide (c.2.1 ≤ c.2.2)) <;>
          simp only [hk, ite_true, ite_false, Bool.false_eq_true, Bool.not_true] at h
        · cases h
        · cases h; exact ⟨s, out₀, rfl, hc, hx, rfl, hk⟩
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
