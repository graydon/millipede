module

public import Millipede.Meta.Unit
public import Millipede.Meta.ProgramObligations
public import Millipede.Link.Program
public meta import Millipede.Meta.Unit
public meta import Millipede.Meta.ProgramObligations
public meta import Millipede.Link.Program

/-!
# Externs and programs

`mp extern c "sym" f (params) stack S cost N : T` declares a C function and
`mp extern syscall n f (params) : T` a Linux system call. A call of an extern is an event of the
world, answered by the oracle, so a function that calls an extern, directly or through a callee,
has no normal form, and its obligations are proved on its Core term, by the interval analysis or
with `mp prove`.

The `stack` and `cost` clauses of a C function are numbers known before the program runs: the
stack bytes the function uses besides its return address, and the instructions of one call.
Both are trusted, and a caller's declared cost and stack include them. A caller of a C function
that declares only one of them, or neither, has no bound, because the declaration of that C
function does not bound a call. The compile reads the declaration of each C function a module
calls as it reads the declaration of an import, from `Driver.cDecl`, and the ledger lists it. Two
declarations of one C symbol state the same bounds.

`mp program p units [A, B] (root : R) init f step g invariant I` declares a reactor: the root of
type `R`, which `f` sets up once and `g` updates again and again, each with the signature
`(&mut R) → Unit`. Its code is the compiled units of the modules `A` and `B`, and of the current
module when it ends with `mp unit`, in that order. It defines `p : Link.ProgramEntry`, the
program's name, root and entry symbols, and `mp build p "path"` links the units with
`Link.linkUnits` for x86-64 Linux, or for the target that `target "aarch64-linux"` names, and writes
the executable. Each module's unit for that target is the one `mp unit` compiled when
`set_option mp.targets` listed it; a module without one is refused, so no unit is linked with
another target's. Before the link, `Driver.withInstances` compiles each instance of a generic
function that the units call, once, in the unit that defines the function, and `mp build` writes
each instance's object beside the executable. A program is declared in a module, which imports the
listed modules as any caller does. The link reads each unit's object, which a module publishes only
to a file that sees its private part, so `mp build` runs in a separate file that only links: a file
that is not a module, which imports the program's module, and which defines and proves nothing.

An extern may state a contract over its parameters and its `result`, `ensures Q`, which defines
`f.Post` and `f.Assumption`, the assumption that every event of `f` answers as `Q` says. The oracle
may answer anything, so the contract is trusted: the extern's triple gives `Q` of a result whose
event meets the assumption, and a program's `p.Assumed` is the conjunction of the assumptions of
the externs its module sees. The ledger that `mp build` writes beside the executable, at
`path.ledger`, lists each contract with its statement.

The clause `trace T` of `mp program` states a trace invariant `T : R → List Event → Prop` over the
root and the trace so far. It defines `p.TraceObligations`, that `init` establishes `T` from the
empty trace and `step` preserves it, each by its contract and under `p.Assumed`, which the program
proves as an ordinary theorem. `Link.Headline.Holds.prefixTraces_of_invariant` then carries a
property that `T` gives, closed under prefixes, to the machine's traces. Both `init` and `step`
must be effectful, since a pure function has no trace contract.
-/

@[expose] public meta section

namespace Millipede.Meta

open Lean Elab Command Term Meta
open Millipede.Core

/-- Elaborate and check a generated public definition `defName : ty := value`. -/
def defineCheckedPublic (defName : Name) (ty value : Term) : CommandElabM Unit := do
  elabGenerated
      (←
        `(
public def $(rootIdent defName) : $ty :=
$value))
      [defName]
  checkGenerated defName #[] value ty

/-- The `stack` clause of a C function: the stack bytes it uses besides its return address. -/
syntax mpStack := &" stack " term

/-- `mp extern c "sym" f (params) effects [c] stack S cost N ensures Q : T` declares the C function
`sym` as `f`, of the classes `c`, which uses at most `S` bytes of stack besides its return address,
runs at most `N` instructions in one call, and gives back a result that meets the contract `Q`. -/
syntax (name := mpExternC) "mp " "extern " &"c " str ident (ppSpace bracketedBinder)* (mpEffects)?
  (mpStack)? (mpCost)? (mpEnsures)? " : " term : command

/-- `mp extern syscall n f (params) effects [c] ensures Q : T` declares the Linux system call
number `n` as `f`, of the classes `c`, which gives back a result that meets the contract `Q`. -/
syntax (name := mpExternSyscall) "mp " "extern " &"syscall " num ident (ppSpace bracketedBinder)*
  (mpEffects)? (mpEnsures)? " : " term : command

/-- The term of an optional `ensures` clause. -/
def ensuresOf (clause? : Option (TSyntax ``mpEnsures)) : Option Term :=
  clause?.bind fun
    | `(mpEnsures| ensures $q) => some q
    | _ => none

/-- The name of an extern's events, as a term. -/
def externNameTerm : Callee → CommandElabM Term
  | .externC sym => `(Millipede.ExternName.cfn $(quote sym))
  | .syscall n => `(Millipede.ExternName.syscall $(quote n))
  | .fn _ => throwError "a Millipede function is not an extern"

/-- Define the contract `contract` of the extern `decl`: `f.Post` over its parameters and its
`result`, each word or byte read as its number, and `f.Assumption`, the assumption about the world
that every event of the extern answers as `f.Post` says (`Effect.Answers`), which the ledger lists.
The result is a word, a byte or `Unit`, so that it reads the same at every width. -/
def defineExternContract (decl : FnDecl) (contract : Term) : CommandElabM Unit := do
  unless decl.result matches .scalar .u64 | .scalar .u8 | .unit do
    throwErrorAt contract "the result of an extern with a contract is a word, a byte or `Unit`"
  let name := decl.name
  liftTermElabM do
      let post ← elabContract (decl.params ++ [(`result, decl.result)]) (some contract)
      addMpDef (name ++ `Post) (← inferType post) post (expose := true)
  let ys := (Array.range decl.params.length).map fun k => mkIdent (.mkSimple s!"__mp_y{k}")
  let binders ←
    (ys.zip decl.params.toArray).mapM fun (y, (_, ty)) => do
        `(bracketedBinder| ($y : $(← liftTermElabM ty.lean)))
  let vals ← ys.mapM fun y => `(Millipede.Data.toVal $y:ident)
  let resultTy ← liftTermElabM decl.result.lean
  let value ←
    `(Millipede.Effect.Answers $(← externNameTerm decl.callee) $(mkCIdent (name ++ `sig))
          (fun (__mp_v : $resultTy) => Millipede.Data.toVal __mp_v)
          (fun (__mp_passed : List Millipede.Core.Val) (__mp_b : $resultTy) =>
            ∀ $binders *,__mp_passed= [ $vals,*] → $(mkCIdent (name ++ `Post)) $ys* __mp_b))
  defineCheckedPublic (name ++ `Assumption) (← `(Millipede.Event → Prop)) value

/-- The contracts of the externs that a program whose functions have the effect classes `reached`
may call: each extern of the imported declarations that states one and has a class that a class
in `reached` covers, with the assumption about the world it makes. The classes come from the
declarations of `init` and `step`, so an imported extern that no code of the program can reach adds
no assumption, and a step of class `stdio` reaches an extern of class `stdio.in`. -/
def externContracts (env : Environment) (reached : List Name) : List FnDecl :=
  (declExt.getState env).toList.filterMap fun (n, info) =>
    if
        info.extern?.isSome && env.contains (n ++ `Assumption) &&
          info.effects.any (fun c => reached.any (·.isPrefixOf c)) then
      some info
    else none

/-- The ledger's entry of an extern's contract: the extern and the statement of `f.Post`. -/
def ledgerContract (info : FnDecl) : CommandElabM Ledger.ExternContract := do
  let what :=
    match info.extern? with
    | some (.syscall n) => s!"system call {n}"
    | _ => info.sym
  let some (.defnInfo post) := (← getEnv).find? (info.name ++ `Post)
    | throwError "the contract `{info.name ++ `Post}` is not visible"
  let statement ←
    liftTermElabM do
        return toString (← ppExpr post.value)
  return { callee := s!"{what} ({info.name})", statement }

/-- Register the extern that `stx` declares. An extern that declares no classes has the class of
its own name, and a caller needs no capability for it. -/
@[command_elab mpExternC, command_elab mpExternSyscall]
def elabMpExtern : CommandElab := fun stx => do
  let (callee, id, binders, eff, resultStx, stack?, cost?, ensures?) ← match stx with
    | `(mp extern c $sym:str $id:ident $binders* $[$eff:mpEffects]? $[$stk:mpStack]?
        $[$bound:mpCost]? $[$ens:mpEnsures]? : $ty) =>
      let stack? ← stk.mapM fun | `(mpStack| stack $n) => pure n | _ => throwUnsupportedSyntax
      let cost? ← bound.mapM fun | `(mpCost| cost $n) => pure n | _ => throwUnsupportedSyntax
      pure (Callee.externC sym.getString, id, binders, eff, ty, stack?, cost?, ensuresOf ens)
    | `(mp extern syscall $n:num $id:ident $binders* $[$eff:mpEffects]? $[$ens:mpEnsures]? :
        $ty) =>
      pure (Callee.syscall n.getNat, id, binders, eff, ty, none, none, ensuresOf ens)
    | _ => throwUnsupportedSyntax
  requireModule stx "mp extern"
  liftCoreM (refuseTacticBlocks stx "mp extern")
  let name := (← getCurrNamespace) ++ id.getId
  refuseTakenNames name
  let declared? := declaredEffects eff
  if declared? == some [] then throwErrorAt id "an extern has at least one class"
  let (params, result) ← liftTermElabM <| withSealedBodies do
    let go : CheckM (List (Name × MTy) × MTy) := do
      let params ← readParams (binders.map (·.raw))
      for (x, ty) in params do
        unless ty matches .scalar _ | .slice _ (.scalar .u8) do
          throwErrorAt id "the parameter `{x}` of an extern is a scalar or a byte slice"
      return (params, ← checkType resultStx)
    go.run' 0
  let labels ← liftTermElabM <| withSealedBodies <|
    (externLabels (binders.map (·.raw)) resultStx).run' 0
  let sig : Sig := { params := params.map (·.2.core), result := result.core }
  let sym := match callee with | .externC s => s | _ => toString name
  let declaredCost? ← cost?.mapM (elabStaticNat · "a cost bound")
  let declaredStack? ← stack?.mapM (elabStaticNat · "a stack bound")
  -- a C function's bounds are the module's trust in it, so one symbol has one pair of them
  if let .externC csym := callee then
    if let some old := findCSym? (← getEnv) csym then
      if old.declaredCost? != declaredCost? || old.declaredStack? != declaredStack? then
        throwErrorAt id "the C function `{csym}` is already declared with other bounds; a symbol \
          has one declaration"
  -- `f.sig` marks this module as the extern's, so that an importer keeps its record
  liftTermElabM (addMpDef (name ++ `sig) (mkConst ``Core.Sig) (toExpr sig) (expose := true))
  let decl : FnDecl :=
    { name, sym, params, result, sig, hasEnsures := false, extern? := some callee,
      declaredCost?, declaredStack?,
      effects := declared?.getD [name], caps := { gated := declared?.isSome }, labels }
  modifyEnv fun env => declExt.addEntry env decl
  if let some contract := ensures? then defineExternContract decl contract
  -- the triple of a call, which callers' specifications read: one event of the extern's name, and
  -- the contract's statement of its result where the event meets the contract
  if let some (some (stmt, proof), _) ← liftTermElabM (externTriple name decl) then
    let tripleName := rootIdent (name ++ `triple)
    withStdWP <| elabGenerated (← `(public theorem $tripleName : $stmt := $proof))
      [name ++ `triple]

/-- A program declared in this module: its entry and the modules whose units it links. This is
data. -/
structure DeclaredProgram where
  /-- the program's name, root and entry symbols -/
  entry : Link.ProgramEntry
  /-- the modules whose units the program links, in link order -/
  units : List Name
  /-- the contracts of the externs the program's proofs may assume, which the ledger lists -/
  externContracts : List Ledger.ExternContract := []
  /-- the Millipede root type -/
  root : MTy := .unit
  /-- the Lean name of the initialization function -/
  initName : Name := .anonymous
  /-- the Lean name of the step function -/
  stepName : Name := .anonymous

/-- Project a declared program to the bridge-assembly input record. -/
def DeclaredProgram.bridgeInput (declared : DeclaredProgram) : ProgramBridgeInput :=
  { entry := declared.entry, units := declared.units, root := declared.root
    initName := declared.initName, stepName := declared.stepName }

/-- The programs declared in this module and its imports, by name. A program is its entry and
the names of its units, so publishing it publishes no body. An importer keeps a program only from
the module that declares it. -/
initialize programExt :
  SimplePersistentEnvExtension (Name × DeclaredProgram) (NameMap DeclaredProgram) ←
  registerOwnedExtension
      { addEntryFn := fun m (n, p) => m.insert n p
        addImportedFn := fun _ => {} } fun env m (n, _) => definedIn env m n

/-- The list of modules whose units a program links. -/
syntax mpUnits := &" units " "[" ident,* "]"

/-- The trace invariant of a program, over its root and its trace. -/
syntax mpTrace := &" trace " term:max

/-- `mp program p units [A, B] (root : R) init f step g trace T invariant I` declares a reactor
program, with the trace invariant `T`. -/
syntax (name := mpProgram) "mp " "program " ident (mpUnits)? "(" ident " : " term ")" &" init "
  ident &" step " ident (mpTrace)? &" invariant " term : command

/-- `mp obligations p` assembles `p.meaning`, `p.contracts`, `p.specs`, `p.coreInvariant`,
`p.programSpecs`, `p.sources`, `p.contracts_eq`, and `p.sourceObligations_of` from proved unit
bridges of the program `p`, failing with the first missing obligation if any function or unit is
not covered. -/
syntax (name := mpObligations) "mp " &"obligations " ident : command

/-- The C objects a build links before the program's units, as ELF relocatable files. -/
syntax mpCObjects := &" c " "[" str,* "]"

/-- The mark of a build that links units whose theorems are not all proved. -/
syntax mpUnproved := &" unproved"

/-- The target of a build, named as `Millipede.toolchainNamed?` names it. -/
syntax mpTarget := &" target " str

/-- `mp build p "path"` links the program `p` and writes the executable at `path`, the object of
its entry at `path.entry.o`, and the object of its `i`th instance at `path.inst<i>.o`.
`mp build p "path" c ["sys.o"]` links the C objects first, and
`mp build p "path" target "aarch64-linux"` builds for the target named, x86-64 Linux by default. -/
syntax (name := mpBuild) "mp " "build " ident str (mpCObjects)? (mpUnproved)? (mpTarget)? : command

/-- The declaration record of a reactor function, checked to have the signature
`(&mut root) → Unit`. -/
def reactorFn (id : Ident) (root : MTy) : CommandElabM FnDecl := do
  let some info ←
    liftCoreM (resolveFn? id) | throwErrorAt id "`{id.getId}` is not a Millipede function"
  unless info.params.map (·.2) == [.ref true root] && info.result == .unit do
    throwErrorAt id "`{info.name}` must have the signature (&mut {root.display}) → Unit"
  return info

deriving instance ToExpr for Link.ProgramEntry

/-- Define `p.Assumed`, the assumptions about the world that the program `p`'s proofs may make:
every event answers as the contract of each extern in `contracts` says. -/
def defineAssumed (name : Name) (contracts : List FnDecl) : CommandElabM Unit := do
  let e := mkIdent `__mp_e
  let parts ← contracts.toArray.mapM fun info => `($(mkCIdent (info.name ++ `Assumption)) $e)
  let body ←
    if parts.isEmpty then
      `(True)
    else
      parts.pop.foldrM (init := parts.back!) fun part acc => `($part ∧ $acc)
  defineCheckedPublic (name ++ `Assumed) (← `(Millipede.Event → Prop))
      (← `(fun ($e : Millipede.Event) => $body))

/-- Define the trace invariant `p.TraceInvariant` of the program `p`, over its root of Lean type
`rootTy` and its trace, and the statement of its obligations, `p.TraceObligations`, over the
contracts of `init` and `step` (`Effect.ReactorTraces`). `Link.TraceObligations.ofReactor` reads
a proof of it as the obligations of the program's trace invariant over Core values. -/
def defineTraceObligations (name : Name) (rootTy traceInv : Term) (init step : FnDecl) :
    CommandElabM Unit := do
  for f in [init, step] do
    unless f.effectful && f.hasNormalForm do
      throwError "a trace invariant needs `{f.name}` to call an extern and state its trace \
        contract"
  defineCheckedPublic (name ++ `TraceInvariant) (← `($rootTy → List Millipede.Event → Prop))
      traceInv
  let contract (f : FnDecl) : CommandElabM Term :=
    `(({ pre := $(mkCIdent (f.name ++ `Pre)), post := $(mkCIdent (f.name ++ `Post)) } :
        Millipede.Effect.ReactorContract $rootTy))
  let obligations ←
    `(Millipede.Effect.ReactorTraces $(← contract init) $(← contract step)
          $(mkCIdent (name ++ `Assumed)) $(mkCIdent (name ++ `TraceInvariant)))
  defineCheckedPublic (name ++ `TraceObligations) (← `(Prop)) obligations

/-- Assemble the `Sources` and `SourceObligations` bridge for a declared program `name`. -/
def buildProgramBridge (name : Name) : CommandElabM Unit := do
  let some declared := (programExt.getState (← getEnv)).find? name
    | throwError "`{name}` is not a declared Millipede program"
  buildProgramBridgeFor name declared.bridgeInput

@[command_elab mpObligations]
def elabMpObligations : CommandElab := fun stx => do
  requireModule stx "mp obligations"
  let
    `(
mp obligations $id:ident) :=
    stx | throwUnsupportedSyntax
  buildProgramBridge (← liftCoreM (realizeGlobalConstNoOverload id))

@[command_elab mpProgram]
def elabMpProgram : CommandElab := fun stx =>
  failClosed do
    requireModule stx "mp program"
    liftCoreM (refuseTacticBlocks stx "mp program")
    let
      `(
mp program $id:ident$[$unitsClause:mpUnits]?($_:ident : $rootStx) init $initId:ident step
$stepId:ident$[$traceClause:mpTrace]? invariant $inv) :=
      stx
      | throwUnsupportedSyntax
    let name := (← getCurrNamespace) ++ id.getId
    refuseTaken
        [name, name ++ `Invariant, name ++ `InitEstablishes, name ++ `StepPreserves,
          name ++ `Assumed, name ++ `TraceInvariant, name ++ `TraceObligations]
        m!"the names of the program `{name}` and of its invariant's statements"
    let listed : Array Ident :=
      (unitsClause.map fun
            | `(mpUnits| units [$modules,*]) => modules.getElems
            | _ => #[]).getD
        #[]
    let root ← liftTermElabM <| withSealedBodies <| (checkType rootStx).run' 0
    let init ← reactorFn initId root
    let step ← reactorFn stepId root
    -- the listed modules, which must be imported, then the current module
    let env ← getEnv
    let mut linked : List Name := []
    for unitId in listed do
      let moduleName := unitId.getId
      unless env.getModuleIdx? moduleName |>.isSome do
        throwErrorAt unitId "`{moduleName}` is not an imported module"
      linked := linked ++ [moduleName]
    let units := linked ++ [env.mainModule]
    checkExternAgreement env stx units
    let entry : Link.ProgramEntry :=
      { name := toString name, root := root.core, init := init.sym, step := step.sym }
    -- the invariant, which `init` establishes and `step` preserves, over normal forms, made before
    -- the program is recorded
    let rootTy ← liftTermElabM root.lean
    defineCheckedPublic (name ++ `Invariant) (← `($rootTy → Prop)) inv
    if !init.effectful && !step.effectful then
      let invId := mkCIdent (name ++ `Invariant)
      defineCheckedPublic (name ++ `InitEstablishes) (← `(Prop))
          (←
            `(∀ (r : $rootTy) (r' : Unit × $rootTy),
                  $(mkCIdent init.name) r = some r' → $invId r'.2))
      defineCheckedPublic (name ++ `StepPreserves) (← `(Prop))
          (←
            `(∀ (r : $rootTy) (r' : Unit × $rootTy),
                  $invId r → $(mkCIdent step.name) r = some r' → $invId r'.2))
    -- the relation of the root's guards, which every step keeps
    programRelation name root rootTy step
    let contracts := externContracts (← getEnv) (init.effects ++ step.effects)
    defineAssumed name contracts
    if let some clause := traceClause then
      let `(mpTrace| trace $traceInv) := clause | throwUnsupportedSyntax
      defineTraceObligations name rootTy traceInv init step
    let externContracts ← contracts.mapM ledgerContract
    liftTermElabM do
        addMpDef name (mkConst ``Link.ProgramEntry) (toExpr entry) (expose := true)
    let declared : DeclaredProgram :=
      { entry, units, externContracts, root, initName := init.name, stepName := step.name }
    modifyEnv fun env => programExt.addEntry env (name, declared)
    tryBuildProgramBridgeFor name declared.bridgeInput

/-- The compiled unit of a module, for a link: its interface and its object. The current module's
unit is the one `mp unit` published or a fresh compile. -/
def linkedUnit (ref : Syntax) (toolchain : Toolchain) (moduleName : Name) :
    CommandElabM (CompiledUnit × List Name × List String) := do
  let env ← getEnv
  if moduleName == env.mainModule then
    return (← currentUnit ref toolchain, unprovedFns env, privateSymbols env)
  match findUnit? env moduleName toolchain.name with
  | none =>
    if (findUnit? env moduleName).isSome then
      throwErrorAt ref "`{moduleName}` was not compiled for {toolchain.name}, and a unit is not \
        linked with another target's; its file lists {toolchain.name} in `mp.targets`"
    else
      throwErrorAt ref "`{moduleName}` publishes no unit; it ends with `mp unit`"
  | some { object := none, .. } =>
    throwErrorAt ref "the object of `{moduleName}` is not visible; the link reads it in a file \
      that only links, which is not a module"
  |
  some
      { interface, unproved, object := some object, generics, genericCalls, instances, cImports,
        imports, privateSyms, .. } =>
    return ({ interface, object, generics, genericCalls, instances, cImports, imports }, unproved,
        privateSyms)

/-- Refuse a link in which a unit imports a private function of another unit, which no compile
makes, since an importer sees no declaration of a private function: each private function's
symbol is global in the unit's object, under a name private to its module, and the link resolves
an import by name. -/
def checkPrivateImports (ref : Syntax) (linked : List (CompiledUnit × List String)) :
    CommandElabM Unit := do
  for (unit, _) in linked do
    for sym in unit.object.symbols do
      if sym.def?.isNone then
        if let some _ :=
            linked.find? fun (other, hidden) =>
              other.interface.name != unit.interface.name && hidden.contains sym.name then
          throwErrorAt ref "the program is refused: `{unit.interface.name}` imports `{sym.name}`, \
            a private function of another module"

@[command_elab mpBuild]
def elabMpBuild : CommandElab := fun stx => do
  let `(mp build $id:ident $pathLit:str $[$objs:mpCObjects]? $[$allowUnproved:mpUnproved]?
      $[$target:mpTarget]?) := stx
    | throwUnsupportedSyntax
  let path := pathLit.getString
  let name ← liftCoreM (realizeGlobalConstNoOverload id)
  let some declared := (programExt.getState (← getEnv)).find? name
    | throwErrorAt id "`{name}` is not a Millipede program"
  let targetName :=
    (target.map fun | `(mpTarget| target $name:str) => name.getString | _ => "").getD defaultTarget
  let some toolchain := toolchainNamed? targetName
    | throwErrorAt stx "`{targetName}` is not a target; the targets are {toolchains.map (·.name)}"
  let linked ← declared.units.mapM (linkedUnit stx toolchain)
  let unproved := linked.flatMap (·.2.1)
  checkPrivateImports stx (linked.map fun (unit, _, hidden) => (unit, hidden))
  unless unproved.isEmpty || allowUnproved.isSome do
    throwErrorAt stx "the theorems of {unproved} are not all proved, so the program is not built; \
      `mp build p \"path\" unproved` builds an executable that no theorem covers"
  -- a C object is a unit that declares nothing
  let cPaths : Array String :=
    (objs.map fun
      | `(mpCObjects| c [$paths,*]) => paths.getElems.map (·.getString)
      | _ => #[]).getD #[]
  let cUnits ← cPaths.toList.mapM fun (cPath : String) => do
    let object ← Emit.readObjectFile ⟨cPath⟩
    return ({ object, interface := { name := cPath, exports := [] } } : CompiledUnit)
  -- the instances the units call, each compiled once after the unit that defines it
  let units ← match Driver.withInstances toolchain (cUnits ++ linked.map (·.1)) with
    | .ok units => pure units
    | .error msg => throwErrorAt stx "the program is refused: {msg}"
  match Link.linkUnitsFast toolchain units declared.entry with
  | .error msg => throwErrorAt stx "the program is refused: {msg}"
  | .ok built =>
    Emit.writeExecutableFile path (ByteArray.mk built.executable.toArray)
    let ledger := built.ledger toolchain units declared.entry
    IO.FS.writeFile (path ++ ".ledger")
      { ledger with executable := path, externContracts := declared.externContracts }.render
    let given : List String := (cUnits ++ linked.map (·.1)).map (·.interface.name)
    let instanceUnits := units.filter fun unit => !given.contains unit.interface.name
    for (unit, i) in instanceUnits.zipIdx do
      Emit.writeObjectFile (path ++ s!".inst{i}.o") unit.object
    if let some entry := built.objects.getLast? then
      Emit.writeObjectFile (path ++ ".entry.o") entry

end Millipede.Meta
