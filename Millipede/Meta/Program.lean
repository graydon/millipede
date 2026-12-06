module

public import Millipede.Meta.Module
public import Millipede.Link.Program
public import Millipede.Object.Emit
public meta import Millipede.Meta.Module
public meta import Millipede.Link.Program
public meta import Millipede.Object.Emit

/-!
# Externs and programs

`mp extern c "sym" f (params) : T` declares a C function and `mp extern syscall n f (params) : T`
a Linux system call. A call of an extern is an event of the world, answered by the oracle, so a
function that calls an extern, directly or through a callee, has no normal form, and its
obligations are proved on its Core term, by the interval analysis or with `mp prove`.

`mp program p (root : R) init f step g invariant I` declares a reactor: the root of type `R`, which
`f` sets up once and `g` updates again and again, each with the signature `(&mut R) → Unit`. It
defines `p : Link.Program` from the current module, and `mp build p "path"` compiles and links it
for x86-64 Linux and writes the executable. A program whose functions are not all proved is
refused, with a message that names the functions left.
-/

@[expose] public meta section

namespace Millipede.Meta

open Lean Elab Command Term Meta
open Millipede.Core

deriving instance ToExpr for Link.Program

/-- `mp extern c "sym" f (params) : T` declares the C function `sym` as `f`. -/
syntax (name := mpExternC) "mp " "extern " &"c " str ident (ppSpace bracketedBinder)* " : " term :
  command

/-- `mp extern syscall n f (params) : T` declares the Linux system call number `n` as `f`. -/
syntax (name := mpExternSyscall) "mp " "extern " &"syscall " num ident (ppSpace bracketedBinder)*
  " : " term : command

/-- Register an extern, whose calls Core makes to `callee`. -/
def declareExtern (id : Ident) (callee : Callee) (binders : Array Syntax) (resultStx : Term) :
    CommandElabM Unit := do
  let name := (← getCurrNamespace) ++ id.getId
  let (params, result) ← liftTermElabM do
    let go : CheckM (List (Name × MTy) × MTy) := do
      let params ← readParams binders
      for (x, ty) in params do
        unless ty matches .scalar _ do
          throwErrorAt id "the parameter `{x}` of an extern is a scalar"
      return (params, ← checkType resultStx)
    go.run' 0
  let sig : Sig := { params := params.map (·.2.core), result := result.core }
  let sym := match callee with
    | .externC s => s
    | _ => toString name
  modifyEnv fun env => fnExt.addEntry env
    { name, sym, params, result, sig, proved := true, hasEnsures := false,
      core := { name := sym, sig, body := .atom .unit }, callees := [], extern? := some callee,
      effectful := true }

@[command_elab mpExternC] def elabMpExternC : CommandElab := fun stx => do
  let sym := stx[3].isStrLit?.getD ""
  declareExtern ⟨stx[4]⟩ (.externC sym) stx[5].getArgs ⟨stx[7]⟩

@[command_elab mpExternSyscall] def elabMpExternSyscall : CommandElab := fun stx => do
  let number := stx[3].isNatLit?.getD 0
  declareExtern ⟨stx[4]⟩ (.syscall number) stx[5].getArgs ⟨stx[7]⟩

/-- The programs declared in this module and their imports, by name. -/
initialize programExt : SimplePersistentEnvExtension (Name × Link.Program) (NameMap Link.Program) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m (n, p) => m.insert n p
    addImportedFn := fun mods => mods.foldl (fun m es => es.foldl (fun m (n, p) => m.insert n p) m) {}
  }

/-- `mp program p (root : R) init f step g invariant I` declares a reactor program. -/
syntax (name := mpProgram) "mp " "program " ident "(" ident " : " term ")" &" init " ident
  &" step " ident &" invariant " term : command

/-- `mp build p "path"` compiles and links the program `p` and writes the executable. -/
syntax (name := mpBuild) "mp " "build " ident str : command

/-- The record of a reactor function, checked to have the signature `(&mut root) → Unit`. -/
def reactorFn (id : Ident) (root : MTy) : CommandElabM FnInfo := do
  let some info ← liftCoreM (resolveFn? id)
    | throwErrorAt id "`{id.getId}` is not a Millipede function"
  let name := info.name
  unless info.params.map (·.2) == [.ref true root] && info.result == .unit do
    throwErrorAt id "`{name}` must have the signature (&mut {root.display}) → Unit"
  return info

@[command_elab mpProgram] def elabMpProgram : CommandElab := fun stx => do
  let id : Ident := ⟨stx[2]⟩
  let name := (← getCurrNamespace) ++ id.getId
  let rootStx : Term := ⟨stx[6]⟩
  let root ← liftTermElabM do
    let go : CheckM MTy := checkType rootStx
    go.run' 0
  let init ← reactorFn ⟨stx[9]⟩ root
  let step ← reactorFn ⟨stx[11]⟩ root
  let coreModule ← liftCoreM currentModule
  let prog : Link.Program :=
    { name := toString name, modules := [coreModule], root := root.core, init := init.sym,
      step := step.sym }
  liftTermElabM do
    addMpDef name (mkConst ``Link.Program) (toExpr prog)
  modifyEnv fun env => programExt.addEntry env (name, prog)
  -- the invariant, which `init` establishes and `step` preserves, over normal forms
  let inv : Term := ⟨stx[13]⟩
  let rootTy ← liftTermElabM root.lean
  elabCommand (← `(public def $(rootIdent (name ++ `Invariant)) : $rootTy → Prop := $inv))
  if !init.effectful && !step.effectful then
    let invId := mkCIdent (name ++ `Invariant)
    elabCommand (← `(public def $(rootIdent (name ++ `InitEstablishes)) : Prop :=
      ∀ (r : $rootTy) (r' : Unit × $rootTy), $(mkCIdent init.name) r = some r' → $invId r'.2))
    elabCommand (← `(public def $(rootIdent (name ++ `StepPreserves)) : Prop :=
      ∀ (r : $rootTy) (r' : Unit × $rootTy), $invId r → $(mkCIdent step.name) r = some r' →
        $invId r'.2))

@[command_elab mpBuild] def elabMpBuild : CommandElab := fun stx => do
  let id : Ident := ⟨stx[2]⟩
  let path := stx[3].isStrLit?.getD ""
  let name ← liftCoreM (realizeGlobalConstNoOverload id)
  let some prog := (programExt.getState (← getEnv)).find? name
    | throwErrorAt id "`{name}` is not a Millipede program"
  let unproved := (moduleFns (← getEnv)).filter (!·.proved) |>.map (·.name)
  unless unproved.isEmpty do
    throwErrorAt stx "the theorems of {unproved} are not all proved, so the program is not built"
  match Link.build X64.linuxToolchain prog with
  | .error msg => throwErrorAt stx "the program is refused: {msg}"
  | .ok built => Emit.writeExecutableFile path (ByteArray.mk built.executable.toArray)

end Millipede.Meta
