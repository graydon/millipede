module

public import Millipede.Compile.Driver
public import Millipede.Object.Bytes

/-!
# What the compile of an instance gives

A caller's compile reads an instance of a generic function through `Core.Decl.instantiate`, the
generic function's declaration at the instance's arguments, and the instance is compiled once by
`Driver.compileInstance` from the body the owner's unit holds. This file proves that the two
agree. `Decl.instantiate_ok` reads the declaration of an instance back: its symbol is the
public instance's, its signature is the generic signature with the arguments in place of the
parameters, and its bounds are the generic bounds evaluated at the arguments.
`compileInstance_ok` reads a successful compile back as an `InstanceBuild`, and
`InstanceBuild.sig` and `InstanceBuild.name` show that the compiled function, `Core.Fn.inst` of
the generic body with its calls of instances renamed to the instances at the arguments, has the
symbol and signature the declaration gives, while the fields `costWithin` and `stackWithin` say
that its cost under its cost model and the stack of its code are within the declaration's, because
the compile checks them.
-/

namespace Millipede

open Bytes (bind_eq_ok throw_eq_ok)

namespace Core

/-- The instance of a function has the given symbol. -/
@[simp]
public theorem Fn.inst_name (sym : String) (args : List GenericArg) (f : Fn) :
    (f.inst sym args).name = sym :=
  rfl

/-- The instance of a function has its signature with the arguments in place of the
parameters. -/
@[simp]
public theorem Fn.inst_sig (sym : String) (args : List GenericArg) (f : Fn) :
    (f.inst sym args).sig = f.sig.inst args :=
  rfl

/-- Renaming the calls of a function keeps its symbol. -/
@[simp]
public theorem Fn.renameCalls_name (rename : String → String) (f : Fn) :
    (f.renameCalls rename).name = f.name :=
  rfl

/-- Renaming the calls of a function keeps its signature. -/
@[simp]
public theorem Fn.renameCalls_sig (rename : String → String) (f : Fn) :
    (f.renameCalls rename).sig = f.sig :=
  rfl

/-- A generic declaration instantiated at `args` matches `inst`: the arguments fit `generic`'s
parameters, and `inst` carries the instance symbol, instantiated signature, and evaluated cost
and stack bounds. This is proof-only evidence. -/
public structure GenericInstantiation (width : Width) (decl : Decl) (args : List GenericArg)
    (inst : Decl) (generic : GenericDecl) : Prop where
  /-- the arguments satisfy the generic parameters -/
  argsFit : Generic.argsFit generic.params args = true
  /-- the instantiated declaration equals the generic declaration evaluated at `args` -/
  declEq :
    inst =
      { name := Generic.instanceSymbol decl.name args, sig := decl.sig.inst args,
        cost := .ofNat (decl.cost.eval (Generic.quantity width generic.params args)),
        stack := generic.stack.eval (Generic.quantity width generic.params args),
        bounded := decl.bounded, labels := decl.labels }

/-- When `Decl.instantiate` accepts arguments, the declaration is generic and `args` instantiate
it to `inst` as described by `GenericInstantiation`. The proof unfolds the two checks. -/
public theorem Decl.instantiate_ok {width : Width} {decl : Decl} {args : List GenericArg}
    {inst : Decl} (accepted : decl.instantiate width args = .ok inst) :
    ∃ generic, decl.generic = some generic ∧ GenericInstantiation width decl args inst generic := by
  unfold Decl.instantiate at accepted
  rcases found : decl.generic with _ | generic
  · simp [found, throw_eq_ok] at accepted
  · simp only [found] at accepted
    by_cases fits : Generic.argsFit generic.params args = true
    · simp [fits, pure, Except.pure] at accepted
      exact ⟨generic, rfl, ⟨fits, accepted.symm⟩⟩
    · simp [fits, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map] at accepted

end Core

namespace Driver

/-- What a successful compile of the instance `request` in the unit `owner` gives: the generic
function the unit holds and its declaration, the instance's declaration, the instance's Core
function compiled as a module of its own, and the declaration computed from its code, which is
within the instance's declaration. This is a mix: the generic function, the declarations, the
parts and the compiled function are data, the other fields proofs. -/
public structure InstanceBuild (toolchain : Toolchain) (known : List Core.Decl)
    (owner : CompiledUnit) (request : Core.Instance) where
  /-- the generic function the owner's unit holds -/
  generic : Core.Fn
  /-- the unit holds it under the instance's generic symbol -/
  held : owner.generics.find? (·.name == request.generic) = some generic
  /-- the generic function's declaration -/
  decl : Core.Decl
  /-- the owner's interface declares it -/
  declared : Core.Decl.find? owner.interface.exports request.generic = some decl
  /-- the declaration has the body's signature -/
  sameSig : decl.sig = generic.sig
  /-- the instance's declaration, which callers read -/
  promised : Core.Decl
  /-- it is the generic declaration at the arguments -/
  instantiated : decl.instantiate toolchain.width request.args = .ok promised
  /-- the parts of the compile of the instance's module -/
  parts : UnitParts toolchain
  /-- the instance's function, as a module of its own, compiles to them -/
  compiled :
    compileUnitParts toolchain known
        (instanceModule (instanceFn owner generic promised.name request)) =
      .ok parts
  /-- the instance's compiled function -/
  fn : CompiledFn toolchain
  /-- it is the compiled form of the instance's function -/
  compiledFn :
    Driver.compiledFn toolchain parts (instanceFn owner generic promised.name request) = .ok fn
  /-- the declaration computed from its code -/
  own : Core.Decl
  /-- it is computed from the declarations the compile knows -/
  ownDeclared : declare toolchain known fn = .ok own
  /-- its cost is a number within the declared cost -/
  costWithin : own.cost.terms = [] ∧ own.cost.const ≤ promised.cost.const
  /-- its stack is within the declared stack -/
  stackWithin : own.stack ≤ promised.stack
  /-- it calls only functions of known bounds when the declaration says it does -/
  knownWithin : promised.bounded = true → own.bounded = true
  /-- the object defines only the instance -/
  defines : checkDefines parts.object [promised] = .ok ()

namespace InstanceBuild

variable {toolchain : Toolchain} {known : List Core.Decl} {owner : CompiledUnit}
  {request : Core.Instance}

/-- The instance's function, `Core.Fn.inst` of the generic body under the instance's symbol,
calling the instances the body calls at the instance's arguments. -/
@[expose]
public def instFn (build : InstanceBuild toolchain known owner request) : Core.Fn :=
  instanceFn owner build.generic build.promised.name request

/-- The compiled instance has the symbol of the instance. -/
public theorem name (build : InstanceBuild toolchain known owner request) :
    build.instFn.name = request.symbol := by
  obtain ⟨_, _, spec⟩ := Core.Decl.instantiate_ok build.instantiated
  have named : build.decl.name = request.generic := by
    have := List.find?_some build.declared
    simpa using this
  simp [instFn, instanceFn, spec.declEq, named, Core.Instance.symbol]

/-- The compiled instance has the signature its declaration gives, which is the generic signature
with the arguments in place of the parameters that every caller checks against. -/
public theorem sig (build : InstanceBuild toolchain known owner request) :
    build.instFn.sig = build.promised.sig := by
  obtain ⟨_, _, spec⟩ := Core.Decl.instantiate_ok build.instantiated
  simp [instFn, instanceFn, spec.declEq, build.sameSig]

end InstanceBuild

/-- A successful compile of an instance gives an `InstanceBuild`, and the unit declares the
public instance by its declaration alone. The proof unfolds each check of `compileInstance` and
keeps the branch that does not throw. The unit also lists the C functions the instance calls. -/
public theorem compileInstance_ok {toolchain : Toolchain} {known : List Core.Decl}
    {owner : CompiledUnit} {request : Core.Instance} {unit : CompiledUnit}
    (compiles : compileInstance toolchain known owner request = .ok unit) :
    ∃ build : InstanceBuild toolchain known owner request,
      unit =
        { object := build.parts.object,
          interface := { name := build.promised.name, exports := [build.promised] },
          cImports := cImports build.parts.rewritten } := by
  -- a stage that gives a value gives it without the stage's name
  have stageOk :
    ∀ {α : Type} {name : String} {result : Except String α} {value : α},
      stage name result = .ok value → result = .ok value := by
    intro _ _ result _ ok
    cases result <;> simp_all [stage]
  unfold compileInstance at compiles
  rcases declared : Core.Decl.find? owner.interface.exports request.generic with _ | decl
  · simp [declared, throw_eq_ok] at compiles
  rcases held : owner.generics.find? (·.name == request.generic) with _ | generic
  · simp [declared, held, throw_eq_ok] at compiles
  by_cases sameSig : decl.sig = generic.sig
  rotate_left
  · simp [declared, held, sameSig, throw, throwThe, MonadExceptOf.throw, bind,
      Except.bind] at compiles
  simp only [declared, held, sameSig, ↓reduceIte, bind, Except.bind, pure, Except.pure] at compiles
  -- each stage either fails or goes on, and each check either throws or goes on
  split at compiles
  · cases compiles
  rename_i promised instantiated
  split at compiles
  · cases compiles
  rename_i parts compiled
  split at compiles
  · cases compiles
  rename_i fn compiledOk
  split at compiles
  · cases compiles
  rename_i own ownOk
  split at compiles
  rotate_left
  · split at compiles <;> simp_all [throw, throwThe, MonadExceptOf.throw]
  rename_i costOk
  split at compiles
  rotate_left
  · split at compiles <;> simp_all [throw, throwThe, MonadExceptOf.throw]
  rename_i stackOk
  split at compiles
  rotate_left
  · split at compiles <;> simp_all [throw, throwThe, MonadExceptOf.throw]
  rename_i knownOk
  split at compiles
  · cases compiles
  rename_i definesOk
  simp only [Except.ok.injEq] at compiles
  subst compiles
  refine
    ⟨{ generic, held, decl, declared, sameSig, promised, instantiated := stageOk instantiated,
       parts, compiled, fn, compiledFn := compiledOk, own, ownDeclared := stageOk ownOk,
       costWithin := by simpa using costOk, stackWithin := stackOk,
       knownWithin := fun known => by simpa [known] using knownOk, defines := definesOk },
      rfl⟩

end Driver

end Millipede
