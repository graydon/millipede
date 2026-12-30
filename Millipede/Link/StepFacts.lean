module

public import Millipede.Link.Program
public import Millipede.Link.Compiled
import Millipede.Compile.InstanceProofs

/-!
# What a compile of a program gives

A program's compiles are of two kinds, as `CompileStep.Compiles` says: a module compiled by
`Driver.compileUnit`, and an instance of a generic function compiled by `Driver.compileInstance` in
the unit of the module that defines the function. `CompileStep.Compiles.facts` reads either kind
back as one record, `StepFacts`, which is what the theorems of the link use of a compile: the
compile up to the object and what it checked, the unit's object and C functions, that the unit
declares exactly the module's functions, in order, and for each function that is not generic a
declaration that covers what its code needs.

The declaration a caller reads of a module's function is the one `Driver.declare` computes from
its code. The declaration of an instance is its generic function's at the instance's arguments,
whose stack and cost the compile checks to be at least those of the declaration `Driver.declare`
computes from the instance's code. `DeclCovers` says what both give: the name and signature of the
declaration `Driver.declare` computes, at least its stack, and at least its cost when that is a
number.
-/

namespace Millipede.Driver

open Millipede.Core
open Bytes (bind_eq_ok throw_eq_ok)

/-- The declaration of a generic function has its name, publishes no body and is generic. -/
theorem declareGeneric_ok {toolchain : Toolchain} {known : List Decl} {requests : List Instance}
    {fn : Fn} {decl : Decl} (declared : declareGeneric toolchain known requests fn = .ok decl) :
    decl.name = fn.name ∧ decl.inlineBody = none ∧ decl.generic.isSome = true := by
  simp only [declareGeneric, bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at declared
  split at declared
  · cases declared
  · split at declared
    · split at declared
      · cases declared
      · cases declared
        simp
    · cases declared

/-- What `declareFns` gives a list of functions, generic or not: a declaration of each function's
name, in order, a body published only of a function of the list, and a declaration that is not
generic only of a function that is not generic. -/
theorem declareFns_decls {toolchain : Toolchain} {scope : DeclScope toolchain} :
    ∀ {known : KnownDecls} {fns : List Fn} {decls : List Decl},
      declareFns toolchain scope known fns = .ok decls →
        decls.map (·.name) = fns.map (·.name) ∧
          (∀ decl ∈ decls,
            ∀ body, decl.inlineBody = some body → body ∈ fns ∧ body.params.isEmpty = true) ∧
          ∀ (index : Nat) (decl : Decl),
            decls[index]? = some decl →
              decl.generic = none → ∃ src : Fn, fns[index]? = some src ∧ src.params.isEmpty = true
  | _, [], _, declared => by
    simp only [declareFns, Except.ok.injEq] at declared
    subst declared
    simp only [List.map_nil, List.not_mem_nil, false_implies, implies_true, List.getElem?_nil,
      reduceCtorEq, true_and]
  | known, published :: tail, decls, declared => by
    by_cases concrete : published.params.isEmpty = true
    · simp only [declareFns, concrete, ↓reduceIte, bind_eq_ok, pure, Except.pure,
        Except.ok.injEq] at declared
      obtain ⟨fn, fnOk, declared⟩ := declared
      obtain ⟨decl, declOk, declared⟩ := declared
      obtain ⟨later, laterOk, rfl⟩ := declared
      obtain ⟨named, -, body⟩ := declare_name (stage_ok declOk)
      obtain ⟨samePublished, coreName, -⟩ := compiledFn_core fnOk
      obtain ⟨laterNamed, laterBodies, laterGeneric⟩ := declareFns_decls laterOk
      refine
        ⟨by simp [named, coreName, laterNamed], fun other member published' found => ?_,
          fun index other found plain => ?_⟩
      · rcases List.mem_cons.mp member with rfl | inLater
        · rw [body] at found
          split at found <;> cases found
          rw [samePublished]
          exact ⟨List.mem_cons_self, concrete⟩
        · exact (laterBodies other inLater published' found).imp_left (List.mem_cons_of_mem _)
      · cases index with
        | zero => exact ⟨published, rfl, concrete⟩
        | succ index => simpa using laterGeneric index other found plain
    · simp only [declareFns, concrete, Bool.false_eq_true, ↓reduceIte, bind_eq_ok, pure,
        Except.pure, Except.ok.injEq] at declared
      obtain ⟨decl, declOk, declared⟩ := declared
      obtain ⟨_, -, declared⟩ := declared
      obtain ⟨later, laterOk, rfl⟩ := declared
      obtain ⟨named, noBody, generic⟩ := declareGeneric_ok (stage_ok declOk)
      obtain ⟨laterNamed, laterBodies, laterGeneric⟩ := declareFns_decls laterOk
      refine
        ⟨by simp [named, laterNamed], fun other member published' found => ?_,
          fun index other found plain => ?_⟩
      · rcases List.mem_cons.mp member with rfl | inLater
        · rw [noBody] at found
          cases found
        · exact (laterBodies other inLater published' found).imp_left (List.mem_cons_of_mem _)
      · cases index with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at found
          subst found
          simp [plain] at generic
        | succ index => simpa using laterGeneric index other found plain

/-- What `declareFns` gives the function at each position of a list none of which is generic: a
`MappedStage` relating each source function to its compiled form and declaration computed against
the declarations before it. -/
theorem declareFns_stage {toolchain : Toolchain} {scope : DeclScope toolchain} :
    ∀ {known : KnownDecls} {fns : List Fn} {decls : List Decl},
      (∀ fn ∈ fns, fn.params.isEmpty = true) →
        declareFns toolchain scope known fns = .ok decls →
        Link.MappedStage
          ⟨Core.Fn.name, Core.Decl.name, fun index src decl =>
            ∃ fn : CompiledFn toolchain,
              compiledFn toolchain scope.parts src = .ok fn ∧
                declare toolchain
                    (known.exports ++ decls.take index ++ scope.imports ++ known.instances) fn =
                  .ok decl,
            fns, decls⟩
  | _, [], decls, _, declared => by
    simp only [declareFns, Except.ok.injEq] at declared
    subst declared
    exact ⟨rfl, fun _ _ _ ha => nomatch ha⟩
  | known, published :: tail, decls, concrete, declared => by
    have hConc := concrete published List.mem_cons_self
    simp only [declareFns, hConc, ↓reduceIte, bind_eq_ok, pure, Except.pure,
      Except.ok.injEq] at declared
    obtain ⟨fn, fnOk, declared⟩ := declared
    obtain ⟨decl, declOk, declared⟩ := declared
    obtain ⟨later, laterOk, rfl⟩ := declared
    have ih := declareFns_stage (fun g member => concrete g (List.mem_cons_of_mem _ member)) laterOk
    refine ⟨by simp [ih.length], fun index src d hSrc hDecl => ?_⟩
    cases index with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hSrc hDecl
      subst hSrc
      subst hDecl
      obtain ⟨named, -⟩ := declare_name (stage_ok declOk)
      obtain ⟨-, coreName, -⟩ := compiledFn_core fnOk
      exact ⟨named.trans coreName, fn, fnOk, by simpa using stage_ok declOk⟩
    | succ index =>
      obtain ⟨hk, hRest⟩ := ih.at_ index src d hSrc hDecl
      obtain ⟨fn', hFn', hDecl'⟩ := hRest
      exact ⟨hk, fn', hFn', by simpa [List.append_assoc] using hDecl'⟩

/-- The declaration `decl` a caller reads of a function covers the declaration `own` that `declare`
computes from its code: it has the same name and signature, at least its stack, and, when it bounds
a call by a number, `own` does too, by a number no larger. This is proof-only evidence. -/
public structure DeclCovers (own decl : Decl) : Prop where
  /-- the same name -/
  name : decl.name = own.name
  /-- the same signature -/
  sig : decl.sig = own.sig
  /-- at least the stack -/
  stack : own.stack ≤ decl.stack
  /-- at least the bound on the instructions, when it is a number -/
  cost :
    decl.bounded = true →
      decl.cost.terms = [] →
      own.bounded = true ∧ own.cost.terms = [] ∧ own.cost.const ≤ decl.cost.const
  /-- at least the bound in the sizes of the arguments, when there is one -/
  sized :
    ∀ b,
      decl.sizeCost = some b → ∃ b', own.sizeCost = some b' ∧ ∀ sizes, b'.eval sizes ≤ b.eval sizes

/-- A declaration covers itself. -/
public theorem DeclCovers.refl (decl : Decl) : DeclCovers decl decl :=
  ⟨rfl, rfl, Nat.le_refl _, fun bounded constant => ⟨bounded, constant, Nat.le_refl _⟩,
    fun b found => ⟨b, found, fun _ => Nat.le_refl _⟩⟩

/-- The declaration of an instance of a generic function has no cost in the sizes of its
arguments. -/
theorem instantiate_sizeCost {width : Width} {decl promised : Decl} {args : List GenericArg}
    (instantiated : decl.instantiate width args = .ok promised) : promised.sizeCost = none := by
  unfold Decl.instantiate at instantiated
  simp only [bind, Except.bind, pure, Except.pure] at instantiated
  split at instantiated
  · rename_i generic _
    cases fits : Generic.argsFit generic.params args <;>
      simp [fits, throw, throwThe, MonadExceptOf.throw] at instantiated
    rw [← instantiated]
  · simp [throw, throwThe, MonadExceptOf.throw] at instantiated

end Millipede.Driver

namespace Millipede.Link

open Millipede.Core
open Millipede.Driver (UnitParts PartsFacts CompiledFn compiledFn declare DeclCovers)

/-- What a compile of a program gives, as the theorems of the link use it: the compile up to the
object and what it checked, the declarations of the instances its module calls, the unit's
object, C functions and declarations, and for each function that is not generic, its compiled
form, the declaration `Driver.declare` computes for it against the declarations before it and those
the compile is made against, and the unit's declaration, which covers it. This is proof-only
evidence. -/
public structure StepFacts (toolchain : Toolchain) (step : CompileStep)
    (parts : UnitParts toolchain) : Prop where
  /-- the compile up to the object gives `parts` -/
  partsOk : Driver.compileUnitParts toolchain step.imports step.module = .ok parts
  /-- what the compile up to the object checked -/
  facts : PartsFacts toolchain step.imports step.module parts
  /-- the declarations of the instances the module calls -/
  instances :
    Driver.importedInstances toolchain.width step.imports step.module.instances = .ok step.instances
  /-- the module's functions are all generic, or none is and it calls instances at closed
  arguments -/
  separable : CompileStep.separable step.module = true
  /-- the unit's object is the compile's -/
  object : step.unit.object = parts.object
  /-- the unit lists the C functions of the module after the Core passes -/
  cImports : step.unit.cImports = Driver.cImports parts.rewritten
  /-- the object defines only what the unit declares -/
  defines : Driver.checkDefines step.unit.object step.unit.interface.exports = .ok ()
  /-- the unit declares exactly the module's functions, in order -/
  names : step.unit.interface.exports.map (·.name) = step.module.fns.map (·.name)
  /-- each body the unit publishes is a function of the module that is not generic -/
  published :
    ∀ decl ∈ step.unit.interface.exports,
      ∀ body, decl.inlineBody = some body → body ∈ step.module.fns ∧ body.params.isEmpty = true
  /-- a declaration that is not generic is of a function that is not generic -/
  generic :
    ∀ (index : Nat) (decl : Decl),
      step.unit.interface.exports[index]? = some decl →
        decl.generic = none →
        ∃ src : Fn, step.module.fns[index]? = some src ∧ src.params.isEmpty = true
  /-- each function that is not generic has a compiled form and a declaration that covers the one
  `declare` computes -/
  declared :
    ∀ (index : Nat) (src : Fn),
      step.module.fns[index]? = some src →
        src.params.isEmpty = true →
        ∃ (fn : CompiledFn toolchain) (own decl : Decl),
          compiledFn toolchain parts src = .ok fn ∧
            step.unit.interface.exports[index]? = some decl ∧
            declare toolchain (step.unit.interface.exports.take index ++ step.known) fn = .ok own ∧
            DeclCovers own decl

/-- A separable module with a function that is not generic has none that is generic. -/
theorem CompileStep.separable_concrete {module : Core.Module}
    (separable : CompileStep.separable module = true) {fn : Core.Fn} (member : fn ∈ module.fns)
    (plain : fn.params.isEmpty = true) : ∀ g ∈ module.fns, g.params.isEmpty = true := by
  simp only [CompileStep.separable, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true,
    Bool.not_eq_true'] at separable
  rcases separable with ⟨allConcrete, -⟩ | allGeneric
  · exact allConcrete
  · have := allGeneric fn member
    simp [plain] at this

/-- A non-generic function belonging to a module together with membership and non-generic proofs.
This is a mix: `fn` is data, while `member` and `plain` are proof-only evidence. -/
public structure ConcreteFnWitness (module : Core.Module) where
  /-- the non-generic function -/
  fn : Core.Fn
  /-- proof that `fn` belongs to `module` -/
  member : fn ∈ module.fns
  /-- proof that `fn` has no generic parameters -/
  plain : fn.params.isEmpty = true

/-- A compile with a function that is not generic has none that is generic. -/
public theorem StepFacts.concrete {toolchain : Toolchain} {step : CompileStep}
    {parts : Driver.UnitParts toolchain} (facts : StepFacts toolchain step parts)
    (witness : ConcreteFnWitness step.module) : ∀ g ∈ step.module.fns, g.params.isEmpty = true :=
  CompileStep.separable_concrete facts.separable witness.member witness.plain

/-- The module of one function after the Core passes is the inliner's output from it. -/
theorem instanceModule_rewritten {toolchain : Toolchain} {known : List Decl} {fn : Fn}
    {parts : UnitParts toolchain} (concrete : fn.params.isEmpty = true)
    (facts : PartsFacts toolchain known (Driver.instanceModule fn) parts) :
    parts.rewritten.fns =
      [{ fn with body := Inline.inlineExp (Inline.visible known []) fn.body }] := by
  rw [facts.rewritten]
  simp [Inline.module, Driver.concreteModule, Driver.instanceModule, concrete]

/-- A module compiled by `Driver.compileUnit` satisfies `StepFacts`. -/
private theorem compiles_module_facts {toolchain : Toolchain} {step : CompileStep}
    (separable : CompileStep.separable step.module = true)
    (instancesOk :
      Driver.importedInstances toolchain.width step.imports step.module.instances =
        .ok step.instances)
    (compiled : Driver.compileUnit toolchain step.imports step.module = .ok step.unit) :
    ∃ parts, StepFacts toolchain step parts := by
  have unitFacts := Driver.compileUnit_facts compiled
  obtain ⟨pw⟩ := unitFacts.partsWitness
  have sameInst : pw.instances = step.instances :=
    Except.ok.inj (pw.instancesOk.symm.trans instancesOk)
  obtain ⟨names, published, generic⟩ := Driver.declareFns_decls pw.declared
  refine
    ⟨pw.parts, pw.partsOk, pw.facts, instancesOk, separable, pw.object, pw.cImports,
      unitFacts.defines, names, published, generic, fun index src found concrete => ?_⟩
  have allConcrete := CompileStep.separable_concrete separable (List.mem_of_getElem? found) concrete
  have stage := Driver.declareFns_stage allConcrete pw.declared
  obtain ⟨decl, atIndex, hFn⟩ := stage.atSrc found
  obtain ⟨fn, fnOk, declOk⟩ := hFn
  simp only [List.nil_append, List.append_assoc, sameInst] at declOk
  exact ⟨fn, decl, decl, fnOk, atIndex, declOk, DeclCovers.refl decl⟩

/-- The `DeclCovers` proof for an instance build's own declaration against its promised
declaration. -/
private theorem instanceBuild_declCovers {toolchain : Toolchain} {imports : List Decl}
    {owner : CompiledUnit} {request : Core.Instance}
    (build : Driver.InstanceBuild toolchain imports owner request)
    (rewritten :
      build.parts.rewritten.fns =
        [{ build.instFn with
            body := Inline.inlineExp (Inline.visible imports []) build.instFn.body }]) :
    DeclCovers build.own build.promised := by
  have fnFacts := Driver.compiledFn_facts build.compiledFn
  have coreIs :
    build.fn.core =
      { build.instFn with
        body := Inline.inlineExp (Inline.visible imports []) build.instFn.body } := by
    have found := fnFacts.core
    rw [rewritten] at found
    simp only [List.find?_cons, List.find?_nil] at found
    split at found
    · exact (Option.some.inj found).symm
    · cases found
  have sigIs : build.promised.sig = build.fn.core.sig := by
    rw [coreIs]
    exact build.sig.symm
  obtain ⟨ownName, ownSig, -⟩ := Driver.declare_name build.ownDeclared
  refine
    ⟨?_, sigIs.trans ownSig.symm, build.stackWithin, fun bounded _ =>
      ⟨build.knownWithin bounded, build.costWithin⟩, fun b found => ?_⟩
  · rw [ownName, coreIs]
    simp [Driver.InstanceBuild.instFn, Driver.instanceFn]
  · rw [Driver.instantiate_sizeCost build.instantiated] at found
    cases found

/-- An instance build unpacked from `Driver.compileInstance_ok` satisfies `StepFacts`. -/
private theorem stepFacts_of_instanceBuild {toolchain : Toolchain} {step : CompileStep}
    {owner : CompiledUnit} {request : Core.Instance}
    (build : Driver.InstanceBuild toolchain step.imports owner request)
    (hStep :
      step.module = Driver.instanceModule build.instFn ∧
        step.instances = [] ∧
        step.unit =
          { object := build.parts.object,
            interface := { name := build.promised.name, exports := [build.promised] },
            cImports := Driver.cImports build.parts.rewritten }) :
    StepFacts toolchain step build.parts := by
  obtain ⟨moduleIs, noInstances, unitEq⟩ := hStep
  obtain ⟨_, hInst⟩ := Core.Decl.instantiate_ok build.instantiated
  have concrete : build.instFn.params.isEmpty = true := by
    simp [Driver.InstanceBuild.instFn, Driver.instanceFn, Core.Fn.renameCalls, Core.Fn.inst]
  have partsFacts := Driver.compileUnitParts_facts build.compiled
  have rewritten := instanceModule_rewritten concrete partsFacts
  refine
    ⟨by
      rw [moduleIs]
      exact build.compiled, by
      rw [moduleIs]
      exact partsFacts, by
      rw [moduleIs, noInstances]
      rfl, by simp [moduleIs, CompileStep.separable, Driver.instanceModule, concrete], by
      simp [unitEq], by simp [unitEq], by
      rw [unitEq]
      exact build.defines, ?_, ?_, ?_, ?_⟩
  · rw [unitEq, moduleIs]
    simp [Driver.instanceModule, Driver.InstanceBuild.instFn, Driver.instanceFn]
  · intro decl member body found
    rw [unitEq] at member
    simp only [List.mem_singleton] at member
    subst member
    rw [hInst.2.2] at found
    cases found
  · intro index decl found _
    rw [unitEq] at found
    cases index with
    | zero =>
      rw [moduleIs]
      exact ⟨build.instFn, rfl, concrete⟩
    | succ index =>
      simp only [List.getElem?_cons_succ, List.getElem?_nil] at found
      cases found
  · intro index src found _
    rw [moduleIs] at found
    cases index with
    | succ
      index =>
      simp only [Driver.instanceModule, List.getElem?_cons_succ, List.getElem?_nil] at found
      cases found
    | zero =>
      simp only [Driver.instanceModule, List.getElem?_cons_zero, Option.some.injEq] at found
      subst found
      rw [unitEq]
      exact
        ⟨build.fn, build.own, build.promised, build.compiledFn, rfl, by
          simpa [CompileStep.known, noInstances] using build.ownDeclared,
          instanceBuild_declCovers build rewritten⟩

/-- What a compile gives, as `StepFacts` lists it, for a module and for an instance. A module's
unit is read back by `Driver.compileUnit_facts`, and its declarations by `Driver.declareFns_decls`
and `Driver.declareFns_stage`. An instance's is read back by `Driver.compileInstance_ok`: the module
of its one function declares it by the declaration its callers read, whose stack and cost the
compile checked against the code's. -/
public theorem CompileStep.Compiles.facts {toolchain : Toolchain} {units : List CompiledUnit}
    {step : CompileStep} (compiles : step.Compiles toolchain units) :
    ∃ parts, StepFacts toolchain step parts := by
  cases compiles with
  | module separable instancesOk compiled =>
    exact compiles_module_facts separable instancesOk compiled
  | inst owner request generic _ held _ moduleIs noInstances
    compiled =>
    obtain ⟨build, unitEq⟩ := Driver.compileInstance_ok compiled
    have sameGeneric : build.generic = generic := Option.some.inj (build.held.symm.trans held)
    have named : build.promised.name = request.symbol := by
      have hName := build.name
      simpa [Driver.InstanceBuild.instFn, Driver.instanceFn] using hName
    have moduleIs' : step.module = Driver.instanceModule build.instFn := by
      rw [moduleIs, Driver.InstanceBuild.instFn, sameGeneric, named]
    exact ⟨build.parts, stepFacts_of_instanceBuild build ⟨moduleIs', noInstances, unitEq⟩⟩

end Millipede.Link
