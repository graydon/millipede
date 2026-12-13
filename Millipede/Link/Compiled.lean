module

public import Millipede.Compile.Driver

/-!
# What the compile of a module checked

The theorems of this file read `Driver.compileUnit` and say what a compile that gives a unit has
checked of the module and what the unit holds. `compileUnit_facts` takes a successful compile
apart into its stages. `checkImports_callees` says that each function calls only functions before
it and declared imports, `recheckFns_mem` that each function after the Core passes passes the
checks `lower` assumes, `compileUnit_names` that the unit declares exactly the module's functions,
in order, and `compileUnit_cImports` that the unit lists every C function a function calls after
the Core passes. `compileUnit_defines` says that the object defines no global symbol the unit
does not declare.
-/

@[expose] public section

namespace Millipede.Driver

open Millipede.Core

/-! ## Calls -/

/-- The symbols of the calls `Lower.callSites` lists are the term's callees. The proof follows
the term, with the arms of a `match` by the same induction. -/
theorem callSites_callees (e : Exp) : (Lower.callSites e).map Prod.fst = e.callees := by
  induction e using Exp.rec (motive_1 := fun _ => True)
    (motive_3 := fun arms => (Lower.callSites.armSites arms).map Prod.fst = arms.callees) with
  | call callee _ _ => cases callee <;> simp [Lower.callSites, Exp.callees]
  | _ => simp_all [Lower.callSites, Lower.callSites.armSites, Exp.callees, ExpList.callees]

/-- A symbol a term calls at some signature is one of its callees. -/
theorem mem_callees_of_callSites {e : Exp} {sym : String} {sig : Sig}
    (member : (sym, sig) ∈ Lower.callSites e) : sym ∈ e.callees := by
  rw [← callSites_callees]
  exact List.mem_map.mpr ⟨(sym, sig), member, rfl⟩

/-! ## The checks -/

/-- A function that passes the checks after the Core passes passes the type checker with the
signatures of its own calls, and the borrow checker. -/
theorem recheckFn_ok {toolchain : Toolchain} {fn : Fn}
    (checked : recheckFn toolchain fn = .ok ()) :
    (Check.fn toolchain.width (Lower.callSites fn.body) fn = .ok () ∧
      Borrow.fn toolchain.width fn = .ok ()) ∧
      ∀ number sig, (number, sig) ∈ Lower.syscallSites fn.body →
        toolchain.syscallAgrees number sig = true := by
  unfold recheckFn at checked
  split at checked
  · rename_i checkOk borrowOk
    split at checked
    · cases checked
    · rename_i none
      refine ⟨⟨checkOk, borrowOk⟩, fun number sig member => ?_⟩
      have := List.find?_eq_none.mp none (number, sig) member
      simpa using this
  · cases checked
  · cases checked

/-- Each function of a list that passes the checks after the Core passes passes them. -/
theorem recheckFns_mem {toolchain : Toolchain} :
    ∀ {fns : List Fn}, recheckFns toolchain fns = .ok () →
      ∀ fn ∈ fns, recheckFn toolchain fn = .ok ()
  | [], _, _, member => by cases member
  | fn :: rest, checked, other, member => by
    simp only [recheckFns] at checked
    split at checked
    · cases checked
    · rename_i ok
      rcases List.mem_cons.mp member with rfl | inRest
      · exact ok
      · exact recheckFns_mem checked other inRest

/-- **Linux's model of a system call agrees with Core's** at every signature its check accepts. A
call of `read` or `write` at three argument words passes its one slice as the second and third
word, which are the buffer's address and length in the model, and every other call passes no
slice, which the model gives no buffer. -/
theorem linuxAgrees_sound {width : Width} {number : Nat} {sig : Sig}
    (agrees : SyscallSpec.linuxAgrees width number sig = true) :
    Lower.SyscallAgrees width SyscallSpec.linux number sig := by
  intro conv convOk words length
  change (SyscallSpec.linux.buffers number words).inputs.map (fun b => (b.addrArg, b.len)) =
      ((Lower.sliceSlots 0 sig.params conv.params).filter (!·.2)).map (fun (k, _) => (k, words.getD (k + 1) 0)) ∧
    (SyscallSpec.linux.buffers number words).output.toList.map (fun b => (b.addrArg, b.len)) =
      ((Lower.sliceSlots 0 sig.params conv.params).filter (·.2)).map (fun (k, _) => (k, words.getD (k + 1) 0)) ∧
    (SyscallSpec.linux.buffers number words).outputs = []
  simp only [SyscallSpec.linuxAgrees, convOk] at agrees
  split at agrees
  · rename_i small
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at small agrees
    rw [agrees]
    obtain ⟨number01, three⟩ := small
    rw [three] at length
    match words, length with
    | [a, b, c], _ =>
      rcases number01 with rfl | rfl <;> simp [SyscallSpec.linux]
  · rename_i notSmall
    rw [List.isEmpty_iff] at agrees
    rw [agrees]
    simp only [List.filter_nil, List.map_nil]
    have plain : SyscallSpec.linux.buffers number words = { inputs := [], output := none } := by
      rcases words with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;>
        rcases number with _ | _ | n <;> simp_all [SyscallSpec.linux]
    rw [plain]
    simp

/-- A function whose calls pass `checkFnCalls` calls only symbols its scope defines. -/
theorem checkFnCalls_defines {scope : CallScope} {fn : Fn} (checked : checkFnCalls scope fn = .ok ())
    {sym : String} (member : sym ∈ fn.body.callees) : scope.defines sym = true := by
  unfold checkFnCalls at checked
  split at checked
  · cases checked
  · rename_i none
    have := List.filter_eq_nil_iff.mp none sym member
    simpa using this

/-- The functions of a list of functions none of which is generic, whose calls pass
`checkFnsCalls`, each pass `checkFnCalls` against the functions before them. -/
theorem checkFnsCalls_at :
    ∀ {scope : CallScope} {fns : List Fn}, (∀ fn ∈ fns, fn.params.isEmpty = true) →
      checkFnsCalls scope fns = .ok () →
      ∀ (index : Nat) (fn : Fn), fns[index]? = some fn →
        checkFnCalls { scope with earlier := scope.earlier ++ fns.take index } fn = .ok ()
  | _, [], _, _, _, _, found => by cases found
  | scope, fn :: rest, concrete, checked, index, other, found => by
    simp only [checkFnsCalls] at checked
    split at checked
    · cases checked
    · rename_i ok
      have after : scope.after fn = { scope with earlier := scope.earlier ++ [fn] } := by
        simp [CallScope.after, concrete fn List.mem_cons_self]
      rw [after] at checked
      cases index with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at found
        subst found
        simpa using ok
      | succ index =>
        simp only [List.getElem?_cons_succ] at found
        have later := checkFnsCalls_at (fun g member => concrete g (List.mem_cons_of_mem _ member))
          checked index other found
        simpa [List.take_succ_cons, List.append_assoc] using later

/-- **A concrete module's functions call only functions before them and declared imports.** When
`checkImports` accepts a module with no generic function and no instance, each symbol a
function's body calls is the symbol of a function of the module before it or of a declaration
the module is compiled with. -/
theorem checkImports_callees {imports : List Decl} {module : Module}
    (concrete : Driver.concrete module = true)
    (checked : checkImports imports module = .ok ()) (index : Nat) (fn : Fn)
    (found : module.fns[index]? = some fn) :
    ∀ sym ∈ fn.body.callees,
      sym ∈ (module.fns.take index).map (·.name) ∨ ∃ decl ∈ imports, decl.name = sym := by
  intro sym member
  simp only [Driver.concrete, Bool.and_eq_true, List.all_eq_true] at concrete
  unfold checkImports at checked
  -- a concrete module calls no instance, so no instance with placeholders is in scope
  simp only [List.isEmpty_iff.mp concrete.1, List.filter_nil, List.filterMap_nil] at checked
  split at checked
  · cases checked
  · cases checked
  · have defines := checkFnCalls_defines (checkFnsCalls_at concrete.2 checked index fn found) member
    simp only [CallScope.defines, List.nil_append, Bool.or_eq_true, List.any_eq_true,
      beq_iff_eq, List.not_mem_nil, false_and, exists_false, or_false] at defines
    rcases defines with ⟨earlier, member, named⟩ | ⟨decl, member, named⟩
    · exact Or.inl (List.mem_map.mpr ⟨earlier, member, named⟩)
    · exact Or.inr ⟨decl, member, named⟩

/-! ## One module -/

/-- What a compile of a module up to its object checked: its imports and calls, against the
declarations of the instances it calls too, the bodies its imports publish, and the module after
the Core passes, which is the inliner's output from the module's functions that are not generic.
This is proof-only evidence. -/
structure PartsFacts (toolchain : Toolchain) (imports : List Decl) (module : Module)
    (parts : UnitParts toolchain) : Prop where
  /-- the imports and calls are checked -/
  importsOk : ∃ instances, importedInstances toolchain.width imports module.instances =
    .ok instances ∧ checkImports (imports ++ instances) module = .ok ()
  /-- the bodies the imports publish pass the checks -/
  published : recheckFns toolchain (imports.filterMap (·.inlineBody)) = .ok ()
  /-- the bodies the imports publish call only functions the imports declare -/
  publishedCalls : checkPublishedCalls imports = .ok ()
  /-- the module's concrete functions pass the type and borrow checks -/
  checked : Check.module toolchain.width (concreteModule imports module) = .ok () ∧
    Borrow.module toolchain.width (concreteModule imports module) = .ok ()
  /-- the Core passes are the inliner -/
  rewritten : parts.rewritten = Inline.module imports (concreteModule imports module)
  /-- each call of the module after the Core passes is of a function before it, an instance of
  the module or a declaration, at its signature -/
  recheckedCalls : ∀ instances, importedInstances toolchain.width imports module.instances =
    .ok instances → checkFnsCalls
      ⟨imports ++ instances, parts.rewritten, [], ownInstances imports module⟩
      parts.rewritten.fns = .ok ()
  /-- the module after the Core passes passes the checks -/
  rechecked : recheckFns toolchain parts.rewritten.fns = .ok ()
  /-- `lower` gives a Flat module whose data blocks align in their frames, which the backend
  allocates -/
  lowered : ∃ flatModule, Lower.lower toolchain.width parts.rewritten = .ok flatModule ∧
    checkDataAlign flatModule = .ok () ∧
    toolchain.allocate (linearize flatModule) = .ok parts.allocated
  /-- the object is emitted from the allocated module -/
  emitted : toolchain.emit parts.allocated = .ok parts.object

/-- A stage that gives a value gives it without the stage's name. -/
theorem stage_ok {α : Type} {name : String} {result : Except String α} {value : α}
    (ok : stage name result = .ok value) : result = .ok value := by
  unfold stage at ok
  split at ok <;> simp_all

/-- The compile of a Flat module allocates its linearized form and emits the allocated module. -/
theorem compileFlatParts_allocate {toolchain : Toolchain} {flatModule : Flat.Module}
    {allocated : Lin.Module (Lin.Loc toolchain.Reg)} {object : Obj.Object}
    (compiled : compileFlatParts toolchain flatModule = .ok (allocated, object)) :
    toolchain.allocate (linearize flatModule) = .ok allocated ∧
      toolchain.emit allocated = .ok object := by
  simp only [compileFlatParts, bind, Except.bind] at compiled
  split at compiled; · cases compiled
  rename_i ok
  split at compiled; · cases compiled
  rename_i emitted
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at compiled
  obtain ⟨rfl, rfl⟩ := compiled
  exact ⟨stage_ok ok, stage_ok emitted⟩

/-- What a compile of a module up to its object checked, as `PartsFacts` lists it. -/
theorem compileUnitParts_facts {toolchain : Toolchain} {imports : List Decl} {module : Module}
    {parts : UnitParts toolchain} (compiled : compileUnitParts toolchain imports module = .ok parts) :
    PartsFacts toolchain imports module parts := by
  unfold compileUnitParts at compiled
  simp only [bind, Except.bind] at compiled
  split at compiled; · cases compiled
  rename_i instances instancesOk
  split at compiled; · cases compiled
  rename_i importsOk
  split at compiled; · cases compiled
  rename_i publishedOk
  split at compiled; · cases compiled
  rename_i publishedCallsOk
  split at compiled; · cases compiled
  rename_i checked checkedOk
  split at compiled; · cases compiled
  split at compiled; · cases compiled
  rename_i rewritten rewrittenOk
  split at compiled; · cases compiled
  rename_i recheckedOk
  split at compiled; · cases compiled
  rename_i flatModule loweredOk
  split at compiled; · cases compiled
  rename_i alignedOk
  split at compiled; · cases compiled
  rename_i flatParts flatOk
  simp only [pure, Except.pure, Except.ok.injEq] at compiled
  subst compiled

  have checks := stage_ok checkedOk
  unfold checkModule at checks
  simp only [bind, Except.bind] at checks
  split at checks; · cases checks
  rename_i typesOk
  split at checks; · cases checks
  rename_i borrowsOk
  simp only [pure, Except.pure, Except.ok.injEq] at checks
  subst checks
  have rewrittenIs : rewritten = Inline.module imports (concreteModule imports module) := by
    have := stage_ok rewrittenOk
    simpa [corePasses] using this.symm
  subst rewrittenIs
  have recheck := stage_ok recheckedOk
  unfold recheckModule at recheck
  split at recheck
  · cases recheck
  · rename_i callsOk
    exact { importsOk := ⟨instances, stage_ok instancesOk, stage_ok importsOk⟩,
            published := stage_ok publishedOk, publishedCalls := stage_ok publishedCallsOk,
            checked := ⟨typesOk, borrowsOk⟩, rewritten := rfl,
            recheckedCalls := fun instances' instancesOk' => by
              rw [stage_ok instancesOk] at instancesOk'
              cases instancesOk'
              exact callsOk,
            rechecked := recheck,
            lowered := ⟨flatModule, stage_ok loweredOk, stage_ok alignedOk,
              (compileFlatParts_allocate flatOk).1⟩
            emitted := (compileFlatParts_allocate flatOk).2 }

/-- A concrete module calls no instance, so it imports none. -/
theorem importedInstances_concrete {width : Width} {imports : List Decl} {module : Module}
    (concrete : Driver.concrete module = true) :
    importedInstances width imports module.instances = .ok [] := by
  simp only [Driver.concrete, Bool.and_eq_true, List.isEmpty_iff] at concrete
  rw [concrete.1]
  rfl

/-- What a compile of a module that gives a unit checked and gives. This is proof-only
evidence. -/
structure UnitFacts (toolchain : Toolchain) (imports : List Decl) (module : Module)
    (unit : CompiledUnit) : Prop where
  /-- the compile up to the object -/
  parts : ∃ parts : UnitParts toolchain, compileUnitParts toolchain imports module = .ok parts ∧
    PartsFacts toolchain imports module parts ∧ unit.object = parts.object ∧
    unit.cImports = cImports parts.rewritten ∧
    ∃ instances, importedInstances toolchain.width imports module.instances = .ok instances ∧
      declareFns toolchain { parts, imports, module } { exports := [], instances }
        module.fns = .ok unit.interface.exports
  /-- the object defines no global symbol the unit does not declare -/
  defines : checkDefines unit.object unit.interface.exports = .ok ()

/-- What a compile of a module that gives a unit checked, as `UnitFacts` lists it. -/
theorem compileUnit_facts {toolchain : Toolchain} {imports : List Decl} {module : Module}
    {unit : CompiledUnit} (compiled : compileUnit toolchain imports module = .ok unit) :
    UnitFacts toolchain imports module unit := by
  unfold compileUnit at compiled
  simp only [bind, Except.bind] at compiled
  split at compiled; · cases compiled
  rename_i parts partsOk
  split at compiled; · cases compiled
  rename_i instances instancesOk
  split at compiled; · cases compiled
  rename_i exports exportsOk
  split at compiled; · cases compiled
  rename_i definesOk
  simp only [pure, Except.pure, Except.ok.injEq] at compiled
  subst compiled
  exact { parts := ⟨parts, partsOk, compileUnitParts_facts partsOk, rfl, rfl, instances,
            instancesOk, exportsOk⟩,
          defines := definesOk }

/-- `declare` gives a declaration of the function's name and signature. -/
theorem declare_name {toolchain : Toolchain} {known : List Decl} {fn : CompiledFn toolchain}
    {decl : Decl} (declared : declare toolchain known fn = .ok decl) :
    decl.name = fn.core.name ∧ decl.sig = fn.core.sig ∧
      decl.inlineBody = if fn.published.inline then some fn.published else none := by
  unfold declare at declared
  simp only [bind, Except.bind, pure, Except.pure] at declared
  split at declared <;> cases declared
  exact ⟨rfl, rfl, rfl⟩

/-- What `compiledFn` gives one function: its definition, its term after the Core passes and its
allocated code, found by its name among the module's, the cost model of the term, and the checks
that the code calls only what the term calls and is no longer than the model allows. This is
proof-only evidence. -/
structure CompiledFnFacts (toolchain : Toolchain) (parts : UnitParts toolchain) (src : Fn)
    (fn : CompiledFn toolchain) : Prop where
  /-- it is of the function -/
  published : fn.published = src
  /-- its term is the module's of the function's name -/
  core : parts.rewritten.fns.find? (·.name == src.name) = some fn.core
  /-- its code is the module's of the function's name -/
  allocated : parts.allocated.fns.find? (·.name = src.name) = some fn.allocated
  /-- its cost model is the term's -/
  model : fn.model = fnCostModel toolchain fn.core
  /-- its code calls only what its term calls -/
  calls : checkCodeCalls toolchain fn.core fn.allocated.code = .ok ()
  /-- its code is no longer than its cost model allows -/
  codeLength : checkCodeLength toolchain fn.model fn.core fn.allocated = .ok ()

/-- What `compiledFn` gives, as `CompiledFnFacts` lists it. -/
theorem compiledFn_facts {toolchain : Toolchain} {parts : UnitParts toolchain} {published : Fn}
    {fn : CompiledFn toolchain} (compiled : compiledFn toolchain parts published = .ok fn) :
    CompiledFnFacts toolchain parts published fn := by
  unfold compiledFn at compiled
  simp only [bind, Except.bind] at compiled
  repeat' split at compiled
  all_goals simp_all [throw, throwThe, MonadExceptOf.throw, pure, Except.pure]
  subst compiled
  exact ⟨rfl, ‹_›, ‹_›, rfl, stage_ok ‹_›, stage_ok ‹_›⟩

/-- The compiled form of a function is of that function, and its Core term is one of the module
after the Core passes, of the function's name. -/
theorem compiledFn_core {toolchain : Toolchain} {parts : UnitParts toolchain} {published : Fn}
    {fn : CompiledFn toolchain} (compiled : compiledFn toolchain parts published = .ok fn) :
    fn.published = published ∧ fn.core.name = published.name ∧ fn.core ∈ parts.rewritten.fns :=
  have facts := compiledFn_facts compiled
  ⟨facts.published, by simpa using List.find?_some facts.core,
    List.mem_of_find?_eq_some facts.core⟩

/-- The declarations `declareFns` gives functions none of which is generic have their names, in
order, and each body one publishes is one of the functions. -/
theorem declareFns_names {toolchain : Toolchain} {scope : DeclScope toolchain} :
    ∀ {known : KnownDecls} {fns : List Fn} {decls : List Decl},
      (∀ fn ∈ fns, fn.params.isEmpty = true) →
      declareFns toolchain scope known fns = .ok decls →
      decls.map (·.name) = fns.map (·.name) ∧
        ∀ decl ∈ decls, ∀ body, decl.inlineBody = some body → body ∈ fns
  | _, [], _, _, declared => by
    simp only [declareFns, Except.ok.injEq] at declared
    subst declared
    simp
  | known, published :: rest, decls, concrete, declared => by
    simp only [declareFns, concrete published List.mem_cons_self, ↓reduceIte, bind,
      Except.bind] at declared
    split at declared; · cases declared
    rename_i fn fnOk
    split at declared; · cases declared
    rename_i decl declOk
    split at declared; · cases declared
    rename_i later laterOk
    simp only [pure, Except.pure, Except.ok.injEq] at declared
    subst declared
    obtain ⟨named, -, body⟩ := declare_name (stage_ok declOk)
    obtain ⟨samePublished, coreName, -⟩ := compiledFn_core fnOk
    obtain ⟨laterNamed, laterBodies⟩ :=
      declareFns_names (fun g member => concrete g (List.mem_cons_of_mem _ member)) laterOk
    refine ⟨by simp [named, coreName, laterNamed], fun other member published' found => ?_⟩
    rcases List.mem_cons.mp member with rfl | inLater
    · rw [body] at found
      split at found
      · cases found
        rw [samePublished]
        exact List.mem_cons_self
      · cases found
    · exact List.mem_cons_of_mem _ (laterBodies other inLater published' found)

/-- **A concrete module's unit declares exactly its functions**, in order. -/
theorem compileUnit_names {toolchain : Toolchain} {imports : List Decl} {module : Module}
    {unit : CompiledUnit} (concrete : Driver.concrete module = true)
    (compiled : compileUnit toolchain imports module = .ok unit) :
    unit.interface.exports.map (·.name) = module.fns.map (·.name) := by
  obtain ⟨parts, _, _, _, _, instances, -, declared⟩ := (compileUnit_facts compiled).parts
  simp only [Driver.concrete, Bool.and_eq_true, List.all_eq_true] at concrete
  exact (declareFns_names concrete.2 declared).1

/-- Each body a concrete module's unit publishes is a function of the module. -/
theorem compileUnit_published {toolchain : Toolchain} {imports : List Decl} {module : Module}
    {unit : CompiledUnit} (concrete : Driver.concrete module = true)
    (compiled : compileUnit toolchain imports module = .ok unit) :
    ∀ decl ∈ unit.interface.exports, ∀ body, decl.inlineBody = some body → body ∈ module.fns := by
  obtain ⟨parts, _, _, _, _, instances, -, declared⟩ := (compileUnit_facts compiled).parts
  simp only [Driver.concrete, Bool.and_eq_true, List.all_eq_true] at concrete
  exact (declareFns_names concrete.2 declared).2

/-- A unit that lists no C function has functions that, after the Core passes, call none. -/
theorem compileUnit_cImports {toolchain : Toolchain} {imports : List Decl} {module : Module}
    {unit : CompiledUnit} {parts : UnitParts toolchain}
    (compiled : compileUnit toolchain imports module = .ok unit)
    (partsOk : compileUnitParts toolchain imports module = .ok parts) (none : unit.cImports = []) :
    ∀ fn ∈ parts.rewritten.fns, Lower.externSites fn.body = [] := by
  obtain ⟨parts', partsOk', -, -, listed, -⟩ := (compileUnit_facts compiled).parts
  rw [partsOk] at partsOk'
  cases partsOk'
  intro fn member
  rw [none, cImports] at listed
  have := List.flatMap_eq_nil_iff.mp listed.symm fn member
  simpa using this

/-- A C function a function of a unit calls, after the Core passes, is one the unit lists. -/
theorem compileUnit_externs {toolchain : Toolchain} {imports : List Decl} {module : Module}
    {unit : CompiledUnit} {parts : UnitParts toolchain}
    (compiled : compileUnit toolchain imports module = .ok unit)
    (partsOk : compileUnitParts toolchain imports module = .ok parts) {fn : Fn}
    (member : fn ∈ parts.rewritten.fns) {sym : String}
    (extern : sym ∈ (Lower.externSites fn.body).map (·.1)) : sym ∈ unit.cImports := by
  obtain ⟨parts', partsOk', -, -, listed, -⟩ := (compileUnit_facts compiled).parts
  rw [partsOk] at partsOk'
  cases partsOk'
  rw [listed, cImports]
  exact List.mem_flatMap.mpr ⟨fn, member, extern⟩

/-- The object of a unit defines, as global symbols, only the functions the unit declares. -/
theorem compileUnit_defines {toolchain : Toolchain} {imports : List Decl} {module : Module}
    {unit : CompiledUnit} (compiled : compileUnit toolchain imports module = .ok unit) :
    ∀ sym ∈ unit.object.definedGlobals, ∃ decl ∈ unit.interface.exports, decl.name = sym := by
  intro sym member
  have defines := (compileUnit_facts compiled).defines
  unfold checkDefines at defines
  split at defines
  · rename_i none
    have := List.filter_eq_nil_iff.mp none sym member
    simpa using this
  · cases defines

end Millipede.Driver
