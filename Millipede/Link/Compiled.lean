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
theorem recheckFn_ok {width : Width} {fn : Fn} (checked : recheckFn width fn = .ok ()) :
    Check.fn width (Lower.callSites fn.body) fn = .ok () ∧ Borrow.fn width fn = .ok () := by
  unfold recheckFn at checked
  split at checked <;> simp_all

/-- Each function of a list that passes the checks after the Core passes passes them. -/
theorem recheckFns_mem {width : Width} :
    ∀ {fns : List Fn}, recheckFns width fns = .ok () → ∀ fn ∈ fns, recheckFn width fn = .ok ()
  | [], _, _, member => by cases member
  | fn :: rest, checked, other, member => by
    simp only [recheckFns] at checked
    split at checked
    · cases checked
    · rename_i ok
      rcases List.mem_cons.mp member with rfl | inRest
      · exact ok
      · exact recheckFns_mem checked other inRest

/-- A function whose calls pass `checkFnCalls` calls only symbols its scope defines. -/
theorem checkFnCalls_defines {scope : CallScope} {fn : Fn} (checked : checkFnCalls scope fn = .ok ())
    {sym : String} (member : sym ∈ fn.body.callees) : scope.defines sym = true := by
  unfold checkFnCalls at checked
  split at checked
  · cases checked
  · rename_i none
    have := List.filter_eq_nil_iff.mp none sym member
    simpa using this

/-- The functions of a list whose calls pass `checkFnsCalls` each pass `checkFnCalls` against the
functions before them. -/
theorem checkFnsCalls_at :
    ∀ {scope : CallScope} {fns : List Fn}, checkFnsCalls scope fns = .ok () →
      ∀ (index : Nat) (fn : Fn), fns[index]? = some fn →
        checkFnCalls { scope with earlier := scope.earlier ++ fns.take index } fn = .ok ()
  | _, [], _, _, _, found => by cases found
  | scope, fn :: rest, checked, index, other, found => by
    simp only [checkFnsCalls] at checked
    split at checked
    · cases checked
    · rename_i ok
      cases index with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at found
        subst found
        simpa using ok
      | succ index =>
        simp only [List.getElem?_cons_succ] at found
        have later := checkFnsCalls_at checked index other found
        simpa [List.take_succ_cons, List.append_assoc] using later

/-- **A module's functions call only functions before them and declared imports.** When
`checkImports` accepts a module, each symbol a function's body calls is the symbol of a function
of the module before it or of a declaration the module is compiled with. -/
theorem checkImports_callees {imports : List Decl} {module : Module}
    (checked : checkImports imports module = .ok ()) (index : Nat) (fn : Fn)
    (found : module.fns[index]? = some fn) :
    ∀ sym ∈ fn.body.callees,
      sym ∈ (module.fns.take index).map (·.name) ∨ ∃ decl ∈ imports, decl.name = sym := by
  intro sym member
  unfold checkImports at checked
  split at checked
  · cases checked
  · have defines := checkFnCalls_defines (checkFnsCalls_at checked index fn found) member
    simp only [CallScope.defines, List.nil_append, Bool.or_eq_true, List.any_eq_true,
      beq_iff_eq] at defines
    rcases defines with ⟨earlier, member, named⟩ | ⟨decl, member, named⟩
    · exact Or.inl (List.mem_map.mpr ⟨earlier, member, named⟩)
    · exact Or.inr ⟨decl, member, named⟩

/-! ## One module -/

/-- What a compile of a module up to its object checked: its imports and calls, the bodies its
imports publish, the module as written, and the module after the Core passes, which is the
inliner's output. This is proof-only evidence. -/
structure PartsFacts (toolchain : Toolchain) (imports : List Decl) (module : Module)
    (parts : UnitParts toolchain) : Prop where
  /-- the imports and calls are checked -/
  importsOk : checkImports imports module = .ok ()
  /-- the bodies the imports publish pass the checks -/
  published : recheckFns toolchain.width (imports.filterMap (·.inlineBody)) = .ok ()
  /-- the module as written passes the checks -/
  checked : checkModule toolchain.width module = .ok module
  /-- the Core passes are the inliner -/
  rewritten : parts.rewritten = Inline.module imports module
  /-- the calls of the module after the Core passes are checked -/
  recalled : checkFnsCalls { imports, earlier := [] } parts.rewritten.fns = .ok ()
  /-- the module after the Core passes passes the checks -/
  rechecked : recheckFns toolchain.width parts.rewritten.fns = .ok ()

/-- A stage that gives a value gives it without the stage's name. -/
theorem stage_ok {α : Type} {name : String} {result : Except String α} {value : α}
    (ok : stage name result = .ok value) : result = .ok value := by
  unfold stage at ok
  split at ok <;> simp_all

/-- What a compile of a module up to its object checked, as `PartsFacts` lists it. -/
theorem compileUnitParts_facts {toolchain : Toolchain} {imports : List Decl} {module : Module}
    {parts : UnitParts toolchain} (compiled : compileUnitParts toolchain imports module = .ok parts) :
    PartsFacts toolchain imports module parts := by
  unfold compileUnitParts at compiled
  simp only [bind, Except.bind] at compiled
  split at compiled; · cases compiled
  rename_i importsOk
  split at compiled; · cases compiled
  rename_i publishedOk
  split at compiled; · cases compiled
  rename_i checked checkedOk
  split at compiled; · cases compiled
  rename_i rewritten rewrittenOk
  split at compiled; · cases compiled
  rename_i recheckedOk
  split at compiled; · cases compiled
  split at compiled; · cases compiled
  simp only [pure, Except.pure, Except.ok.injEq] at compiled
  subst compiled
  have checkedIs : checked = module := by
    have := stage_ok checkedOk
    unfold checkModule at this
    simp only [bind, Except.bind] at this
    repeat' split at this
    all_goals simp_all [pure, Except.pure]
  subst checkedIs
  have rewrittenIs : rewritten = Inline.module imports checked := by
    have := stage_ok rewrittenOk
    simpa [corePasses] using this.symm
  subst rewrittenIs
  have recheck := stage_ok recheckedOk
  unfold recheckModule at recheck
  split at recheck
  · cases recheck
  · rename_i recalled
    exact { importsOk := stage_ok importsOk, published := stage_ok publishedOk,
            checked := stage_ok checkedOk, rewritten := rfl, recalled, rechecked := recheck }

/-- The inliner keeps each function's name and signature. -/
theorem inline_names (imports : List Decl) (module : Module) :
    (Inline.module imports module).fns.map (fun fn => (fn.name, fn.sig)) =
      module.fns.map fun fn => (fn.name, fn.sig) := by
  apply List.ext_getElem <;> simp [Inline.module]

/-- What a compile of a module that gives a unit checked and gives. This is proof-only
evidence. -/
structure UnitFacts (toolchain : Toolchain) (imports : List Decl) (module : Module)
    (unit : CompiledUnit) : Prop where
  /-- the compile up to the object -/
  parts : ∃ parts : UnitParts toolchain, compileUnitParts toolchain imports module = .ok parts ∧
    PartsFacts toolchain imports module parts ∧ unit.object = parts.object ∧
    unit.cImports = cImports parts.rewritten ∧
    declareFns toolchain parts imports [] (module.fns.zip parts.rewritten.fns) =
      .ok unit.interface.exports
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
  rename_i exports exportsOk
  split at compiled; · cases compiled
  rename_i definesOk
  simp only [pure, Except.pure, Except.ok.injEq] at compiled
  subst compiled
  exact { parts := ⟨parts, partsOk, compileUnitParts_facts partsOk, rfl, rfl, exportsOk⟩,
          defines := definesOk }

/-- `declare` gives a declaration of the function's name and signature. -/
theorem declare_name {toolchain : Toolchain} {known : List Decl} {fn : FnCode toolchain}
    {decl : Decl} (declared : declare toolchain known fn = .ok decl) :
    decl.name = fn.core.name ∧ decl.sig = fn.core.sig ∧
      decl.inlineBody = if fn.published.inline then some fn.published else none := by
  unfold declare at declared
  simp only [bind, Except.bind] at declared
  split at declared
  · cases declared
  · simp only [pure, Except.pure, Except.ok.injEq] at declared
    subst declared
    exact ⟨rfl, rfl, rfl⟩

/-- The declarations `declareFns` gives have the names of the functions after the Core passes,
in order, and each body one publishes is a function as its module defines it. -/
theorem declareFns_names {toolchain : Toolchain} {parts : UnitParts toolchain}
    {imports : List Decl} :
    ∀ {own : List Decl} {pairs : List (Fn × Fn)} {decls : List Decl},
      declareFns toolchain parts imports own pairs = .ok decls →
      decls.map (·.name) = pairs.map (·.2.name) ∧
        ∀ decl ∈ decls, ∀ body, decl.inlineBody = some body → ∃ pair ∈ pairs, pair.1 = body
  | _, [], _, declared => by
    simp only [declareFns, Except.ok.injEq] at declared
    subst declared
    simp
  | own, (published, core) :: rest, decls, declared => by
    simp only [declareFns, bind, Except.bind] at declared
    cases found : parts.allocated.fns.find? (·.name = core.name) with
    | none => simp [found, throw, throwThe, MonadExceptOf.throw] at declared
    | some allocated =>
    simp only [found] at declared
    split at declared; · cases declared
    split at declared; · cases declared
    rename_i decl declOk
    split at declared; · cases declared
    rename_i later laterOk
    simp only [pure, Except.pure, Except.ok.injEq] at declared
    subst declared
    obtain ⟨named, -, body⟩ := declare_name (stage_ok declOk)
    obtain ⟨laterNamed, laterBodies⟩ := declareFns_names laterOk
    refine ⟨by simp [named, laterNamed], fun other member published' found => ?_⟩
    rcases List.mem_cons.mp member with rfl | inLater
    · rw [body] at found
      split at found
      · cases found
        exact ⟨(published, core), List.mem_cons_self, rfl⟩
      · cases found
    · obtain ⟨pair, pairMember, same⟩ := laterBodies other inLater published' found
      exact ⟨pair, List.mem_cons_of_mem _ pairMember, same⟩


/-- **A unit declares exactly its module's functions**, in order: the declarations of a unit
that a compile gives have the names of the module's functions. -/
theorem compileUnit_names {toolchain : Toolchain} {imports : List Decl} {module : Module}
    {unit : CompiledUnit} (compiled : compileUnit toolchain imports module = .ok unit) :
    unit.interface.exports.map (·.name) = module.fns.map (·.name) := by
  obtain ⟨parts, -, facts, -, -, declared⟩ := (compileUnit_facts compiled).parts
  have names : (Inline.module imports module).fns.map (·.name) = module.fns.map (·.name) := by
    have := congrArg (List.map Prod.fst) (inline_names imports module)
    simpa [List.map_map, Function.comp_def] using this
  have sameLength : (Inline.module imports module).fns.length ≤ module.fns.length := by
    have := congrArg List.length names
    simp only [List.length_map] at this
    omega
  rw [(declareFns_names declared).1, facts.rewritten, ← names]
  have snd := congrArg (List.map (·.name)) (List.map_snd_zip (l₁ := module.fns) sameLength)
  simpa [List.map_map, Function.comp_def] using snd

/-- Each body a unit's declaration publishes is a function of its module. -/
theorem compileUnit_published {toolchain : Toolchain} {imports : List Decl} {module : Module}
    {unit : CompiledUnit} (compiled : compileUnit toolchain imports module = .ok unit) :
    ∀ decl ∈ unit.interface.exports, ∀ body, decl.inlineBody = some body → body ∈ module.fns := by
  intro decl member body found
  obtain ⟨parts, -, -, -, -, declared⟩ := (compileUnit_facts compiled).parts
  obtain ⟨pair, pairMember, same⟩ := (declareFns_names declared).2 decl member body found
  exact same ▸ (List.of_mem_zip pairMember).1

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
