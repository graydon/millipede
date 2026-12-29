module

public import Millipede.Compile.Driver

/-!
# What the compile of a module checked

The theorems of this file read `Driver.compileUnit` and say what a compile that gives a unit has
checked of the module and what the unit holds. `compileUnit_facts` takes a successful compile
apart into its stages. `checkImports_callees` says that each function calls only functions before
it and declared imports that are not generic, `recheckFns_mem` that each function after the Core
passes passes the checks `lower` assumes, and `cImports_externs` that the unit lists every C
function a function calls after the Core passes. `checkDefines_mem` says that an object the compile checked defines no global
symbol the unit does not declare.
-/

namespace Millipede.Driver

open Millipede.Core

/-! ## Calls -/

/-- The symbols of the calls `Lower.callSites` lists are the term's callees. The proof follows
the term, with the arms of a `match` by the same induction. -/
public theorem callSites_callees (e : Exp) : (Lower.callSites e).map Prod.fst = e.callees := by
  induction e using
    Exp.rec (motive_1 := fun _ => True) (motive_3 := fun arms =>
      (Lower.callSites.armSites arms).map Prod.fst = arms.callees) with
  | call callee _ _ =>
    cases callee <;> simp only [Lower.callSites, Exp.callees, List.map_nil, List.map_cons]
  | _ =>
    simp only [Lower.callSites, Lower.callSites.armSites, Exp.callees, ExpList.callees,
      List.map_nil, List.map_append, *]

/-- A symbol a term calls at some signature is one of its callees. -/
public theorem mem_callees_of_callSites {e : Exp} {sym : String} {sig : Sig}
    (member : (sym, sig) ∈ Lower.callSites e) : sym ∈ e.callees := by
  rw [← callSites_callees e]
  exact List.mem_map_of_mem member

/-- A callee of a term is called at some signature. -/
public theorem exists_callSites_of_callees {e : Exp} {sym : String} (member : sym ∈ e.callees) :
    ∃ sig, (sym, sig) ∈ Lower.callSites e := by
  rw [← callSites_callees e] at member
  obtain ⟨pair, site, eqSym⟩ := List.mem_map.mp member
  rcases pair with ⟨sym', sig⟩
  subst eqSym
  exact ⟨sig, site⟩

/-! ## The checks -/

/-- A function that passes the checks after the Core passes passes the type checker with the
signatures of its own calls, and the borrow checker. -/
public theorem recheckFn_ok {toolchain : Toolchain} {fn : Fn}
    (checked : recheckFn toolchain fn = .ok ()) :
    (Check.fn toolchain.width (Lower.callSites fn.body) fn = .ok () ∧
        Borrow.fn toolchain.width fn = .ok ()) ∧
      ∀ number sig,
        (number, sig) ∈ Lower.syscallSites fn.body → toolchain.syscallAgrees number sig = true := by
  unfold recheckFn at checked
  split at checked <;> try cases checked
  split at checked
  · cases checked
  exact
    ⟨⟨‹_›, ‹_›⟩, fun n s m => by
      have h := List.find?_eq_none.mp ‹_› (n, s) m
      simpa using h⟩

/-- Each function of a list that passes the checks after the Core passes passes them. -/
public theorem recheckFns_mem {toolchain : Toolchain} :
    ∀ {fns : List Fn},
      recheckFns toolchain fns = .ok () → ∀ fn ∈ fns, recheckFn toolchain fn = .ok ()
  | [], _, _, member => nomatch member
  | fn :: _, checked, other, member => by
    simp only [recheckFns] at checked
    split at checked
    · cases checked
    rcases List.mem_cons.mp member with rfl | inRest
    · assumption
    · exact recheckFns_mem checked other inRest

/-- Each modelled system call writes at most one of its buffers. -/
theorem linuxBufferSlots_writes {number count : Nat} {slots : List (Nat × Bool)}
    (listed : linuxBufferSlots number = some (count, slots)) : (slots.filter (·.2)).length ≤ 1 := by
  unfold linuxBufferSlots at listed
  split at listed <;> cases listed <;> decide

/-- **Linux's model of a system call agrees with Core's** at every signature its check accepts. A
call that `linuxBufferSlots` lists, made with as many words as it takes, passes the slices the
table lists at the words the table names, which are the buffers of the model, and every other
call passes no slice, which the model gives no buffer. -/
public theorem linuxAgrees_sound {width : Width} {number : Nat} {sig : Sig}
    (agrees : SyscallSpec.linuxAgrees width number sig = true) :
    Lower.SyscallAgrees width SyscallSpec.linux number sig := by
  intro conv convOk words length
  simp only [SyscallSpec.linuxAgrees, convOk] at agrees
  generalize Lower.sliceSlots 0 sig.params conv.params = found at agrees ⊢
  suffices h :
    (found.filter (·.2)).length ≤ 1 ∧
      SyscallSpec.linux.buffers number words =
        { inputs := (found.filter (!·.2)).map (Buffer.ofSlot words ·.1),
          output := ((found.filter (·.2)).map (Buffer.ofSlot words ·.1)).head? }
    by
    rw [h.2]
    refine ⟨by simp [Function.comp_def, Buffer.ofSlot], ?_, rfl⟩
    cases hw : found.filter (·.2) with
    | nil => rfl
    | cons _ t => simp [List.length_eq_zero_iff.mp (by simpa [hw] using h.1), Buffer.ofSlot]
  cases listed : linuxBufferSlots number with
  | none =>
    rw [listed, List.isEmpty_iff] at agrees
    simp [SyscallSpec.linux, listed, agrees]
  | some entry =>
    by_cases same : conv.argWords = entry.1
    · simp only [listed, same, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at agrees
      subst agrees
      simp [SyscallSpec.linux, listed, length, same, linuxBufferSlots_writes listed]
    · simp only [listed, beq_iff_eq, same, ↓reduceIte, List.isEmpty_iff] at agrees
      simp [SyscallSpec.linux, listed, length, same, agrees]

/-- The functions of a list of functions none of which is generic, whose calls pass
`checkFnsCalls`, each pass `checkFnCalls` against the functions before them. -/
public theorem checkFnsCalls_at :
    ∀ {scope : CallScope} {fns : List Fn},
      (∀ fn ∈ fns, fn.params.isEmpty = true) →
        checkFnsCalls scope fns = .ok () →
        ∀ (index : Nat) (fn : Fn),
          fns[index]? = some fn →
            checkFnCalls { scope with earlier := scope.earlier ++ fns.take index } fn = .ok ()
  | _, [], _, _, _, _, found => nomatch found
  | scope, fn :: _, concrete, checked, index, other, found => by
    simp only [checkFnsCalls] at checked
    split at checked
    · cases checked
    rw [show scope.after fn = { scope with earlier := scope.earlier ++ [fn] } by
        simp [CallScope.after, concrete fn List.mem_cons_self]] at checked
    cases index with
    | zero =>
      cases found
      simpa using ‹checkFnCalls scope fn = .ok ()›
    | succ index =>
      simpa [List.take_succ_cons, List.append_assoc] using
        checkFnsCalls_at (fun g m => concrete g (List.mem_cons_of_mem _ m)) checked index other
          found

/-- A function's calls pass `checkFnCalls` only when their signatures pass `checkCallSigs`. -/
public theorem checkFnCalls_sigs {scope : CallScope} {fn : Fn}
    (checked : checkFnCalls scope fn = .ok ()) :
    checkCallSigs scope fn (Lower.callSites fn.body) = .ok () := by
  unfold checkFnCalls at checked
  split at checked <;>
    first
    | cases checked
    | exact checked

/-- A call target resolved against a non-generic imported declaration. This is proof-only
evidence. -/
public structure ImportedCallDecl (imports : List Decl) (sym : String) (sig : Sig) (decl : Decl) :
    Prop where
  /-- lookup in `imports` finds `decl` -/
  found : Decl.find? imports sym = some decl
  /-- the declaration matches `sig` -/
  sigEq : decl.sig = sig
  /-- the declaration is not generic -/
  plain : decl.generic = none

/-- Each call that passes `checkCallSigs` is made at the signature of a function or instance
before the function, or at the declaration's when the callee is none of those, which is not
generic. -/
public theorem checkCallSigs_mem {scope : CallScope} {fn : Fn} :
    ∀ {sites : List (String × Sig)},
      checkCallSigs scope fn sites = .ok () →
        ∀ sym sig,
          (sym, sig) ∈ sites →
            ((scope.earlier.map fun f => (f.name, f.sig)) ++ scope.instances).lookup sym =
                some sig ∨
              ∃ decl, ImportedCallDecl scope.imports sym sig decl
  | [], _, _, _, member => nomatch member
  | (sym', sig') :: rest, checked, sym, sig, member => by
    simp only [checkCallSigs] at checked
    split at checked
    · split at checked
      · cases checked
      rename_i own eq
      rcases List.mem_cons.mp member with ⟨rfl, rfl⟩ | inRest
      · simp only [Decidable.not_not] at eq
        rw [← eq]
        exact Or.inl ‹_›
      · exact checkCallSigs_mem checked sym sig inRest
    · split at checked <;> try cases checked
      split at checked <;> try cases checked
      split at checked <;> try cases checked
      rcases List.mem_cons.mp member with ⟨rfl, rfl⟩ | inRest
      · rename_i decl _ sigEq notGen
        simp only [Decidable.not_not, Bool.not_eq_true, Option.isSome_eq_false_iff,
          Option.isNone_iff_eq_none] at sigEq notGen
        exact Or.inr ⟨decl, ⟨‹_›, sigEq, notGen⟩⟩
      · exact checkCallSigs_mem checked sym sig inRest

/-- A function whose calls pass `checkFnCalls` calls only functions before it, instances in its
scope and declarations that are not generic. -/
public theorem checkFnCalls_callees {scope : CallScope} {fn : Fn}
    (checked : checkFnCalls scope fn = .ok ()) {sym : String} (member : sym ∈ fn.body.callees) :
    sym ∈ scope.earlier.map (·.name) ∨
      sym ∈ scope.instances.map (·.1) ∨
      ∃ decl ∈ scope.imports, decl.name = sym ∧ decl.generic = none := by
  rw [← callSites_callees fn.body] at member
  obtain ⟨pair, site, eqSym⟩ := List.mem_map.mp member
  rcases pair with ⟨sym', sig⟩
  subst eqSym
  rcases checkCallSigs_mem (checkFnCalls_sigs checked) sym' sig site with own | ⟨decl, declOk⟩
  · obtain ⟨pre, suf, splitEq⟩ := List.lookup_eq_some_iff.mp own
    have pairMem :
      (sym', sig) ∈ (scope.earlier.map fun f => (f.name, f.sig)) ++ scope.instances := by
      rw [splitEq.1]
      simp
    have symMem :
      sym' ∈ ((scope.earlier.map fun f => (f.name, f.sig)) ++ scope.instances).map Prod.fst :=
      List.mem_map_of_mem pairMem
    simp only [List.map_append, List.map_map, Function.comp_def, List.mem_append] at symMem
    exact symMem.imp_right Or.inl
  · exact
      Or.inr
        (Or.inr
          ⟨decl, List.mem_of_find?_eq_some declOk.found, by
            simpa using List.find?_some declOk.found, declOk.plain⟩)

/-- **The functions of a module of functions that are not generic call only functions before
them and declared imports.** When `checkImports` accepts a module none of whose functions is
generic and which calls instances only at closed arguments, each symbol a function's body calls is
the symbol of a function of the module before it or of a declaration the module is compiled with
that is not generic. -/
public theorem checkImports_callees {imports : List Decl} {module : Module}
    (concrete : module.fns.all (·.params.isEmpty) = true)
    (closed : module.instances.all (·.closed) = true)
    (checked : checkImports imports module = .ok ()) :
    ∀ (index : Nat) (fn : Fn),
      module.fns[index]? = some fn →
        ∀ sym ∈ fn.body.callees,
          sym ∈ (module.fns.take index).map (·.name) ∨
            ∃ decl ∈ imports, decl.name = sym ∧ decl.generic = none := by
  intro index fn found sym member
  have opened :
    (module.instances.filter fun r => !r.closed && !module.fns.any (·.name == r.generic)) = [] :=
    List.filter_eq_nil_iff.mpr fun r m => by simp [List.all_eq_true.mp closed r m]
  simp only [checkImports, opened, List.filterMap_nil] at checked
  split at checked <;> try cases checked
  rcases
    checkFnCalls_callees (checkFnsCalls_at (List.all_eq_true.mp concrete) checked index fn found)
      member with
    h | h | h
  · exact Or.inl (by simpa using h)
  · simp at h
  · exact Or.inr h

/-! ## One module -/

/-- What a compile of a module up to its object checked: its imports and calls, against the
declarations of the instances it calls too, the bodies its imports publish, and the module after
the Core passes, which is the inliner's output from the module's functions that are not generic.
This is proof-only evidence. -/
public structure PartsFacts (toolchain : Toolchain) (imports : List Decl) (module : Module)
    (parts : UnitParts toolchain) : Prop where
  /-- the imports and calls are checked -/
  importsOk :
    ∃ instances,
      importedInstances toolchain.width imports module.instances = .ok instances ∧
        checkImports (imports ++ instances) module = .ok ()
  /-- the bodies the imports publish pass the checks -/
  published : recheckFns toolchain (imports.filterMap (·.inlineBody)) = .ok ()
  /-- the bodies the imports publish call only functions the imports declare -/
  publishedCalls : checkPublishedCalls imports = .ok ()
  /-- the module's concrete functions pass the type and borrow checks -/
  checked :
    Check.module toolchain.width (concreteModule imports module) = .ok () ∧
      Borrow.module toolchain.width (concreteModule imports module) = .ok ()
  /-- the Core passes are the inliner -/
  rewritten : parts.rewritten = Inline.module imports (concreteModule imports module)
  /-- each call of the module after the Core passes is of a function before it, an instance of
  the module or a declaration, at its signature -/
  recheckedCalls :
    ∀ instances,
      importedInstances toolchain.width imports module.instances = .ok instances →
        checkFnsCalls ⟨imports ++ instances, parts.rewritten, [], ownInstances imports module⟩
            parts.rewritten.fns =
          .ok ()
  /-- the module after the Core passes passes the checks -/
  rechecked : recheckFns toolchain parts.rewritten.fns = .ok ()
  /-- `lower` gives a Flat module whose data blocks align in their frames, which the backend
  allocates -/
  lowered :
    ∃ flatModule,
      Lower.lower toolchain.width parts.rewritten = .ok flatModule ∧
        checkDataAlign flatModule = .ok () ∧
        toolchain.allocate (linearize flatModule) = .ok parts.allocated
  /-- the object is emitted from the allocated module -/
  emitted : toolchain.emit parts.allocated = .ok parts.object

/-- A stage that gives a value gives it without the stage's name. -/
public theorem stage_ok {α : Type} {name : String} {result : Except String α} {value : α}
    (ok : stage name result = .ok value) : result = .ok value := by
  unfold stage at ok
  split at ok <;> cases ok
  rfl

/-- The compile of a Flat module allocates its linearized form and emits the allocated module. -/
theorem compileFlatParts_allocate {toolchain : Toolchain} {flatModule : Flat.Module}
    {allocated : Lin.Module (Lin.Loc toolchain.Reg)} {object : Obj.Object}
    (compiled : compileFlatParts toolchain flatModule = .ok (allocated, object)) :
    toolchain.allocate (linearize flatModule) = .ok allocated ∧
      toolchain.emit allocated = .ok object := by
  unfold compileFlatParts at compiled
  simp only [bind, Except.bind, pure, Except.pure] at compiled
  split at compiled
  · cases compiled
  rename_i alloc hAlloc
  split at compiled
  · cases compiled
  rename_i obj hEmit
  cases compiled
  exact ⟨stage_ok hAlloc, stage_ok hEmit⟩

/-- `checkModule` succeeds only when both the type checker and borrow checker accept the module
and returns the module unchanged. -/
private theorem checkModule_ok {width : Width} {module checked : Module}
    (h : checkModule width module = .ok checked) :
    checked = module ∧
      Check.module width module = .ok () ∧ Borrow.module width module = .ok () := by
  unfold checkModule at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  split at h
  · cases h
  cases h
  exact ⟨rfl, ‹_›, ‹_›⟩

/-- `corePasses` succeeds only when its output equals the inlined module. -/
private theorem corePasses_ok {imports : List Decl} {module rewritten : Module}
    (passed : corePasses imports module = .ok rewritten) :
    rewritten = Inline.module imports module := by
  unfold corePasses at passed
  cases passed
  rfl

/-- `lowerModule` succeeds only when `Lower.lower` succeeds. -/
private theorem lowerModule_ok {width : Width} {rewritten : Module} {flatModule : Flat.Module}
    (lowered : lowerModule width rewritten = .ok flatModule) :
    Lower.lower width rewritten = .ok flatModule :=
  lowered

/-- What a compile of a module up to its object checked, as `PartsFacts` lists it. -/
public theorem compileUnitParts_facts {toolchain : Toolchain} {imports : List Decl}
    {module : Module} {parts : UnitParts toolchain}
    (compiled : compileUnitParts toolchain imports module = .ok parts) :
    PartsFacts toolchain imports module parts := by
  unfold compileUnitParts at compiled
  simp only [bind, Except.bind, pure, Except.pure] at compiled
  split at compiled
  · cases compiled
  rename_i instances instancesOk
  split at compiled
  · cases compiled
  rename_i importsOk
  split at compiled
  · cases compiled
  rename_i publishedOk
  split at compiled
  · cases compiled
  rename_i publishedCallsOk
  split at compiled
  · cases compiled
  rename_i checked checkedOk
  split at compiled
  · cases compiled
  split at compiled
  · cases compiled
  rename_i rewritten passedOk
  split at compiled
  · cases compiled
  rename_i recheck
  split at compiled
  · cases compiled
  rename_i flatModule loweredOk
  split at compiled
  · cases compiled
  rename_i alignedOk
  split at compiled
  · cases compiled
  rename_i flatRes flatOk
  cases compiled
  rcases flatRes with ⟨allocated, object⟩
  have instancesOk' := stage_ok instancesOk
  have checkedAll := checkModule_ok (stage_ok checkedOk)
  have rewrittenIs : rewritten = Inline.module imports (concreteModule imports module) := by
    rw [corePasses_ok (stage_ok passedOk), checkedAll.1]
  have recheck' := stage_ok recheck
  unfold recheckModule at recheck'
  split at recheck' <;> try cases recheck'
  rename_i callsOk
  have alloc := compileFlatParts_allocate flatOk
  exact
    { importsOk := ⟨instances, instancesOk', stage_ok importsOk⟩, published := stage_ok publishedOk,
      publishedCalls := stage_ok publishedCallsOk, checked := checkedAll.2,
      rewritten := rewrittenIs,
      recheckedCalls := fun _ h => by
        rw [instancesOk'] at h
        cases h
        exact callsOk,
      rechecked := recheck',
      lowered := ⟨flatModule, lowerModule_ok (stage_ok loweredOk), stage_ok alignedOk, alloc.1⟩,
      emitted := alloc.2 }

/-- Named witness unpacking `UnitFacts.parts`. This is data and proof-only evidence bundled
together. -/
public structure UnitPartsWitness (toolchain : Toolchain) (imports : List Decl) (module : Module)
    (unit : CompiledUnit) where
  /-- the compiled unit parts -/
  parts : UnitParts toolchain
  /-- `compileUnitParts` produced `parts` -/
  partsOk : compileUnitParts toolchain imports module = .ok parts
  /-- what `compileUnitParts` checked -/
  facts : PartsFacts toolchain imports module parts
  /-- the unit's object equals `parts.object` -/
  object : unit.object = parts.object
  /-- the unit's C imports equal `cImports parts.rewritten` -/
  cImports : unit.cImports = cImports parts.rewritten
  /-- the imported instance declarations -/
  instances : List Decl
  /-- `importedInstances` produced `instances` -/
  instancesOk : importedInstances toolchain.width imports module.instances = .ok instances
  /-- `declareFns` produced `unit.interface.exports` -/
  declared :
    declareFns toolchain { parts, imports, module } { exports := [], instances } module.fns =
      .ok unit.interface.exports

/-- What a compile of a module that gives a unit checked and gives. This is proof-only
evidence. -/
public structure UnitFacts (toolchain : Toolchain) (imports : List Decl) (module : Module)
    (unit : CompiledUnit) : Prop where
  /-- the compile up to the object -/
  parts :
    ∃ parts : UnitParts toolchain,
      compileUnitParts toolchain imports module = .ok parts ∧
        PartsFacts toolchain imports module parts ∧
        unit.object = parts.object ∧
        unit.cImports = cImports parts.rewritten ∧
        ∃ instances,
          importedInstances toolchain.width imports module.instances = .ok instances ∧
            declareFns toolchain { parts, imports, module } { exports := [], instances }
                module.fns =
              .ok unit.interface.exports
  /-- the object defines no global symbol the unit does not declare -/
  defines : checkDefines unit.object unit.interface.exports = .ok ()

/-- `UnitFacts.parts` unpacks into a named `UnitPartsWitness`. -/
public theorem UnitFacts.partsWitness {toolchain : Toolchain} {imports : List Decl}
    {module : Module} {unit : CompiledUnit} (facts : UnitFacts toolchain imports module unit) :
    Nonempty (UnitPartsWitness toolchain imports module unit) := by
  obtain ⟨parts, hParts⟩ := facts.parts
  obtain ⟨instances, hInst⟩ := hParts.2.2.2.2
  exact
    ⟨{ parts := parts, partsOk := hParts.1, facts := hParts.2.1, object := hParts.2.2.1,
       cImports := hParts.2.2.2.1, instances := instances, instancesOk := hInst.1,
       declared := hInst.2 }⟩

/-- What a compile of a module that gives a unit checked, as `UnitFacts` lists it. -/
public theorem compileUnit_facts {toolchain : Toolchain} {imports : List Decl} {module : Module}
    {unit : CompiledUnit} (compiled : compileUnit toolchain imports module = .ok unit) :
    UnitFacts toolchain imports module unit := by
  unfold compileUnit at compiled
  simp only [bind, Except.bind, pure, Except.pure] at compiled
  split at compiled
  · cases compiled
  rename_i parts partsOk
  split at compiled
  · cases compiled
  rename_i instances instancesOk
  split at compiled
  · cases compiled
  rename_i exports exportsOk
  split at compiled
  · cases compiled
  rename_i definesOk
  cases compiled
  exact
    ⟨⟨parts, partsOk, compileUnitParts_facts partsOk, rfl, rfl, instances, instancesOk, exportsOk⟩,
      definesOk⟩

/-- `declare` gives a declaration of the function's name and signature. -/
public theorem declare_name {toolchain : Toolchain} {known : List Decl} {fn : CompiledFn toolchain}
    {decl : Decl} (declared : declare toolchain known fn = .ok decl) :
    decl.name = fn.core.name ∧
      decl.sig = fn.core.sig ∧
      decl.inlineBody = if fn.published.inline then some fn.published else none := by
  simp only [declare, Bytes.bind_eq_ok, pure, Except.pure, Except.ok.injEq] at declared
  obtain ⟨_, _, rfl⟩ := declared
  exact ⟨rfl, rfl, rfl⟩

/-- What `compiledFn` gives one function: its definition, its term after the Core passes and its
allocated code, found by its name among the module's, the cost model of the term, and the checks
that the code calls only what the term calls and is no longer than the model allows. This is
proof-only evidence. -/
public structure CompiledFnFacts (toolchain : Toolchain) (parts : UnitParts toolchain) (src : Fn)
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
public theorem compiledFn_facts {toolchain : Toolchain} {parts : UnitParts toolchain}
    {published : Fn} {fn : CompiledFn toolchain}
    (compiled : compiledFn toolchain parts published = .ok fn) :
    CompiledFnFacts toolchain parts published fn := by
  unfold compiledFn at compiled
  split at compiled <;> try cases compiled
  split at compiled <;> try cases compiled
  simp only [bind, Except.bind, pure, Except.pure] at compiled
  split at compiled
  · cases compiled
  rename_i hCalls
  split at compiled
  · cases compiled
  rename_i hLen
  cases compiled
  exact ⟨rfl, ‹_›, ‹_›, rfl, stage_ok hCalls, stage_ok hLen⟩

/-- The compiled form of a function is of that function, and its Core term is one of the module
after the Core passes, of the function's name. -/
public theorem compiledFn_core {toolchain : Toolchain} {parts : UnitParts toolchain}
    {published : Fn} {fn : CompiledFn toolchain}
    (compiled : compiledFn toolchain parts published = .ok fn) :
    fn.published = published ∧ fn.core.name = published.name ∧ fn.core ∈ parts.rewritten.fns :=
  have f := compiledFn_facts compiled
  ⟨f.published, by simpa using List.find?_some f.core, List.mem_of_find?_eq_some f.core⟩

/-- A unit that lists the C functions of a module, and lists none, has functions that call none. -/
public theorem cImports_none {unit : CompiledUnit} {module : Module}
    (listed : unit.cImports = cImports module) (none : unit.cImports = []) :
    ∀ fn ∈ module.fns, Lower.externSites fn.body = [] := by
  intro fn member
  have empty : cImports module = [] := by rw [← listed, none]
  exact List.map_eq_nil_iff.mp (List.flatMap_eq_nil_iff.mp empty fn member)

/-- An extern call site for `sym` inside a function of `module`: the function, proof that it
belongs to the module, and proof that `sym` appears among the function's extern sites. This is a
mix: `fn` is data, while `member` and `extern` are proof-only evidence. -/
public structure ModuleExternCall (module : Module) (sym : String) where
  /-- the function making the extern call -/
  fn : Fn
  /-- proof that `fn` belongs to `module` -/
  member : fn ∈ module.fns
  /-- proof that `sym` appears among the function's extern sites -/
  extern : sym ∈ (Lower.externSites fn.body).map (·.1)

/-- A C function a function of a module calls is one a unit that lists those of the module lists. -/
public theorem cImports_externs {unit : CompiledUnit} {module : Module}
    (listed : unit.cImports = cImports module) {sym : String} (call : ModuleExternCall module sym) :
    sym ∈ unit.cImports := by
  rw [listed]
  exact List.mem_flatMap.mpr ⟨call.fn, call.member, call.extern⟩

/-- An object that passes `checkDefines` defines, as global symbols, only the functions of the
declarations. -/
public theorem checkDefines_mem {object : Obj.Object} {exports : List Decl}
    (defines : checkDefines object exports = .ok ()) :
    ∀ sym ∈ object.definedGlobals, ∃ decl ∈ exports, decl.name = sym := by
  intro sym member
  unfold checkDefines at defines
  split at defines
  · have h := List.filter_eq_nil_iff.mp ‹_› sym member
    simpa using h
  · cases defines

end Millipede.Driver
