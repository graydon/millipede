module

public import Millipede.Link.Program
public import Millipede.Link.StepFacts
import Millipede.Core.SemProofs

/-!
# The modules of a program and the link's checks

A program the headline theorem is about is compiled one module at a time, as `Separate` says.
`Separate.steps` lists its compiles in link order as `CompileStep`s, each the declarations a module
or an instance of a generic function is compiled against, the module and its unit, and shows that
the source meanings are those the modules' functions give one after another.

The linker resolves a symbol to the first unit that declares it, while the source meanings take
the last function of that name. `linkUnits` refuses a symbol that two units declare, so the two
agree. `Separate.steps` proves what that gives the source: when the link succeeds, the symbol of
each function that is not generic means the function in the meanings of the whole program,
because the function calls only functions before it, whose meanings no later function replaces.

`linkUnits` also refuses a C function that no object defines or that a unit declares.
`Steps.noC` proves that, in a program whose units are all compiled from Millipede modules, this
leaves no C function to call: an object of such a unit defines only what the unit declares, by
`Driver.checkDefines_mem`.
-/

namespace Millipede.Link

/-! ## Meanings extended by functions -/

/-- Extending meanings by functions none of which is named `sym` keeps the meaning of `sym`. -/
theorem extendEnv_not_mem {width : Core.Width} {oracle : Oracle} {sym : String} :
    ∀ {before : Core.Env} {fns : List Core.Fn},
      sym ∉ fns.map (·.name) → extendEnv width oracle before fns sym = before sym
  | _, [], _ => rfl
  | before, fn :: rest, absent => by
    simp only [List.map_cons, List.mem_cons, not_or] at absent
    have later :=
      extendEnv_not_mem (width := width) (oracle := oracle) (before := fun s =>
        if s = fn.name then fn.meaning { width, env := before, oracle } else before s) absent.2
    simp only [extendEnv, List.foldl_cons] at later ⊢
    rw [later, ite_eq_right absent.1]

/-- The functions of a list are in order when each calls only functions before it in the list or
symbols the list does not define. This is a `Prop`. -/
def CallsInOrder (fns : List Core.Fn) : Prop :=
  ∀ (index : Nat) (fn : Core.Fn),
    fns[index]? = some fn →
      ∀ sym ∈ fn.body.callees, sym ∈ (fns.take index).map (·.name) ∨ sym ∉ fns.map (·.name)

/-- **Each function means its body in the meanings it extends.** Extending meanings by functions
of distinct names, each calling only functions before it or symbols the list does not define,
gives each function's symbol the function's meaning in the extended meanings. The function's
meaning is taken in the meanings before it, which agree with the extended ones on its callees,
because no later function has the name of one of them, by `Core.Fn.meaning_congr`. -/
theorem extendEnv_self {width : Core.Width} {oracle : Oracle} {before : Core.Env}
    {fns : List Core.Fn} (distinct : (fns.map (·.name)).Nodup) (inOrder : CallsInOrder fns) :
    ∀ fn ∈ fns,
      extendEnv width oracle before fns fn.name =
        fn.meaning { width, env := extendEnv width oracle before fns, oracle } := by
  intro fn member
  obtain ⟨index, lt, rfl⟩ := List.getElem_of_mem member
  have split : fns = fns.take index ++ fns[index] :: fns.drop (index + 1) := by
    conv =>
      lhs
      rw [← List.take_append_drop index fns]
    rw [List.drop_eq_getElem_cons lt]
  have found : fns[index]? = some fns[index] := List.getElem?_eq_getElem lt
  generalize fns[index] = fn at split found ⊢
  let earlier : Core.Env := extendEnv width oracle before (fns.take index)
  have whole :
    extendEnv width oracle before fns =
      extendEnv width oracle
        (fun s => if s = fn.name then fn.meaning { width, env := earlier, oracle } else earlier s)
        (fns.drop (index + 1)) := by
    conv =>
      lhs
      rw [split]
    simp only [extendEnv, List.foldl_append, List.foldl_cons]
    rfl
  rw [split, List.map_append, List.nodup_append, List.map_cons, List.nodup_cons] at distinct
  obtain ⟨-, tailNodup, disjoint⟩ := distinct
  have notLater := tailNodup.1
  have own :
    extendEnv width oracle before fns fn.name = fn.meaning { width, env := earlier, oracle } := by
    rw [whole, extendEnv_not_mem notLater, ite_eq_left rfl]
  have agree : ∀ sym ∈ fn.body.callees, earlier sym = extendEnv width oracle before fns sym := by
    intro sym called
    rw [whole]
    have notThere : sym ∉ (fn :: fns.drop (index + 1)).map (·.name) := by
      rcases inOrder index fn found sym called with inEarlier | absent
      · exact fun h => disjoint sym inEarlier sym h rfl
      · exact fun h =>
          absent
            (by
              rw [split, List.map_append]
              exact List.mem_append_right _ h)
    simp only [List.map_cons, List.mem_cons, not_or] at notThere
    rw [extendEnv_not_mem notThere.2, ite_eq_right notThere.1]
  rw [own]
  exact (Core.Fn.meaning_congr (ctx := { width, env := earlier, oracle }) agree).symm

/-! ## The compiles of a program -/

/-- The symbols of the functions of the modules of a list of compiles, in order. -/
@[expose]
public def stepNames (steps : List CompileStep) : List String :=
  steps.flatMap fun step => step.module.fns.map (·.name)

/-- The compiles of a program, in link order, as `Separate` makes them: each module compiles
against declarations of the units before it, and the units are the program's. This is
proof-only evidence. -/
public structure Steps (toolchain : Toolchain) (units : List CompiledUnit)
    (steps : List CompileStep) : Prop where
  /-- each module compiles against declarations of the units before it -/
  compile :
    ∀ (index : Nat) (step : CompileStep),
      steps[index]? = some step → step.After toolchain ((steps.take index).map (·.unit))
  /-- the units are the program's -/
  units : units = steps.map (·.unit)

/-- What the source meanings give the functions of a program whose symbols are distinct: the
symbol of each function that is not generic means the function in the meanings of the whole
program, and each such function calls only functions of the program. This is proof-only
evidence. -/
public structure StepsMean (width : Core.Width) (meaning : Oracle → Core.Env)
    (steps : List CompileStep) : Prop where
  /-- each function's symbol means the function -/
  self :
    ∀ oracle,
      ∀ step ∈ steps,
        ∀ fn ∈ step.module.fns,
          fn.params.isEmpty = true →
            meaning oracle fn.name = fn.meaning { width, env := meaning oracle, oracle }
  /-- each function calls only functions of the program -/
  callees :
    ∀ step ∈ steps,
      ∀ fn ∈ step.module.fns,
        fn.params.isEmpty = true → ∀ sym ∈ fn.body.callees, sym ∈ stepNames steps

/-- The functions of a compile none of whose functions is generic call only functions before them
and declarations of the compile that are not generic. -/
public theorem StepFacts.callees {toolchain : Toolchain} {step : CompileStep}
    {parts : Driver.UnitParts toolchain} (facts : StepFacts toolchain step parts)
    (concrete : ∀ fn ∈ step.module.fns, fn.params.isEmpty = true) :
    ∀ (index : Nat) (fn : Core.Fn),
      step.module.fns[index]? = some fn →
        ∀ sym ∈ fn.body.callees,
          sym ∈ (step.module.fns.take index).map (·.name) ∨
            ∃ decl ∈ step.known, decl.name = sym ∧ decl.generic = none := by
  intro index fn found
  obtain ⟨instances, imported, checked⟩ := facts.facts.importsOk
  rw [facts.instances] at imported
  cases imported
  have separable := facts.separable
  simp only [CompileStep.separable, Bool.or_eq_true, Bool.and_eq_true] at separable
  rcases separable with ⟨allConcrete, closed⟩ | allGeneric
  · exact Driver.checkImports_callees allConcrete closed checked index fn found
  · have := List.all_eq_true.mp allGeneric fn (List.mem_of_getElem? found)
    simp [concrete fn (List.mem_of_getElem? found)] at this

/-- The declared symbols of units compiled from the steps' modules are the modules'
functions'. -/
public theorem declaredSymbols_steps {toolchain : Toolchain} :
    ∀ {steps : List CompileStep},
      (∀ step ∈ steps, ∃ units, step.After toolchain units) →
        declaredSymbols (steps.map (·.unit)) = stepNames steps
  | [], _ => rfl
  | step :: rest, compiled => by
    obtain ⟨_, after⟩ := compiled step List.mem_cons_self
    obtain ⟨_, facts⟩ := after.compiles.facts
    have names := facts.names
    have later :=
      declaredSymbols_steps (fun other member => compiled other (List.mem_cons_of_mem _ member))
    simp only [declaredSymbols, CompiledUnit.exports, List.map_cons, List.flatMap_cons,
      List.map_append, stepNames] at later ⊢
    rw [names, later]

/-- Appending one `CompileStep` after `units` extends `Steps`. -/
private theorem steps_append_one {toolchain : Toolchain} {units : List CompiledUnit}
    {steps : List CompileStep} {step : CompileStep} (prev : Steps toolchain units steps)
    (after : step.After toolchain units) :
    Steps toolchain (units ++ [step.unit]) (steps ++ [step]) := by
  refine ⟨fun index s found => ?_, by simp [prev.units]⟩
  rcases Nat.lt_or_ge index steps.length with lt | ge
  · rw [List.getElem?_append_left lt] at found
    rw [List.take_append_of_le_length (Nat.le_of_lt lt)]
    exact prev.compile index s found
  · obtain ⟨atEnd, rfl⟩ : index = steps.length ∧ s = step := by
      rw [List.getElem?_append_right ge] at found
      rcases h : index - steps.length with _ | _
      · simp only [h, List.getElem?_cons_zero, Option.some.injEq] at found
        exact ⟨by omega, found.symm⟩
      · simp only [h, List.getElem?_cons_succ, List.getElem?_nil] at found
        cases found
    rw [atEnd, List.take_append_length, ← prev.units]
    exact after

/-- Context for checking that a newly appended step's concrete functions call only earlier
functions or earlier steps' symbols. This is data and proof-only evidence bundled together. -/
private structure StepEarlierCtx (toolchain : Toolchain) where
  /-- previously compiled units -/
  units : List CompiledUnit
  /-- previous compile steps -/
  steps : List CompileStep
  /-- the newly appended step -/
  step : CompileStep
  /-- compiled parts of `step` -/
  parts : Driver.UnitParts toolchain
  /-- compilation facts for `step` -/
  facts : StepFacts toolchain step parts
  /-- `step` compiles after `units` -/
  after : step.After toolchain units
  /-- declared symbols of `units` match `stepNames steps` -/
  earlierNames : declaredSymbols units = stepNames steps

/-- A concrete function of an appended step calls only earlier functions in the same module or
earlier steps' symbols. -/
private theorem step_calls_earlier {toolchain : Toolchain} (ctx : StepEarlierCtx toolchain) :
    ∀ fn ∈ ctx.step.module.fns,
      fn.params.isEmpty = true →
        ∀ index,
          ctx.step.module.fns[index]? = some fn →
            ∀ sym ∈ fn.body.callees,
              sym ∈ (ctx.step.module.fns.take index).map (·.name) ∨ sym ∈ stepNames ctx.steps := by
  intro fn fnMember plain index found sym called
  rcases ctx.facts.callees (ctx.facts.concrete fnMember plain) index fn found sym called with
    before | ⟨decl, member, named, -⟩
  · exact Or.inl before
  · refine Or.inr ?_
    rw [← ctx.earlierNames, declaredSymbols, ← named]
    exact List.mem_map_of_mem (ctx.after.imports decl member)

/-- Context for extending `StepsMean` by one module with distinct symbols. This is data and
proof-only evidence bundled together. -/
private structure StepAppendCtx (toolchain : Toolchain) where
  /-- source meaning function before appending `step` -/
  meaning : Oracle → Core.Env
  /-- previously compiled units -/
  units : List CompiledUnit
  /-- previous compile steps -/
  steps : List CompileStep
  /-- the newly appended step -/
  step : CompileStep
  /-- `steps` compiles `units` -/
  prev : Steps toolchain units steps
  /-- `step` compiles after `units` -/
  after : step.After toolchain units
  /-- `StepsMean` holds for `steps` when `units` has distinct symbols -/
  mean : (declaredSymbols units).Nodup → StepsMean toolchain.width meaning steps
  /-- the extended unit list has distinct declared symbols -/
  distinct : (declaredSymbols (units ++ [step.unit])).Nodup

/-- Appending one module with distinct symbols extends `StepsMean`. -/
private theorem stepsMean_append_one {toolchain : Toolchain} (ctx : StepAppendCtx toolchain) :
    StepsMean toolchain.width
      (fun oracle => moduleEnv toolchain.width oracle (ctx.meaning oracle) ctx.step.module)
      (ctx.steps ++ [ctx.step]) := by
  have compiledAll : ∀ s ∈ ctx.steps, ∃ units, s.After toolchain units := fun s member =>
    let ⟨index, found⟩ := List.getElem?_of_mem member
    ⟨_, ctx.prev.compile index s found⟩
  obtain ⟨parts, facts⟩ := ctx.after.compiles.facts
  have earlierNames : declaredSymbols ctx.units = stepNames ctx.steps := by
    rw [ctx.prev.units]
    exact declaredSymbols_steps compiledAll
  have split :
    declaredSymbols (ctx.units ++ [ctx.step.unit]) =
      stepNames ctx.steps ++ ctx.step.module.fns.map (·.name) := by
    simp only [declaredSymbols, CompiledUnit.exports, List.map_append, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, ← facts.names, ← earlierNames]
  have distinct := ctx.distinct
  rw [split, List.nodup_append] at distinct
  obtain ⟨distinctEarlier, distinctModule, disjoint⟩ := distinct
  have known :=
    ctx.mean
      (by
        rw [earlierNames]
        exact distinctEarlier)
  have fresh : ∀ sym ∈ stepNames ctx.steps, sym ∉ ctx.step.module.fns.map (·.name) :=
    fun sym earlier mine => disjoint sym earlier sym mine rfl
  have callsEarlier :=
    step_calls_earlier ⟨ctx.units, ctx.steps, ctx.step, parts, facts, ctx.after, earlierNames⟩
  refine
    ⟨fun oracle s member fn fnMember plain => ?_, fun s member fn fnMember plain sym called => ?_⟩
  · simp only [List.mem_append, List.mem_singleton] at member
    rcases member with earlier | rfl
    · have notMine : fn.name ∉ ctx.step.module.fns.map (·.name) :=
        fresh _ (List.mem_flatMap.mpr ⟨s, earlier, List.mem_map_of_mem fnMember⟩)
      show extendEnv _ _ _ ctx.step.module.fns fn.name = _
      rw [extendEnv_not_mem notMine, known.self oracle s earlier fn fnMember plain]
      refine (Core.Fn.meaning_congr fun sym called => ?_).symm
      exact
        (extendEnv_not_mem (fresh sym (known.callees s earlier fn fnMember plain sym called))).symm
    · have inOrder : CallsInOrder ctx.step.module.fns := by
        intro index g found sym called
        rcases
          callsEarlier g (List.mem_of_getElem? found)
            (facts.concrete fnMember plain g (List.mem_of_getElem? found)) index found sym
            called with
          before | earlier
        · exact Or.inl before
        · exact Or.inr (fresh sym earlier)
      exact
        extendEnv_self (width := toolchain.width) (oracle := oracle) (before := ctx.meaning oracle)
          distinctModule inOrder fn fnMember
  · simp only [stepNames, List.flatMap_append, List.mem_append]
    simp only [List.mem_append, List.mem_singleton] at member
    rcases member with earlier | rfl
    · exact Or.inl (known.callees s earlier fn fnMember plain sym called)
    · obtain ⟨index, found⟩ := List.getElem?_of_mem fnMember
      rcases callsEarlier fn fnMember plain index found sym called with before | earlier
      · rw [List.map_take] at before
        exact
          Or.inr (List.mem_flatMap.mpr ⟨_, List.mem_singleton_self _, List.mem_of_mem_take before⟩)
      · exact Or.inl earlier

/-- **The compiles of a program**, in link order. A program compiled one module at a time has a
list of compiles, and when its units declare distinct symbols, each function's symbol means the
function in the program's meanings. The proof follows `Separate`: a new module's functions call
functions before them or imports, which are earlier modules' functions, and no name of the new
module is an earlier one's, so the earlier functions' meanings stay and `extendEnv_self` gives
the new ones. -/
public theorem Separate.steps {toolchain : Toolchain} {meaning : Oracle → Core.Env}
    {units : List CompiledUnit} (separate : Separate toolchain meaning units) :
    ∃ steps,
      Steps toolchain units steps ∧
        ((declaredSymbols units).Nodup → StepsMean toolchain.width meaning steps) := by
  induction separate with
  | empty =>
    exact
      ⟨[], ⟨fun _ _ found => (by cases found), rfl⟩, fun _ =>
        ⟨fun _ _ member => (by cases member), fun _ member => (by cases member)⟩⟩
  | add step separate after ih =>
    obtain ⟨steps, prev, mean⟩ := ih
    exact
      ⟨steps ++ [step], steps_append_one prev after, fun distinct =>
        stepsMean_append_one ⟨_, _, _, step, prev, after, mean, distinct⟩⟩

/-! ## What the link checks -/

/-- `linkUnits` checks that declared symbols are unique, every C import is undeclared and defined
or given an address, and every C import has consistent bounds across units. -/
private theorem checkSymbols_ok {toolchain : Toolchain} {units : List CompiledUnit}
    {entry : ProgramEntry} {cSymbols : List (String × Nat)} {built : Build}
    (links : linkUnits toolchain units entry cSymbols = .ok built) :
    (declaredSymbols units).Nodup ∧
      ∀ unit ∈ units,
        ∀ sym ∈ unit.cImports,
          sym ∉ declaredSymbols units ∧
            ((units.any fun other => other.object.definedGlobals.contains sym) = true ∨
              cSymbols.any (·.1 == sym) = true) ∧
            ∀ other ∈ units,
              sym ∈ other.cImports → cImportBounds other sym = cImportBounds unit sym := by
  have checked : checkSymbols units cSymbols = .ok () := by
    simp only [linkUnits, bind, Except.bind] at links
    split at links
    · cases links
    split at links
    · cases links
    rename_i ok
    exact ok
  unfold checkSymbols at checked
  by_cases distinct : (declaredSymbols units).Nodup
  · dsimp only at checked
    simp only [distinct, ↓reduceIte] at checked
    split at checked
    · rename_i none
      refine ⟨distinct, fun unit member sym imported => ?_⟩
      have problemNone :=
        List.filterMap_eq_nil_iff.mp (List.flatMap_eq_nil_iff.mp none unit member) sym imported
      by_cases declared : sym ∈ declaredSymbols units
      · simp_all
      · simp only [declared, ↓reduceIte] at problemNone
        split at problemNone
        · cases problemNone
        · rename_i noProb
          split at problemNone
          · cases problemNone
          · rename_i noConflict
            refine ⟨declared, ?_, fun other otherMem symInOther => ?_⟩
            · by_cases defined :
                (units.any fun other => other.object.definedGlobals.contains sym) = true
              · exact Or.inl defined
              · by_cases given : cSymbols.any (·.1 == sym) = true
                · exact Or.inr given
                · refine absurd ?_ noProb
                  simp only [given, Bool.not_false, Bool.and_true, Bool.not_eq_true',
                    List.any_eq_false]
                  intro x hx hmem
                  exact defined (List.any_eq_true.mpr ⟨x, hx, by simpa using hmem⟩)
            · exact
                if hEq : cImportBounds other sym = cImportBounds unit sym then hEq
                else
                  absurd
                    (List.any_eq_true.mpr ⟨other, otherMem, by simp [symInOther, bne_iff_ne, hEq]⟩)
                    noConflict
    · cases checked
  · dsimp only at checked
    simp [distinct] at checked

/-- What `linkUnits` checks of the units' symbols: each is declared by one unit, and each C
function a unit calls is declared by no unit and defined by the object of some unit or given an
address. -/
public theorem linkUnits_symbols {toolchain : Toolchain} {units : List CompiledUnit}
    {entry : ProgramEntry} {cSymbols : List (String × Nat)} {built : Build}
    (links : linkUnits toolchain units entry cSymbols = .ok built) :
    (declaredSymbols units).Nodup ∧
      ∀ unit ∈ units,
        ∀ sym ∈ unit.cImports,
          sym ∉ declaredSymbols units ∧
            ((∃ other ∈ units, sym ∈ other.object.definedGlobals) ∨
              ∃ addr, (sym, addr) ∈ cSymbols) := by
  obtain ⟨distinct, h⟩ := checkSymbols_ok links
  refine ⟨distinct, fun unit member sym imported => ?_⟩
  obtain ⟨notDecl, definedOrGiven, -⟩ := h unit member sym imported
  refine ⟨notDecl, ?_⟩
  rcases definedOrGiven with defined | given
  · obtain ⟨other, inUnits, defSym⟩ := List.any_eq_true.mp defined
    exact Or.inl ⟨other, inUnits, by simpa using defSym⟩
  · obtain ⟨pair, inC, same⟩ := List.any_eq_true.mp given
    rcases pair with ⟨sym', addr⟩
    have symEq : sym' = sym := beq_iff_eq.mp same
    subst symEq
    exact Or.inr ⟨addr, inC⟩

/-- What `linkUnits` checks of the C functions' bounds: any two units that call a C function
were compiled against the same declared bounds for it. -/
public theorem linkUnits_cBounds {toolchain : Toolchain} {units : List CompiledUnit}
    {entry : ProgramEntry} {cSymbols : List (String × Nat)} {built : Build}
    (links : linkUnits toolchain units entry cSymbols = .ok built) :
    ∀ unit ∈ units,
      ∀ other ∈ units,
        ∀ sym ∈ unit.cImports,
          sym ∈ other.cImports → cImportBounds other sym = cImportBounds unit sym :=
  fun unit unitMem other otherMem sym symIn symInOther =>
  (checkSymbols_ok links).2 unit unitMem sym symIn |>.2.2 other otherMem symInOther

/-- A true `symbolsApart` check implies no symbol in `syms` shares an address with any C import
of `units`. -/
private theorem apart_of_all {addrOf : String → Option Nat} {syms : List String}
    {units : List CompiledUnit} (ok : symbolsApart syms units addrOf = true) :
    ∀ sym ∈ syms,
      ∀ unit ∈ units,
        ∀ c ∈ unit.cImports, ∀ addr, addrOf sym = some addr → addrOf c ≠ some addr := by
  intro sym inSyms unit inUnits c inImports addr placed same
  have h :=
    List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp ok sym inSyms) unit inUnits) c
      inImports
  simp [placed, same] at h

/-- `linkUnits` records `cSymbols` and checks both `cApart` and `osApart`. -/
private theorem linkUnits_apart_ok {toolchain : Toolchain} {units : List CompiledUnit}
    {entry : ProgramEntry} {cSymbols : List (String × Nat)} {built : Build}
    (links : linkUnits toolchain units entry cSymbols = .ok built) :
    built.cSymbols = cSymbols ∧
      let resolved :=
        toolchain.objectFormat.resolveInputs built.objects
          { entry := toolchain.entrySymbol, cSymbols }
      cApart units (symbolAddress resolved.1 resolved.2) = true ∧
        osApart toolchain units (symbolAddress resolved.1 resolved.2) = true := by
  unfold linkUnits at links
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at links
  split at links <;> try cases links
  split at links <;> try cases links
  split at links <;> try cases links
  split at links <;> try cases links
  split at links <;> try cases links
  split at links <;> try cases links
  split at links <;> try cases links
  split at links
  · rename_i apart
    cases links
    exact ⟨rfl, (Bool.and_eq_true _ _).mp apart⟩
  · cases links

/-- **The link keeps Millipede's symbols apart from C's**: no symbol a unit declares is at the
address the link gives a C function a unit calls. -/
public theorem linkUnits_apart {toolchain : Toolchain} {units : List CompiledUnit}
    {entry : ProgramEntry} {cSymbols : List (String × Nat)} {built : Build}
    (links : linkUnits toolchain units entry cSymbols = .ok built) :
    let resolved :=
      toolchain.objectFormat.resolveInputs built.objects
        { entry := toolchain.entrySymbol, cSymbols }
    built.cSymbols = cSymbols ∧
      ∀ sym ∈ declaredSymbols units,
        ∀ unit ∈ units,
          ∀ c ∈ unit.cImports,
            ∀ addr,
              symbolAddress resolved.1 resolved.2 sym = some addr →
                symbolAddress resolved.1 resolved.2 c ≠ some addr :=
  let ⟨cSyms, hApart, _⟩ := linkUnits_apart_ok links
  ⟨cSyms, apart_of_all hApart⟩

/-- Every OS service symbol of `toolchain` lies apart from every C function a unit calls: under
`resolveInputs`, no OS service symbol shares an address with any C import of `units`. -/
public theorem linkUnits_osApart {toolchain : Toolchain} {units : List CompiledUnit}
    {entry : ProgramEntry} {cSymbols : List (String × Nat)} {built : Build}
    (links : linkUnits toolchain units entry cSymbols = .ok built) :
    let resolved :=
      toolchain.objectFormat.resolveInputs built.objects
        { entry := toolchain.entrySymbol, cSymbols }
    built.cSymbols = cSymbols ∧
      ∀ sym ∈ serviceSymbols toolchain,
        ∀ unit ∈ units,
          ∀ c ∈ unit.cImports,
            ∀ addr,
              symbolAddress resolved.1 resolved.2 sym = some addr →
                symbolAddress resolved.1 resolved.2 c ≠ some addr :=
  let ⟨cSyms, _, hOs⟩ := linkUnits_apart_ok links
  ⟨cSyms, apart_of_all hOs⟩

/-- **A C function a program of Millipede modules and C objects calls is a C object's or given an
address.** The program's units are the C objects, which declare no function, followed by the units
of its compiles. When they link, each C function a compiled unit calls is declared by no unit and
defined by the object of some C object or given an address: the object of a compiled unit defines
only what the unit declares, by `Driver.checkDefines_mem`, and the link refuses a C function a
unit declares. So the functions the program's Millipede units call and define are separate from
its C functions: no symbol of a Millipede function is a C function's. -/
-- readability-allow: binders (public API called from target program proofs)
public theorem Steps.cDefined {toolchain : Toolchain} {cUnits units : List CompiledUnit}
    {steps : List CompileStep} (compiles : Steps toolchain units steps) {entry : ProgramEntry}
    {cSymbols : List (String × Nat)} {built : Build}
    (links : linkUnits toolchain (cUnits ++ units) entry cSymbols = .ok built) :
    ∀ step ∈ steps,
      ∀ sym ∈ step.unit.cImports,
        sym ∉ declaredSymbols (cUnits ++ units) ∧
          ((∃ c ∈ cUnits, sym ∈ c.object.definedGlobals) ∨ ∃ addr, (sym, addr) ∈ cSymbols) := by
  intro step member sym imported
  obtain ⟨-, resolved⟩ := linkUnits_symbols links
  have unitMember : step.unit ∈ cUnits ++ units := by
    rw [compiles.units]
    exact List.mem_append_right _ (List.mem_map_of_mem member)
  obtain ⟨notDeclared, given⟩ := resolved step.unit unitMember sym imported
  refine ⟨notDeclared, ?_⟩
  obtain ⟨other, otherMember, defined⟩ | given := given
  rotate_left
  · exact Or.inr given
  rcases List.mem_append.mp otherMember with isC | isStep
  · exact Or.inl ⟨other, isC, defined⟩
  · exfalso
    rw [compiles.units] at isStep
    obtain ⟨otherStep, otherStepMember, rfl⟩ := List.mem_map.mp isStep
    obtain ⟨index, found⟩ := List.getElem?_of_mem otherStepMember
    obtain ⟨_, facts⟩ := (compiles.compile index otherStep found).compiles.facts
    have definesObj := facts.defines
    rw [facts.object] at definesObj defined
    obtain ⟨decl, declMember, named⟩ := Driver.checkDefines_mem definesObj sym defined
    apply notDeclared
    rw [declaredSymbols, ← named]
    exact
      List.mem_map_of_mem
        (List.mem_flatMap.mpr
          ⟨otherStep.unit,
            List.mem_append_right _
              (by
                rw [compiles.units]
                exact List.mem_map_of_mem otherStepMember),
            declMember⟩)

/-- **A linked program of Millipede modules alone calls no C function.** With no C object and no
address given, each unit lists no C function: a C function must be defined by a C object or given
an address. -/
-- readability-allow: binders (public API called from target program proofs)
public theorem Steps.noC {toolchain : Toolchain} {units : List CompiledUnit}
    {steps : List CompileStep} (compiles : Steps toolchain units steps) {entry : ProgramEntry}
    {built : Build} (links : linkUnits toolchain units entry = .ok built) :
    ∀ step ∈ steps, step.unit.cImports = [] := by
  intro step member
  cases imports : step.unit.cImports with
  | nil => rfl
  | cons sym
    rest =>
    have links' : linkUnits toolchain ([] ++ units) entry [] = .ok built := links
    obtain ⟨-, ⟨c, cMember, -⟩ | ⟨addr, given⟩⟩ :=
      compiles.cDefined links' step member sym
        (by
          rw [imports]
          exact List.mem_cons_self)
    · cases cMember
    · cases given

end Millipede.Link
