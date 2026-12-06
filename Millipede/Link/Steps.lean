module

public import Millipede.Link.Program
public import Millipede.Link.Compiled
public import Millipede.Core.SemProofs

/-!
# The modules of a program and the link's checks

A program the headline theorem is about is compiled one module at a time, as `Separate` says.
`Separate.steps` lists its compiles in link order as `CompileStep`s, each the declarations a module
is compiled against, the module and its unit, and shows that the source meanings are those the
modules' functions give one after another.

The linker resolves a symbol to the first unit that declares it, while the source meanings take
the last function of that name. `linkUnits` refuses a symbol that two units declare, so the two
agree. `Separate.steps` proves what that gives the source: when the link succeeds, the meaning of
each function's symbol is the function's meaning in the meanings of the whole program, because
the function calls only functions before it, whose meanings no later function replaces.

`linkUnits` also refuses a C function that no object defines or that a unit declares.
`Steps.noC` proves that, in a program whose units are all compiled from Millipede modules, this
leaves no C function to call: an object of such a unit defines only what the unit declares, by
`Driver.compileUnit_defines`.
-/

@[expose] public section

namespace Millipede.Link

/-! ## Meanings extended by functions -/

/-- Extending meanings by a list of functions and then by another is extending them by both. -/
theorem extendEnv_append (width : Core.Width) (oracle : Oracle) (before : Core.Env)
    (first second : List Core.Fn) :
    extendEnv width oracle before (first ++ second) =
      extendEnv width oracle (extendEnv width oracle before first) second := by
  simp [extendEnv, List.foldl_append]

/-- Extending meanings by functions none of which is named `sym` keeps the meaning of `sym`. -/
theorem extendEnv_not_mem {width : Core.Width} {oracle : Oracle} {sym : String} :
    ∀ {before : Core.Env} {fns : List Core.Fn}, sym ∉ fns.map (·.name) →
      extendEnv width oracle before fns sym = before sym
  | _, [], _ => rfl
  | before, fn :: rest, absent => by
    simp only [List.map_cons, List.mem_cons, not_or] at absent
    have later := extendEnv_not_mem (width := width) (oracle := oracle) (before := fun s =>
      if s = fn.name then fn.meaning { width, env := before, oracle } else before s) absent.2
    simp only [extendEnv, List.foldl_cons] at later ⊢
    rw [later, if_neg absent.1]

/-- The functions of a list are in order when each calls only functions before it in the list or
symbols the list does not define. This is a `Prop`. -/
def CallsInOrder (fns : List Core.Fn) : Prop :=
  ∀ (index : Nat) (fn : Core.Fn), fns[index]? = some fn → ∀ sym ∈ fn.body.callees,
    sym ∈ (fns.take index).map (·.name) ∨ sym ∉ fns.map (·.name)

/-- **Each function means its body in the meanings it extends.** Extending meanings by functions
of distinct names, each calling only functions before it or symbols the list does not define,
gives each function's symbol the function's meaning in the extended meanings. The function's
meaning is taken in the meanings before it, which agree with the extended ones on its callees,
because no later function has the name of one of them, by `Core.Fn.meaning_congr`. -/
theorem extendEnv_self {width : Core.Width} {oracle : Oracle} {before : Core.Env}
    {fns : List Core.Fn} (distinct : (fns.map (·.name)).Nodup) (inOrder : CallsInOrder fns) :
    ∀ fn ∈ fns, extendEnv width oracle before fns fn.name =
      fn.meaning { width, env := extendEnv width oracle before fns, oracle } := by
  intro fn member
  obtain ⟨index, lt, rfl⟩ := List.getElem_of_mem member
  have found : fns[index]? = some fns[index] := List.getElem?_eq_getElem lt
  generalize fns[index] = fn at found ⊢
  -- the list is the functions before `fn`, `fn` and the functions after it
  have split : fns = fns.take index ++ fn :: fns.drop (index + 1) := by
    conv => lhs; rw [← List.take_append_drop index fns]
    rw [List.drop_eq_getElem_cons lt]
    simp only [List.getElem?_eq_getElem lt, Option.some.injEq] at found
    rw [found]
  let earlier : Core.Env := extendEnv width oracle before (fns.take index)
  have whole : extendEnv width oracle before fns =
      extendEnv width oracle (fun s => if s = fn.name then
        fn.meaning { width, env := earlier, oracle } else earlier s) (fns.drop (index + 1)) := by
    conv => lhs; rw [split]
    rw [extendEnv_append]
    rfl
  have distinct' := distinct
  rw [split, List.map_append, List.nodup_append, List.map_cons, List.nodup_cons] at distinct'
  obtain ⟨-, ⟨notLater, -⟩, disjoint⟩ := distinct'
  -- a name of a function before `fn` is neither `fn`'s nor a later function's
  have notAfter : ∀ sym ∈ (fns.take index).map (·.name),
      sym ∉ (fn :: fns.drop (index + 1)).map (·.name) :=
    fun sym inEarlier inLater => disjoint sym inEarlier sym inLater rfl
  have own : extendEnv width oracle before fns fn.name = fn.meaning { width, env := earlier, oracle } := by
    rw [whole, extendEnv_not_mem notLater, if_pos rfl]
  have agree : ∀ sym ∈ fn.body.callees,
      earlier sym = extendEnv width oracle before fns sym := by
    intro sym called
    rw [whole]
    rcases inOrder index fn found sym called with inEarlier | absent
    · have notThere := notAfter sym inEarlier
      simp only [List.map_cons, List.mem_cons, not_or] at notThere
      rw [extendEnv_not_mem notThere.2, if_neg notThere.1]
    · have absent' := absent
      rw [split] at absent'
      simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons, not_or]
        at absent'
      rw [extendEnv_not_mem absent'.2.2, if_neg absent'.2.1]
  rw [own]
  exact (Core.Fn.meaning_congr (ctx := { width, env := earlier, oracle }) agree).symm

/-! ## The compiles of a program -/

/-- One compile of a program's module: the declarations it is compiled against, the module and
its unit. This is data. -/
structure CompileStep where
  /-- the declarations the module is compiled against -/
  imports : List Core.Decl
  /-- the module -/
  module : Core.Module
  /-- the unit its compile gives -/
  unit : CompiledUnit

/-- The symbols of the functions of the modules of a list of compiles, in order. -/
def stepNames (steps : List CompileStep) : List String :=
  steps.flatMap fun step => step.module.fns.map (·.name)

/-- The compiles of a program, in link order, as `Separate` makes them: each module compiles
against declarations of the units before it, the units are the program's, and the source
meanings extend one module at a time. This is proof-only evidence. -/
structure Steps (toolchain : Toolchain) (meaning : Oracle → Core.Env) (units : List CompiledUnit)
    (steps : List CompileStep) : Prop where
  /-- each module compiles against declarations of the units before it -/
  compile : ∀ (index : Nat) (step : CompileStep), steps[index]? = some step →
    Driver.compileUnit toolchain step.imports step.module = .ok step.unit ∧
      ∀ decl ∈ step.imports, decl ∈ CompiledUnit.exports ((steps.take index).map (·.unit))
  /-- the units are the program's -/
  units : units = steps.map (·.unit)

/-- What the source meanings give the functions of a program whose symbols are distinct: each
function's symbol means the function in the meanings of the whole program, and each function
calls only functions of the program. This is proof-only evidence. -/
structure StepsMean (width : Core.Width) (meaning : Oracle → Core.Env)
    (steps : List CompileStep) : Prop where
  /-- each function's symbol means the function -/
  self : ∀ oracle, ∀ step ∈ steps, ∀ fn ∈ step.module.fns,
    meaning oracle fn.name = fn.meaning { width, env := meaning oracle, oracle }
  /-- each function calls only functions of the program -/
  callees : ∀ step ∈ steps, ∀ fn ∈ step.module.fns, ∀ sym ∈ fn.body.callees,
    sym ∈ stepNames steps

/-- The declared symbols of units compiled from the steps' modules are the modules'
functions'. -/
theorem declaredSymbols_steps {toolchain : Toolchain} :
    ∀ {steps : List CompileStep},
      (∀ step ∈ steps, Driver.compileUnit toolchain step.imports step.module = .ok step.unit) →
      declaredSymbols (steps.map (·.unit)) = stepNames steps
  | [], _ => rfl
  | step :: rest, compiled => by
    have names := Driver.compileUnit_names (compiled step List.mem_cons_self)
    have later := declaredSymbols_steps (fun other member =>
      compiled other (List.mem_cons_of_mem _ member))
    simp only [declaredSymbols, CompiledUnit.exports, List.map_cons, List.flatMap_cons,
      List.map_append, stepNames] at later ⊢
    rw [names, later]

/-- **The compiles of a program**, in link order. A program compiled one module at a time has a
list of compiles, and when its units declare distinct symbols, each function's symbol means the
function in the program's meanings. The proof follows `Separate`: a new module's functions call
functions before them or imports, which are earlier modules' functions, and no name of the new
module is an earlier one's, so the earlier functions' meanings stay and `extendEnv_self` gives
the new ones. -/
theorem Separate.steps {toolchain : Toolchain} {meaning : Oracle → Core.Env}
    {units : List CompiledUnit} (separate : Separate toolchain meaning units) :
    ∃ steps, Steps toolchain meaning units steps ∧
      ((declaredSymbols units).Nodup → StepsMean toolchain.width meaning steps) := by
  induction separate with
  | empty =>
    exact ⟨[], ⟨fun _ _ found => (by cases found), rfl⟩,
      fun _ => ⟨fun _ _ member => (by cases member), fun _ member => (by cases member)⟩⟩
  | add imports module unit separate importsEarlier compiled ih =>
    rename_i meaning units
    obtain ⟨steps, ⟨compile, unitsAre⟩, mean⟩ := ih
    let step : CompileStep := { imports, module, unit }
    have compiledAll : ∀ s ∈ steps, Driver.compileUnit toolchain s.imports s.module = .ok s.unit :=
      fun s member => by
        obtain ⟨index, found⟩ := List.getElem?_of_mem member
        exact (compile index s found).1
    refine ⟨steps ++ [step], ⟨fun index s found => ?_, by simp [unitsAre, step]⟩,
      fun distinct => ?_⟩
    · -- the new compile is against declarations of the units before it
      rcases Nat.lt_or_ge index steps.length with lt | ge
      · rw [List.getElem?_append_left lt] at found
        rw [List.take_append_of_le_length (Nat.le_of_lt lt)]
        exact compile index s found
      · rw [List.getElem?_append_right ge] at found
        have atEnd : index - steps.length = 0 := by
          cases h : index - steps.length with
          | zero => rfl
          | succ _ => simp [h] at found
        rw [atEnd] at found
        simp only [List.getElem?_cons_zero, Option.some.injEq] at found
        subst found
        have taken : (steps ++ [step]).take index = steps := by
          rw [show index = steps.length by omega]
          exact List.take_append_length
        rw [taken, ← unitsAre]
        exact ⟨compiled, importsEarlier⟩
    · -- the new module's names are distinct and none is an earlier one
      have names := Driver.compileUnit_names compiled
      have earlierNames : declaredSymbols units = stepNames steps := by
        rw [unitsAre]; exact declaredSymbols_steps compiledAll
      have split : declaredSymbols (units ++ [unit]) =
          stepNames steps ++ module.fns.map (·.name) := by
        simp [declaredSymbols, CompiledUnit.exports, ← names, ← earlierNames]
      rw [split, List.nodup_append] at distinct
      obtain ⟨distinctEarlier, distinctModule, disjoint⟩ := distinct
      have known := mean (by rw [earlierNames]; exact distinctEarlier)
      have fresh : ∀ sym ∈ stepNames steps, sym ∉ module.fns.map (·.name) :=
        fun sym earlier mine => disjoint sym earlier sym mine rfl
      -- each function of the new module calls a function before it or an earlier module's
      have inOrder : CallsInOrder module.fns := by
        intro index fn found sym called
        rcases Driver.checkImports_callees
            (Driver.compileUnit_facts compiled).parts.choose_spec.2.1.importsOk index fn found
            sym called with before | ⟨decl, member, named⟩
        · exact Or.inl before
        · refine Or.inr (fresh sym ?_)
          rw [← earlierNames, declaredSymbols, ← named]
          exact List.mem_map_of_mem (importsEarlier decl member)
      have mine := fun (oracle : Oracle) =>
        extendEnv_self (width := toolchain.width) (oracle := oracle)
          (before := meaning oracle) distinctModule inOrder
      refine ⟨fun oracle s member fn fnMember => ?_, fun s member fn fnMember sym called => ?_⟩
      · simp only [List.mem_append, List.mem_singleton] at member
        rcases member with earlier | rfl
        · -- an earlier function keeps its meaning, and so do its callees
          have notMine : fn.name ∉ module.fns.map (·.name) :=
            fresh _ (List.mem_flatMap.mpr ⟨s, earlier, List.mem_map_of_mem fnMember⟩)
          show extendEnv _ _ _ module.fns fn.name = _
          rw [extendEnv_not_mem notMine, known.self oracle s earlier fn fnMember]
          refine (Core.Fn.meaning_congr fun sym called => ?_).symm
          exact (extendEnv_not_mem (fresh sym (known.callees s earlier fn fnMember sym called))).symm
        · exact mine oracle fn fnMember
      · simp only [stepNames, List.flatMap_append, List.mem_append]
        simp only [List.mem_append, List.mem_singleton] at member
        rcases member with earlier | rfl
        · exact Or.inl (known.callees s earlier fn fnMember sym called)
        · obtain ⟨index, found⟩ := List.getElem?_of_mem fnMember
          rcases Driver.checkImports_callees
              (Driver.compileUnit_facts compiled).parts.choose_spec.2.1.importsOk index fn found
              sym called with before | ⟨decl, declMember, named⟩
          · rw [List.map_take] at before
            exact Or.inr (List.mem_flatMap.mpr ⟨step, List.mem_singleton_self _,
              List.mem_of_mem_take before⟩)
          · have declared : sym ∈ declaredSymbols units := by
              rw [declaredSymbols, ← named]
              exact List.mem_map_of_mem (importsEarlier decl declMember)
            rw [earlierNames] at declared
            exact Or.inl (by simpa [stepNames] using declared)

/-! ## What the link checks -/

/-- What `linkUnits` checks of the units' symbols: each is declared by one unit, and each C
function a unit calls is declared by no unit and defined by the object of some unit. -/
theorem linkUnits_symbols {toolchain : Toolchain} {units : List CompiledUnit}
    {entry : ProgramEntry} {built : Build} (links : linkUnits toolchain units entry = .ok built) :
    (declaredSymbols units).Nodup ∧ ∀ unit ∈ units, ∀ sym ∈ unit.cImports,
      sym ∉ declaredSymbols units ∧ ∃ other ∈ units, sym ∈ other.object.definedGlobals := by
  have checked : checkSymbols units = .ok () := by
    simp only [linkUnits, bind, Except.bind] at links
    split at links; · cases links
    split at links; · cases links
    rename_i ok; exact ok
  unfold checkSymbols at checked
  by_cases distinct : (declaredSymbols units).Nodup
  · simp only [distinct, ↓reduceIte] at checked
    refine ⟨distinct, fun unit member sym imported => ?_⟩
    split at checked
    · rename_i none
      have := List.filterMap_eq_nil_iff.mp
        (List.flatMap_eq_nil_iff.mp none unit member) sym imported
      by_cases declared : sym ∈ declaredSymbols units
      · simp [declared] at this
      · refine ⟨declared, ?_⟩
        have notContained : (declaredSymbols units).contains sym = false := by simpa using declared
        simp only [notContained, Bool.false_eq_true, ↓reduceIte] at this
        simpa using this
    · cases checked
  · simp [distinct] at checked

/-- **A linked program of Millipede modules calls no C function.** When the units of a program's
compiles link, each unit lists no C function: a C function must be defined by some unit's object,
which defines only what the unit declares, and must be declared by no unit. -/
theorem Steps.noC {toolchain : Toolchain} {meaning : Oracle → Core.Env}
    {units : List CompiledUnit} {steps : List CompileStep}
    (compiles : Steps toolchain meaning units steps) {entry : ProgramEntry} {built : Build}
    (links : linkUnits toolchain units entry = .ok built) :
    ∀ step ∈ steps, step.unit.cImports = [] := by
  intro step member
  obtain ⟨-, resolved⟩ := linkUnits_symbols links
  cases imports : step.unit.cImports with
  | nil => rfl
  | cons sym rest =>
    exfalso
    have unitMember : step.unit ∈ units := by
      rw [compiles.units]; exact List.mem_map_of_mem member
    obtain ⟨notDeclared, other, otherMember, defined⟩ :=
      resolved step.unit unitMember sym (by rw [imports]; exact List.mem_cons_self)
    rw [compiles.units] at otherMember
    obtain ⟨otherStep, otherStepMember, rfl⟩ := List.mem_map.mp otherMember
    obtain ⟨index, found⟩ := List.getElem?_of_mem otherStepMember
    obtain ⟨decl, declMember, named⟩ :=
      Driver.compileUnit_defines (compiles.compile index otherStep found).1 sym defined
    apply notDeclared
    rw [declaredSymbols, ← named, compiles.units]
    exact List.mem_map_of_mem (List.mem_flatMap.mpr
      ⟨otherStep.unit, List.mem_map_of_mem otherStepMember, declMember⟩)

end Millipede.Link
