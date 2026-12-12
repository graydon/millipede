module

public import Millipede.Link.Realise
import Millipede.Object.LinkProofs

/-!
# The compile of one module builds its functions

`unitBuilt` proves that the compile of a concrete module, in a setting that places its code and
gives its symbols their declarations and meanings, has a `UnitBuild`: each of its functions is
compiled and placed as `FnBuild` says. The proof reads `Driver.compileUnit` one function at a
time. `fnBuild_at` gives the build of the function at one position of the module from what the
compile checked of it, and `exists_list` gathers the builds of all positions in order.

A function's stages are found by its position: the inliner, `lower` and the backend each map the
module's functions in order and keep their names, and the names are distinct, so the stages that
`Driver.compiledFn` finds by name are those at the function's position. `Compiled.at_` gives these
for every position, and `Compiled.rewritten_sig` gives from them the signature of each function of
the module after the Core passes.
-/

@[expose] public section

namespace Millipede.Link

open Millipede.Core
open Millipede.Driver (checkCodeCalls checkDataAlign checkPublishedCalls compiledFn declare
  CompiledFn UnitParts)

/-! ## What the setting places -/

/-- What the link and the loader give one module of a program: each function's code, as the
module's compile allocates it and the target selects and assembles it, patched where the program
places its symbols, is a piece of the program's code at its symbol's address, where no C entry
sits; each declaration of the unit and of the compile gives its symbol's signature, stack and
cost; and the machine's system calls are the toolchain's. This is proof-only evidence about the
module's own symbols and the declarations it is compiled against. -/
structure UnitPlaced {L : LinkTarget} (program : ProgramCode L) (step : CompileStep) : Prop where
  /-- each function's code is placed at its symbol's address, which the code's alignment
  divides -/
  code : ∀ parts : Driver.UnitParts L.toolchain,
    Driver.compileUnitParts L.toolchain step.imports step.module = .ok parts →
    ∀ allocated ∈ parts.allocated.fns, ∃ addr, program.symbolAddr allocated.name = some addr ∧
      L.cCall program.env addr = none ∧
      ∃ (instrs : List L.Instr) (asm : Backend.AsmOut) (bytes : List UInt8),
        L.kit.select allocated = .ok instrs ∧ L.assemble instrs = .ok asm ∧
        addr % L.codeAlign = 0 ∧ L.patch (program.placementAt addr) asm = some bytes ∧
        ⟨addr, bytes⟩ ∈ program.code
  /-- each declaration gives its symbol's signature, stack and cost -/
  decls : ∀ decl ∈ step.unit.interface.exports ++ step.imports,
    program.sigs decl.name = some decl.sig ∧ program.symbolStack decl.name = decl.stack ∧
      program.symbolCost decl.name = decl.bound
  /-- the machine's system calls are the toolchain's -/
  syscalls : L.syscalls program.env = L.toolchain.syscalls

/-- What the theorem of one module's compile assumes: the module is concrete, its functions have
distinct names, it compiles to its unit, the setting gives a C function the unit calls the stack the
compile charges it, and the setting places the module and gives its symbols and the bodies its
imports publish their meanings. The link gives each of these.
This is proof-only evidence. -/
structure UnitSetting {L : LinkTarget} (program : ProgramCode L) (step : CompileStep) : Prop where
  /-- the module defines no generic function and calls no instance -/
  concrete : Driver.concrete step.module = true
  /-- its functions have distinct names -/
  distinct : (step.module.fns.map (·.name)).Nodup
  /-- it compiles to its unit -/
  compiled : Driver.compileUnit L.toolchain step.imports step.module = .ok step.unit
  /-- a C function the unit calls has the stack of a call of C that its compile charges -/
  cStack : ∀ sym ∈ step.unit.cImports, program.symbolStack sym = Driver.cStack
  /-- the setting places the module -/
  placed : UnitPlaced program step
  /-- the setting gives the module's symbols their meanings -/
  means : UnitMeans program step

/-! ## Lists -/

/-- Two elements of a list whose keys are distinct are the same when their keys are. -/
theorem eq_of_key {α β : Type} {key : α → β} :
    ∀ {items : List α}, (items.map key).Nodup → ∀ {a b : α}, a ∈ items → b ∈ items →
      key a = key b → a = b
  | [], _, _, _, member, _, _ => by cases member
  | first :: rest, distinct, a, b, aIn, bIn, same => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at distinct
    simp only [List.mem_cons] at aIn bIn
    rcases aIn with rfl | aIn <;> rcases bIn with rfl | bIn
    · rfl
    · exact absurd same.symm (distinct.1 b bIn)
    · exact absurd same (distinct.1 a aIn)
    · exact eq_of_key distinct.2 aIn bIn same

/-- In a list whose keys are distinct, `find?` of a test that holds exactly at one element's key
finds that element. -/
theorem find?_key {α β : Type} {key : α → β} {test : α → Bool} {items : List α} {item : α}
    (distinct : (items.map key).Nodup) (member : item ∈ items)
    (holds : ∀ other, test other = true ↔ key other = key item) :
    items.find? test = some item := by
  cases found : items.find? test with
  | none =>
    have := List.find?_eq_none.mp found item member
    simp [(holds item).2 rfl] at this
  | some other =>
    rw [eq_of_key distinct (List.mem_of_find?_eq_some found) member
      ((holds other).1 (List.find?_some found))]

/-- A list with, at each position of `items`, an element that `rel` relates to the element there,
when `rel` relates some element to each. -/
theorem exists_list {α β : Type} :
    ∀ {items : List α} {rel : Nat → α → β → Prop},
      (∀ index item, items[index]? = some item → ∃ result, rel index item result) →
      ∃ results : List β, results.length = items.length ∧
        ∀ index item, items[index]? = some item →
          ∃ result, results[index]? = some result ∧ rel index item result
  | [], _, _ => ⟨[], rfl, fun _ _ found => by cases found⟩
  | first :: rest, rel, each => by
    obtain ⟨head, headRel⟩ := each 0 first rfl
    obtain ⟨tail, tailLength, tailRel⟩ := exists_list (rel := fun index => rel (index + 1))
      fun index item found => each (index + 1) item (by simpa using found)
    refine ⟨head :: tail, by simp [tailLength], fun index item found => ?_⟩
    cases index with
    | zero => simp_all
    | succ index => simpa using tailRel index item (by simpa using found)

/-! ## The passes keep names -/

/-- `lower` keeps a function's name. -/
theorem lowerFn_name {width : Width} {f : Fn} {flatFn : Flat.Fn}
    (lowered : Lower.lowerFn width f = .ok flatFn) : flatFn.name = f.name := by
  simp only [Lower.lowerFn, bind, Except.bind, pure, Except.pure] at lowered
  repeat' split at lowered
  all_goals simp_all [throw, throwThe, MonadExceptOf.throw]
  cases lowered
  rfl

/-- The backend keeps a function's name and the size of its data block. -/
theorem runFn_keeps {R : Type} [DecidableEq R] [Repr R] [Inhabited R] {conv : Backend.RegConv R}
    {fn : Lin.Fn Nat} {allocated : Lin.Fn (Lin.Loc R)}
    (ok : Backend.runFn conv fn = .ok allocated) :
    allocated.name = fn.name ∧ allocated.dataBytes = fn.dataBytes := by
  simp only [Backend.runFn, bind, Except.bind, pure, Except.pure] at ok
  split at ok; · cases ok
  split at ok; · cases ok
  rename_i allocatedOk
  split at ok; · cases ok
  cases ok
  simp only [Backend.checkAlloc, bind, Except.bind, pure, Except.pure] at allocatedOk
  repeat' split at allocatedOk
  all_goals simp_all [throw, throwThe, MonadExceptOf.throw]
  cases allocatedOk
  exact ⟨rfl, rfl⟩

/-! ## The checks of the module -/

/-- Each function of a module that passes `Check.module` passes the type checker with the
module's imports and the functions before it. -/
theorem check_module_at {width : Width} {m : Module} (checked : Check.module width m = .ok ()) :
    ∀ index f, m.fns[index]? = some f →
      Check.fn width (m.imports ++ (m.fns.take index).map fun g => (g.name, g.sig)) f = .ok () := by
  unfold Check.module at checked
  simp only [bind, Except.bind] at checked
  split at checked; · cases checked
  rename_i loop
  clear checked
  simp only [pure, Except.pure] at loop
  generalize m.imports = callable at loop ⊢
  generalize m.fns = fns at loop ⊢
  induction fns generalizing callable with
  | nil => intro _ _ found; cases found
  | cons first rest ih =>
    intro index f found
    simp only [List.forIn_cons, bind, Except.bind, pure, Except.pure] at loop
    split at loop; · cases loop
    rename_i firstOk
    split at firstOk; · cases firstOk
    rename_i firstOk'
    cases firstOk
    cases index with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at found
      subst found
      simpa using firstOk'
    | succ index =>
      have := ih _ loop index f (by simpa using found)
      simpa [List.take_succ_cons, List.append_assoc] using this

/-- Each function of a module that passes `Borrow.module` passes the borrow checker. -/
theorem borrow_module_fn {width : Width} {m : Module} (checked : Borrow.module width m = .ok ()) :
    ∀ f ∈ m.fns, Borrow.fn width f = .ok () := by
  unfold Borrow.module at checked
  generalize m.fns = fns at checked ⊢
  induction fns with
  | nil => intro _ member; cases member
  | cons first rest ih =>
    intro f member
    simp only [List.forM, bind, Except.bind] at checked
    split at checked; · cases checked
    rcases List.mem_cons.mp member with rfl | inRest
    · assumption
    · exact ih checked f inRest

/-- A function's calls pass `checkFnCalls` only when their signatures pass `checkCallSigs`. -/
theorem checkFnCalls_sigs {scope : Driver.CallScope} {fn : Fn}
    (checked : Driver.checkFnCalls scope fn = .ok ()) :
    Driver.checkCallSigs scope fn (Lower.callSites fn.body) = .ok () := by
  unfold Driver.checkFnCalls at checked
  split at checked
  · cases checked
  · exact checked

/-- Each call that passes `checkCallSigs` is made at the signature of a function or instance
before the function, or at the declaration's when the callee is none of those. -/
theorem checkCallSigs_mem {scope : Driver.CallScope} {fn : Fn} :
    ∀ {sites : List (String × Sig)}, Driver.checkCallSigs scope fn sites = .ok () →
      ∀ sym sig, (sym, sig) ∈ sites →
        ((scope.earlier.map fun f => (f.name, f.sig)) ++ scope.instances).lookup sym = some sig ∨
          ∃ decl, Decl.find? scope.imports sym = some decl ∧ decl.sig = sig
  | [], _, _, _, member => by cases member
  | (sym', sig') :: rest, checked, sym, sig, member => by
    simp only [Driver.checkCallSigs] at checked
    rcases List.mem_cons.mp member with same | inRest
    · cases same
      repeat' split at checked
      all_goals simp_all [bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
    · have restOk : Driver.checkCallSigs scope fn rest = .ok () := by
        repeat' split at checked
        all_goals simp_all [bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
      exact checkCallSigs_mem restOk sym sig inRest

/-- A symbol a list of functions gives a signature in `lookup` is one of the functions'. -/
theorem lookup_fns {sym : String} {sig : Sig} :
    ∀ {fns : List Fn}, (fns.map fun f => (f.name, f.sig)).lookup sym = some sig →
      ∃ f ∈ fns, f.name = sym ∧ f.sig = sig
  | [], found => by cases found
  | first :: rest, found => by
    simp only [List.map_cons, List.lookup_cons] at found
    split at found
    · rename_i same
      cases found
      exact ⟨first, List.mem_cons_self, by simp_all, rfl⟩
    · obtain ⟨f, member, named, signed⟩ := lookup_fns found
      exact ⟨f, List.mem_cons_of_mem _ member, named, signed⟩

/-- The code that passes `checkCodeCalls` for a target of Linux calls only the functions its term
calls, of Millipede or of C. -/
theorem checkCodeCalls_linux {L : LinkTarget} {core : Fn} {code : List (Lin.Instr (Lin.Loc L.Reg))}
    (checked : checkCodeCalls L.toolchain core code = .ok ()) :
    ∀ sym ∈ Backend.callSyms code,
      sym ∈ core.body.callees ∨ sym ∈ (Lower.externSites core.body).map (·.1) := by
  intro sym member
  have services : L.toolchain.os.serviceCalls = none := rfl
  simp only [checkCodeCalls, services, Option.getD_none, List.map_nil] at checked
  split at checked
  · cases checked
  · rename_i none
    have := List.find?_eq_none.mp none sym member
    simp only [List.contains_nil, Bool.or_false, Bool.not_eq_true', Bool.or_eq_false_iff,
      List.any_eq_false, beq_iff_eq] at this
    grind [List.contains_iff_mem]

/-- Each function a body that an import publishes calls is declared by an import, when the
imports pass `checkPublishedCalls`. -/
theorem checkPublishedCalls_mem {imports : List Decl}
    (checked : checkPublishedCalls imports = .ok ()) :
    ∀ decl ∈ imports, ∀ body, decl.inlineBody = some body →
      ∀ sym ∈ body.body.callees, ∃ other ∈ imports, other.name = sym := by
  intro decl member body published sym called
  unfold checkPublishedCalls at checked
  split at checked
  · cases checked
  · rename_i none
    have := List.find?_eq_none.mp none sym
      (List.mem_flatMap.mpr ⟨body, List.mem_filterMap.mpr ⟨decl, member, published⟩, called⟩)
    simpa using this

/-- Each function of a Flat module that passes `checkDataAlign` needs an alignment of its data
block that divides 16. -/
theorem checkDataAlign_mem {flatModule : Flat.Module}
    (checked : checkDataAlign flatModule = .ok ()) :
    ∀ fn ∈ flatModule.fns, 16 % fn.dataAlign = 0 := by
  intro fn member
  unfold checkDataAlign at checked
  split at checked
  · cases checked
  · rename_i none
    have := List.find?_eq_none.mp none fn member
    simpa using this

/-- `lower` lowers each function of a module on its own. -/
theorem lower_fns {width : Width} {module : Module} {flatModule : Flat.Module}
    (lowered : Lower.lower width module = .ok flatModule) :
    module.fns.mapM (Lower.lowerFn width) = .ok flatModule.fns := by
  simp only [Lower.lower, bind, Except.bind, pure, Except.pure] at lowered
  split at lowered
  · cases lowered
  · cases lowered
    assumption

/-! ## Declarations -/

/-- What `declareFns` gives the function at each position of a list none of which is generic:
its compiled form and the declaration at that position, computed against the declarations before
it. -/
theorem declareFns_at {toolchain : Toolchain} {scope : Driver.DeclScope toolchain} :
    ∀ {known : Driver.KnownDecls} {fns : List Fn} {decls : List Decl},
      (∀ fn ∈ fns, fn.params.isEmpty = true) →
      Driver.declareFns toolchain scope known fns = .ok decls →
      ∀ index src, fns[index]? = some src → ∃ (fn : CompiledFn toolchain) (decl : Decl),
        compiledFn toolchain scope.parts src = .ok fn ∧ decls[index]? = some decl ∧
          declare toolchain (known.exports ++ decls.take index ++ scope.imports ++ known.instances)
            fn = .ok decl
  | _, [], _, _, _, _, _, found => by cases found
  | known, published :: rest, decls, concrete, declared, index, src, found => by
    simp only [Driver.declareFns, concrete published List.mem_cons_self, ↓reduceIte, bind,
      Except.bind] at declared
    split at declared; · cases declared
    rename_i fn fnOk
    split at declared; · cases declared
    rename_i decl declOk
    split at declared; · cases declared
    rename_i later laterOk
    simp only [pure, Except.pure, Except.ok.injEq] at declared
    subst declared
    cases index with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at found
      subst found
      exact ⟨fn, decl, fnOk, rfl, by simpa using Driver.stage_ok declOk⟩
    | succ index =>
      obtain ⟨fn', decl', fnOk', found', declOk'⟩ :=
        declareFns_at (fun g member => concrete g (List.mem_cons_of_mem _ member)) laterOk index
          src (by simpa using found)
      exact ⟨fn', decl', fnOk', by simpa using found', by simpa [List.append_assoc] using declOk'⟩

/-- The stack a declaration gives a function is its frame and the largest stack that the
declarations before it give the functions its code calls, `cStack` for a function without one. -/
theorem declare_stack {toolchain : Toolchain} {known : List Decl} {fn : CompiledFn toolchain}
    {decl : Decl} (declared : declare toolchain known fn = .ok decl) :
    decl.stack = toolchain.frameBytes fn.allocated +
      ((Backend.callSyms fn.allocated.code).map fun sym =>
        ((Decl.find? known sym).map (·.stack)).getD Driver.cStack).foldr max 0 := by
  simp only [declare, bind, Except.bind, pure, Except.pure] at declared
  split at declared; · cases declared
  rename_i bounds boundsOk
  have stack : decl.stack = bounds.stack := by cases declared; rfl
  simp only [Driver.bounds, bind, Except.bind, pure, Except.pure] at boundsOk
  split at boundsOk; · cases boundsOk
  cases boundsOk
  simp only [stack, List.map_map]
  rfl

/-- The stack a call of selected code needs is its frame and the largest stack that the
placement gives the functions it calls. -/
theorem stackNeed_callSyms (L : LinkTarget) (placement : Backend.Placement)
    (fn : Lin.Fn (Lin.Loc L.Reg)) :
    L.stackNeed placement fn = (L.frameOf fn).stackBytes +
      ((Backend.callSyms fn.code).map placement.symbolStack).foldr max 0 := by
  simp only [Backend.SelTarget.stackNeed, Nat.add_left_cancel_iff]
  generalize fn.code = code
  induction code with
  | nil => rfl
  | cons instr rest ih => cases instr <;> simp_all [Backend.callSyms]

/-- The data block of selected code, entered below a caller whose stack pointer is a multiple of
16, starts at a multiple of any alignment that divides 16. -/
theorem dataAddrAt_aligned {L : LinkTarget} (frame : Backend.Frame L.Reg) {sp : BitVec 64}
    (aligned : (sp.toNat + L.retBytes) % 16 = 0)
    {align : Nat} (divides : 16 % align = 0) : L.dataAddrAt frame sp % align = 0 := by
  have stack := Backend.Frame.stackBytes_aligned frame
  have data : frame.dataOffset % 16 = 0 := by
    simp only [Backend.Frame.dataOffset, Backend.roundUp16]; omega
  have sixteen : L.dataAddrAt frame sp % 16 = 0 := by
    simp only [Backend.SelTarget.dataAddrAt]; omega
  exact Nat.mod_eq_zero_of_dvd
    (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero divides) (Nat.dvd_of_mod_eq_zero sixteen))

/-! ## The module's compile -/

variable {L : LinkTarget} {program : ProgramCode L} {step : CompileStep}

/-- The functions of a concrete module are not generic. -/
theorem UnitSetting.fnsConcrete (setting : UnitSetting program step) :
    ∀ f ∈ step.module.fns, f.params.isEmpty = true := by
  have concrete := setting.concrete
  simp only [Driver.concrete, Bool.and_eq_true, List.all_eq_true] at concrete
  exact concrete.2

/-- The declarations a function of a module is declared against give their symbols' stacks and
costs. -/
theorem UnitSetting.known_decl (setting : UnitSetting program step) {index : Nat} {sym : String}
    {d : Decl}
    (found : Decl.find? (step.unit.interface.exports.take index ++ step.imports) sym = some d) :
    d.name = sym ∧ program.symbolStack sym = d.stack ∧ program.symbolCost sym = d.bound := by
  have named : d.name = sym := by simpa using List.find?_some found
  have member := List.mem_of_find?_eq_some found
  have decls := setting.placed.decls d (by
    rcases List.mem_append.mp member with early | imported
    · exact List.mem_append_left _ (List.mem_of_mem_take early)
    · exact List.mem_append_right _ imported)
  rw [named] at decls
  exact ⟨named, decls.2⟩

/-- A function of the module before a position or a declaration of the compile has a declaration
among those the function at the position is declared against. -/
theorem UnitSetting.known_of (setting : UnitSetting program step) {index : Nat} {sym : String}
    (defined : sym ∈ (step.module.fns.take index).map (·.name) ∨
      ∃ decl ∈ step.imports, decl.name = sym) :
    ∃ d, Decl.find? (step.unit.interface.exports.take index ++ step.imports) sym = some d := by
  suffices ∃ d ∈ step.unit.interface.exports.take index ++ step.imports, d.name = sym by
    obtain ⟨d, member, named⟩ := this
    cases found : Decl.find? (step.unit.interface.exports.take index ++ step.imports) sym with
    | some d' => exact ⟨d', rfl⟩
    | none =>
      have := List.find?_eq_none.mp found d member
      simp [named] at this
  rcases defined with early | ⟨decl, imported, named⟩
  · rw [List.map_take, ← Driver.compileUnit_names setting.concrete setting.compiled,
      ← List.map_take] at early
    obtain ⟨d, member, named⟩ := List.mem_map.mp early
    exact ⟨d, List.mem_append_left _ member, named⟩
  · exact ⟨decl, List.mem_append_right _ imported, named⟩

/-- The inliner's output from the function `f` at position `index` of a module's functions
`fns`, from the bodies the imports publish and the `inline` functions before it. -/
def inlinedAt (imports : List Decl) (fns : List Fn) (index : Nat) (f : Fn) : Fn :=
  { f with body := Inline.inlineExp (Inline.visible imports (fns.take index)) f.body }

/-- The inliner's output from a module's functions. -/
def inlined (imports : List Decl) (fns : List Fn) : List Fn :=
  fns.mapIdx (inlinedAt imports fns)

/-- The inliner keeps the names of a module's functions. -/
theorem inlined_names (imports : List Decl) (fns : List Fn) :
    (inlined imports fns).map (·.name) = fns.map (·.name) := by
  apply List.ext_getElem?
  intro index
  simp only [inlined, List.getElem?_map, List.getElem?_mapIdx]
  cases fns[index]? <;> rfl

/-- What the compile of a concrete module gives as a whole: the compile up to its object, what it
checked, the declarations of its functions in order, and its functions after the Core passes.
This is proof-only evidence. -/
structure Compiled {L : LinkTarget} (step : CompileStep) (parts : UnitParts L.toolchain) : Prop where
  /-- the compile up to the object gives `parts` -/
  partsOk : Driver.compileUnitParts L.toolchain step.imports step.module = .ok parts
  /-- what the compile checked -/
  facts : Driver.PartsFacts L.toolchain step.imports step.module parts
  /-- the declarations of the module's functions -/
  declared : Driver.declareFns L.toolchain ⟨parts, step.imports, step.module⟩ ⟨[], []⟩
    step.module.fns = .ok step.unit.interface.exports
  /-- the module's functions after the Core passes -/
  rewritten : parts.rewritten.fns = inlined step.imports step.module.fns

/-- The compile of a concrete module gives it as `Compiled` says. -/
theorem UnitSetting.compiledParts (setting : UnitSetting program step) :
    ∃ parts : UnitParts L.toolchain, Compiled step parts := by
  obtain ⟨parts, partsOk, facts, -, -, instances, instancesOk, declared⟩ :=
    (Driver.compileUnit_facts setting.compiled).parts
  rw [Driver.importedInstances_concrete setting.concrete] at instancesOk
  cases instancesOk
  refine ⟨parts, partsOk, facts, declared, ?_⟩
  rw [facts.rewritten]
  simp only [Inline.module, Driver.concreteModule, inlined,
    List.filter_eq_self.mpr setting.fnsConcrete]
  rfl

namespace Compiled

variable {parts : UnitParts L.toolchain}

/-- The functions of a module after the Core passes have distinct names. -/
theorem distinct (setting : UnitSetting program step) (compiled : Compiled step parts) :
    (parts.rewritten.fns.map (·.name)).Nodup := by
  rw [compiled.rewritten, inlined_names]
  exact setting.distinct

/-- The function at one position of a module as its compile gives it: its definition, its
compiled form, whose term after the Core passes is the inliner's output from it, and its
declaration, which is the unit's at that position and computed against the declarations before
it and the imports. This is a mix: the first three fields are data, the rest proofs. -/
structure At (step : CompileStep) (parts : UnitParts L.toolchain) (index : Nat) where
  /-- the function as its module defines it -/
  src : Fn
  /-- its compiled form -/
  fn : CompiledFn L.toolchain
  /-- its declaration -/
  decl : Decl
  /-- it is the module's function at the position -/
  found : step.module.fns[index]? = some src
  /-- the compile gives its compiled form -/
  compiled : compiledFn L.toolchain parts src = .ok fn
  /-- its declaration is the unit's at the position -/
  exported : step.unit.interface.exports[index]? = some decl
  /-- its declaration is computed against the declarations before it and the imports -/
  declared :
    declare L.toolchain (step.unit.interface.exports.take index ++ step.imports) fn =
      .ok decl
  /-- its term after the Core passes is the inliner's output from it -/
  core : fn.core = inlinedAt step.imports step.module.fns index src

/-- The compile gives the function at each position of a concrete module as `At` says. -/
theorem at_ (setting : UnitSetting program step) (compiled : Compiled step parts) {index : Nat}
    {src : Fn} (found : step.module.fns[index]? = some src) :
    ∃ fnAt : At step parts index, fnAt.src = src := by
  obtain ⟨fn, decl, fnOk, exported, declOk⟩ :=
    declareFns_at setting.fnsConcrete compiled.declared index src found
  have core : fn.core = inlinedAt step.imports step.module.fns index src := by
    have rewrittenAt : parts.rewritten.fns[index]? =
        some (inlinedAt step.imports step.module.fns index src) := by
      simp [compiled.rewritten, inlined, List.getElem?_mapIdx, found]
    have := find?_key (compiled.distinct setting) (List.mem_of_getElem? rewrittenAt)
      (test := (·.name == src.name)) (fun other => by simp [inlinedAt])
    rw [(Driver.compiledFn_facts fnOk).core] at this
    exact Option.some.inj this
  exact ⟨⟨src, fn, decl, found, fnOk, exported, by simpa using declOk, core⟩, rfl⟩

/-- Each function of a module after the Core passes has its signature in the setting. -/
theorem rewritten_sig (setting : UnitSetting program step) (compiled : Compiled step parts) :
    ∀ g ∈ parts.rewritten.fns, program.sigs g.name = some g.sig := by
  intro g member
  obtain ⟨index, found⟩ := List.getElem?_of_mem member
  rw [compiled.rewritten, inlined, List.getElem?_mapIdx] at found
  cases srcFound : step.module.fns[index]? with
  | none => simp [srcFound] at found
  | some src =>
    simp only [srcFound, Option.map_some, Option.some.injEq] at found
    obtain ⟨fnAt, rfl⟩ := compiled.at_ setting srcFound
    obtain ⟨named, signed, -⟩ := Driver.declare_name fnAt.declared
    have decls := setting.placed.decls fnAt.decl
      (List.mem_append_left _ (List.mem_of_getElem? fnAt.exported))
    rw [named, signed, fnAt.core, found] at decls
    exact decls.1

/-- The calls of the function at a position of a module, after the Core passes, pass
`checkFnCalls` against the functions before it and the imports. -/
theorem recheck (setting : UnitSetting program step) (compiled : Compiled step parts) {index : Nat}
    (fnAt : At step parts index) :
    Driver.checkFnCalls ⟨step.imports, parts.rewritten, parts.rewritten.fns.take index, []⟩
      fnAt.fn.core = .ok () := by
  have calls :=
    compiled.facts.recheckedCalls [] (Driver.importedInstances_concrete setting.concrete)
  have own : Driver.ownInstances step.imports step.module = [] := by
    have concrete := setting.concrete
    simp only [Driver.concrete, Bool.and_eq_true, List.isEmpty_iff] at concrete
    simp [Driver.ownInstances, concrete.1]
  rw [own, List.append_nil] at calls
  have concrete : ∀ g ∈ parts.rewritten.fns, g.params.isEmpty = true := by
    intro g member
    rw [compiled.rewritten] at member
    obtain ⟨index', found⟩ := List.getElem?_of_mem member
    simp only [inlined, List.getElem?_mapIdx] at found
    cases srcFound : step.module.fns[index']? with
    | none => simp [srcFound] at found
    | some src =>
      simp only [srcFound, Option.map_some, Option.some.injEq] at found
      rw [← found]
      exact setting.fnsConcrete src (List.mem_of_getElem? srcFound)
  have coreAt : parts.rewritten.fns[index]? = some fnAt.fn.core := by
    simp [compiled.rewritten, inlined, List.getElem?_mapIdx, fnAt.found, fnAt.core]
  simpa using Driver.checkFnsCalls_at concrete calls index fnAt.fn.core coreAt

/-- Each function the function at a position of a module calls after the Core passes is a
function of the module before it or a declaration of the compile. -/
theorem core_callees (setting : UnitSetting program step) (compiled : Compiled step parts)
    {index : Nat} (fnAt : At step parts index) :
    ∀ sym ∈ fnAt.fn.core.body.callees,
      sym ∈ (step.module.fns.take index).map (·.name) ∨ ∃ decl ∈ step.imports, decl.name = sym := by
  intro sym member
  have defines := Driver.checkFnCalls_defines (compiled.recheck setting fnAt) member
  simp only [Driver.CallScope.defines, Bool.or_eq_true, List.any_eq_true, beq_iff_eq,
    List.not_mem_nil, false_and, exists_false, or_false] at defines
  rcases defines with ⟨g, early, named⟩ | ⟨decl, imported, named⟩
  · left
    rw [List.map_take, ← inlined_names step.imports, ← compiled.rewritten, ← List.map_take]
    exact List.mem_map.mpr ⟨g, early, named⟩
  · exact Or.inr ⟨decl, imported, named⟩

end Compiled

/-! ## One function -/

/-- The module a concrete module is compiled as has the module's functions. -/
theorem UnitSetting.concreteFns (setting : UnitSetting program step) :
    (Driver.concreteModule step.imports step.module).fns = step.module.fns :=
  List.filter_eq_self.mpr setting.fnsConcrete

/-- The signatures the function at a position of a module is checked with: the imports and the
functions before it. -/
def callableAt (step : CompileStep) (index : Nat) : List (String × Sig) :=
  (Driver.concreteModule step.imports step.module).imports ++
    (step.module.fns.take index).map fun g => (g.name, g.sig)

/-- The function at a position of a concrete module passes the checks, with the imports and the
functions before it. -/
theorem UnitSetting.checked (setting : UnitSetting program step)
    {parts : UnitParts L.toolchain} (compiled : Compiled step parts) {index : Nat} {f : Fn}
    (found : step.module.fns[index]? = some f) :
    Inline.checked .w64 (callableAt step index) f := by
  have types := check_module_at compiled.facts.checked.1 index f
    (by rw [setting.concreteFns]; exact found)
  have borrows := borrow_module_fn compiled.facts.checked.2 f
    (by rw [setting.concreteFns]; exact List.mem_of_getElem? found)
  rw [setting.concreteFns] at types
  exact ⟨types, borrows⟩

/-- Each function a function of a concrete module calls, as the module defines it, is a function
before it or a declaration of the compile. -/
theorem UnitSetting.src_callees (setting : UnitSetting program step)
    {parts : UnitParts L.toolchain} (compiled : Compiled step parts) {index : Nat} {f : Fn}
    (found : step.module.fns[index]? = some f) :
    ∀ sym ∈ f.body.callees,
      sym ∈ (step.module.fns.take index).map (·.name) ∨ ∃ decl ∈ step.imports, decl.name = sym := by
  obtain ⟨instances, instancesOk, importsOk⟩ := compiled.facts.importsOk
  rw [Driver.importedInstances_concrete setting.concrete] at instancesOk
  cases instancesOk
  simpa using Driver.checkImports_callees setting.concrete importsOk index f found

/-- Each `inline` function the inliner may substitute into the function at a position of a
module is a body an import publishes or a function of the module before it. -/
theorem visible_cases {imports : List Decl} {fns : List Fn} {index : Nat} {g : Fn}
    (member : g ∈ Inline.visible imports (fns.take index)) :
    (∃ decl ∈ imports, decl.inlineBody = some g) ∨ ∃ earlier < index, fns[earlier]? = some g := by
  rcases List.mem_append.mp member with published | early
  · exact Or.inl (List.mem_filterMap.mp published)
  · obtain ⟨earlier, lt, found⟩ := List.mem_take_iff_getElem.mp (List.mem_filter.mp early).1
    exact Or.inr ⟨earlier, by omega, by simp [← found]⟩

/-- What the build of the function at one position of a module gives `UnitBuild`: it is the
module's function there, it was inlined from the bodies before it, its term after the Core passes
is the module's, and its body calls only functions before it and declarations of the compile. This
is proof-only evidence. -/
structure FnBuild.At (fn : FnBuild program) (step : CompileStep)
    (parts : UnitParts L.toolchain) (index : Nat) : Prop where
  /-- it is the module's function at the position -/
  src : step.module.fns[index]? = some fn.src
  /-- the inliner saw the bodies before it -/
  inlinable : fn.inlinable = Inline.visible step.imports (step.module.fns.take index)
  /-- its term after the Core passes is the module's -/
  core : fn.core ∈ parts.rewritten.fns
  /-- its body calls only functions before it and declarations of the compile -/
  calls : ∀ sym ∈ fn.sourceCalls,
    sym ∈ (step.module.fns.take index).map (·.name) ∨ ∃ decl ∈ step.imports, decl.name = sym

/-- **The build of one function of a module.** The function at a position of a concrete module
has a `FnBuild`, read off its compile: its stages are found by its position, its code is placed
where the setting places its symbol, and its declaration is the unit's at the position. -/
theorem fnBuild_at (setting : UnitSetting program step) {parts : UnitParts L.toolchain}
    (compiled : Compiled step parts) {index : Nat} (fnAt : Compiled.At step parts index) :
    ∃ fn : FnBuild program, fn.src = fnAt.src ∧ fn.At step parts index := by
  have facts := Driver.compiledFn_facts fnAt.compiled
  have coreAt : parts.rewritten.fns[index]? = some fnAt.fn.core := by
    simp [compiled.rewritten, inlined, List.getElem?_mapIdx, fnAt.found, fnAt.core]
  have coreMem := List.mem_of_getElem? coreAt
  have coreName : fnAt.fn.core.name = fnAt.src.name := by rw [fnAt.core]; rfl
  -- the code was allocated from the Flat function that `lower` gave the term
  obtain ⟨flatModule, lowered, aligned, allocatedOk⟩ := compiled.facts.lowered
  obtain ⟨-, -, length, run⟩ := Backend.run_ok allocatedOk
  have allocatedMem := List.mem_of_find?_eq_some facts.allocated
  have allocatedName : fnAt.fn.allocated.name = fnAt.src.name := by
    simpa using List.find?_some facts.allocated
  obtain ⟨position, allocatedAt⟩ := List.getElem?_of_mem allocatedMem
  have lt : position < (linearize flatModule).fns.length := by
    rw [← length]; exact (List.getElem?_eq_some_iff.mp allocatedAt).1
  simp only [linearize, List.length_map] at lt
  have flatAt : flatModule.fns[position]? = some flatModule.fns[position] := by simp [lt]
  obtain ⟨allocated, allocatedAt', runOk⟩ :=
    run position (Linearize.fn flatModule.fns[position]) (by simp [linearize, flatAt])
  obtain rfl : fnAt.fn.allocated = allocated :=
    Option.some.inj (allocatedAt.symm.trans allocatedAt')
  have flatMem := List.mem_of_getElem? flatAt
  obtain ⟨g, gMem, gLowered⟩ := Linker.mapM_ok_result (lower_fns lowered) _ flatMem
  have gIsCore : g = fnAt.fn.core := by
    refine eq_of_key (compiled.distinct setting) gMem coreMem ?_
    rw [← lowerFn_name gLowered, coreName, ← allocatedName, (runFn_keeps runOk).1]
    rfl
  subst gIsCore
  -- the setting places the code and gives the declarations
  obtain ⟨addr, addrOk, noCEntry, instrs, asm, bytes, selected, assembled, aligned', patched,
      piece⟩ :=
    setting.placed.code parts compiled.partsOk _ allocatedMem
  obtain ⟨declName, declSig, -⟩ := Driver.declare_name fnAt.declared
  have declFacts := setting.placed.decls fnAt.decl
    (List.mem_append_left _ (List.mem_of_getElem? fnAt.exported))
  rw [declName, coreName] at declFacts
  -- each function the code calls is before it in the module or a declaration of the compile
  have codeCallees : ∀ sym ∈ Backend.callSyms fnAt.fn.allocated.code,
      (sym ∈ (step.module.fns.take index).map (·.name) ∨ ∃ decl ∈ step.imports, decl.name = sym) ∨
        sym ∈ step.unit.cImports := by
    intro sym member
    rcases checkCodeCalls_linux facts.calls sym member with called | extern
    · exact Or.inl (compiled.core_callees setting fnAt sym called)
    · exact Or.inr (Driver.compileUnit_externs setting.compiled compiled.partsOk coreMem extern)
  refine ⟨{ src := fnAt.src, core := fnAt.fn.core, flatFn := flatModule.fns[position],
            allocated := fnAt.fn.allocated, addr,
            inlinable := Inline.visible step.imports (step.module.fns.take index),
            callable := callableAt step index, decl := fnAt.decl,
            known := step.unit.interface.exports.take index ++ step.imports,
            placed := allocatedName ▸ addrOk, noCEntry,
            sig := by have := declFacts.1; rwa [declSig, fnAt.core] at this,
            inlined := fnAt.core, envMeans := ?_, inlinableChecked := ?_,
            fnChecked := setting.checked compiled fnAt.found, lowered := gLowered,
            compiled := ⟨runOk, instrs, asm, bytes, selected, assembled, aligned', patched, piece⟩,
            dataAligned := fun sp spAligned => dataAddrAt_aligned _ spAligned
              (checkDataAlign_mem aligned _ flatMem),
            dataFits := by
              show flatModule.fns[position].dataBytes ≤ fnAt.fn.allocated.dataBytes
              rw [(runFn_keeps runOk).2]; exact Nat.le_refl _,
            callSigs := ?_, stack := ?_, declared := ?_,
            codeLength := facts.model ▸ facts.codeLength, cost := declFacts.2.2,
            knownCost := fun sym d found => (setting.known_decl found).2.2,
            codeCalls := checkCodeCalls_linux facts.calls }, rfl, ?_⟩
  · -- each `inline` function it calls means its body
    intro g isCallee
    rcases visible_cases (List.mem_filter.mp isCallee).1 with ⟨decl, imported, published⟩ |
      ⟨earlier, -, found⟩
    · exact setting.means.published decl imported g published
    · exact setting.means.own g (List.mem_of_getElem? found)
  · -- each `inline` function it calls passes the checks
    intro g isCallee
    rcases visible_cases (List.mem_filter.mp isCallee).1 with ⟨decl, imported, published⟩ |
      ⟨earlier, -, found⟩
    · exact ⟨_, (Driver.recheckFn_ok (Driver.recheckFns_mem compiled.facts.published g
        (List.mem_filterMap.mpr ⟨decl, imported, published⟩))).1⟩
    · exact ⟨_, setting.checked compiled found⟩
  · -- each call is made at its callee's signature
    intro sym sig member
    have sigs :=
      checkCallSigs_mem (checkFnCalls_sigs (compiled.recheck setting fnAt)) sym sig member
    simp only [List.append_nil] at sigs
    rcases sigs with own | ⟨d, found, signed⟩
    · obtain ⟨g, early, named, signed⟩ := lookup_fns own
      have := compiled.rewritten_sig setting g (List.mem_of_mem_take early)
      rwa [named, signed] at this
    · have named : d.name = sym := by simpa using List.find?_some found
      have := (setting.placed.decls d (List.mem_append_right _ (List.mem_of_find?_eq_some found))).1
      rwa [named, signed] at this
  · -- the stack its code needs is its declaration's
    refine (stackNeed_callSyms L (program.placementAt addr) fnAt.fn.allocated).trans
      (Eq.trans ?_ (declFacts.2.1.trans (declare_stack fnAt.declared)).symm)
    refine congrArg (_ + ·) (congrArg (List.foldr max 0) (List.map_congr_left fun sym member => ?_))
    rcases codeCallees sym member with defined | extern
    · obtain ⟨d, found⟩ := setting.known_of defined
      rw [found]
      exact (setting.known_decl found).2.1
    · cases found : Decl.find? (step.unit.interface.exports.take index ++ step.imports) sym with
      | some d => simpa [found] using (setting.known_decl found).2.1
      | none => simpa [found] using setting.cStack sym extern
  · -- its declaration is computed from its code
    have declared := fnAt.declared
    rw [show fnAt.fn = ⟨fnAt.fn.published, fnAt.fn.core, fnAt.fn.model, fnAt.fn.allocated⟩ from rfl,
      facts.published, facts.model] at declared
    exact declared
  · -- what `UnitBuild` asks of it
    refine ⟨fnAt.found, rfl, coreMem, fun sym member => ?_⟩
    simp only [FnBuild.sourceCalls, List.mem_append, List.mem_flatMap] at member
    rcases member with called | called | ⟨g, isCallee, called⟩
    · exact compiled.core_callees setting fnAt sym called
    · exact setting.src_callees compiled fnAt.found sym called
    · rcases visible_cases (List.mem_filter.mp isCallee).1 with ⟨decl, imported, published⟩ |
        ⟨earlier, before, found⟩
      · exact Or.inr (checkPublishedCalls_mem compiled.facts.publishedCalls decl imported g
          published sym called)
      · rcases setting.src_callees compiled found sym called with early | imported
        · exact Or.inl (List.map_subset _ (List.take_subset_take_left _ (by omega)) early)
        · exact Or.inr imported

/-! ## The module -/

/-- **The compile of a module builds its functions.** A concrete module whose functions have
distinct names and that compiles to a unit, in a setting that places it, gives the C functions it
calls the stack the compile charges them, and gives its symbols and the bodies its imports publish
their meanings, has a `UnitBuild` of that compile. The build of each function is `fnBuild_at`, and
`exists_list` gathers them in order. -/
theorem unitBuilt (setting : UnitSetting program step) :
    ∃ unit : UnitBuild program, unit.step = step := by
  obtain ⟨parts, compiled⟩ := setting.compiledParts
  obtain ⟨fns, length, each⟩ := exists_list (items := step.module.fns)
    (rel := fun index _ (fn : FnBuild program) => fn.At step parts index)
    fun index src found => by
      obtain ⟨fnAt, rfl⟩ := compiled.at_ setting found
      obtain ⟨fn, -, built⟩ := fnBuild_at setting compiled fnAt
      exact ⟨fn, built⟩
  -- the build at each position is the one `fnBuild_at` gives
  have atOf : ∀ index (fn : FnBuild program), fns[index]? = some fn → fn.At step parts index := by
    intro index fn found
    have lt : index < step.module.fns.length := length ▸ (List.getElem?_eq_some_iff.mp found).1
    obtain ⟨fn', found', built⟩ := each index _ (List.getElem?_eq_getElem lt)
    rw [found] at found'
    cases found'
    exact built
  have srcs : fns.map (·.src) = step.module.fns := by
    apply List.ext_getElem?
    intro index
    rw [List.getElem?_map]
    cases found : fns[index]? with
    | none =>
      have : step.module.fns.length ≤ index := length ▸ List.getElem?_eq_none_iff.mp found
      simp [List.getElem?_eq_none this]
    | some fn => exact (atOf index fn found).src.symm
  refine ⟨{ step, parts, partsOk := compiled.partsOk, fns,
            srcs := by rw [srcs, List.filter_eq_self.mpr setting.fnsConcrete],
            cores := fun fn member => by
              obtain ⟨index, found⟩ := List.getElem?_of_mem member
              exact (atOf index fn found).core,
            calls := fun index fn found sym member => ?_,
            inlinable := fun index fn found => by
              rw [(atOf index fn found).inlinable, List.map_take, srcs] }, rfl⟩
  rcases (atOf index fn found).calls sym member with early | imported
  · left
    rw [← srcs, ← List.map_take, List.map_map] at early
    obtain ⟨f, fMember, named⟩ := List.mem_map.mp early
    obtain ⟨earlier, lt, at_⟩ := List.mem_take_iff_getElem.mp fMember
    exact ⟨earlier, by omega, by rw [List.getElem?_eq_getElem (by omega), at_]; simpa using named⟩
  · exact Or.inr imported

end Millipede.Link
