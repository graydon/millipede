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

namespace Millipede.Link

open Millipede.Core
open Millipede.Driver (checkCodeCalls checkDataAlign checkPublishedCalls compiledFn declare
  CompiledFn UnitParts DeclCovers)

/-! ## What the setting places -/

/-- What the link and the loader give one module of a program: each function's code, as the
module's compile allocates it and the target selects and assembles it, patched where the program
places its symbols, is a piece of the program's code at its symbol's address, where no C entry
sits; each declaration of the unit and of the compile gives its symbol's signature, stack and
cost; and the machine's system calls are the toolchain's. This is proof-only evidence about the
module's own symbols and the declarations it is compiled against. -/
public structure UnitPlaced {L : LinkTarget} (program : ProgramCode L) (step : CompileStep) :
    Prop where
  /-- each function's code is placed at its symbol's address, which the code's alignment
  divides -/
  code :
    ∀ parts : Driver.UnitParts L.toolchain,
      Driver.compileUnitParts L.toolchain step.imports step.module = .ok parts →
        ∀ allocated ∈ parts.allocated.fns,
          ∃ addr,
            program.symbolAddr allocated.name = some addr ∧
              L.cCall program.env addr = none ∧
              ∃ (instrs : List L.Instr) (asm : Backend.AsmOut) (bytes : List UInt8),
                L.kit.select allocated = .ok instrs ∧
                  L.assemble instrs = .ok asm ∧
                  addr % L.codeAlign = 0 ∧
                  L.patch (program.placementAt addr) asm = some bytes ∧ ⟨addr, bytes⟩ ∈ program.code
  /-- each declaration gives its symbol's signature, stack and cost -/
  decls :
    ∀ decl ∈ step.unit.interface.exports ++ step.known,
      program.sigs decl.name = some decl.sig ∧
        program.symbolStack decl.name = decl.stack ∧
        program.symbolCost decl.name = decl.bound ∧ program.symbolSized decl.name = decl.sizeCost
  /-- the machine's system calls are the toolchain's -/
  syscalls : L.syscalls program.env = L.toolchain.syscalls
  /-- OS service-call realisation in `program` -/
  services : ServiceProgramSpec program
  /-- no concrete function of the module or non-generic known declaration shadows an OS service
  symbol -/
  declsNotService :
    (∀ f ∈ step.module.fns, f.params.isEmpty = true → f.name ∉ serviceSymbols L.toolchain) ∧
      ∀ decl ∈ step.known, decl.generic = none → decl.name ∉ serviceSymbols L.toolchain
  /-- when OS service calls are disabled, no allocated function of the module calls an OS service
  symbol -/
  noDisabledService :
    program.servicesEnabled = false →
      ∀ parts : Driver.UnitParts L.toolchain,
        Driver.compileUnitParts L.toolchain step.imports step.module = .ok parts →
          ∀ allocated ∈ parts.allocated.fns,
            ∀ sym ∈ Backend.callSyms allocated.code, sym ∉ serviceSymbols L.toolchain

/-- What the theorem of one compile assumes: it is a compile of a program, of a module or of an
instance, none of whose functions is generic, its functions have distinct names, the setting gives
a C function the unit calls the stack the compile charges it, and the setting places the module and
gives its symbols and the bodies its imports publish their meanings. The link gives each of these.
This is proof-only evidence. -/
public structure UnitSetting {L : LinkTarget} (program : ProgramCode L) (step : CompileStep) :
    Prop where
  /-- it gives its unit as a compile of a program does -/
  compiles : ∃ parts, StepFacts L.toolchain step parts
  /-- its functions are not generic -/
  concrete : ∀ f ∈ step.module.fns, f.params.isEmpty = true
  /-- its functions have distinct names -/
  distinct : (step.module.fns.map (·.name)).Nodup
  /-- a C function the unit calls has the stack of a call of C that its compile charges -/
  cStack : ∀ sym ∈ step.unit.cImports, program.symbolStack sym = Driver.cStack
  /-- the setting places the module -/
  placed : UnitPlaced program step
  /-- the setting gives the module's symbols their meanings -/
  means : UnitMeans program step

/-! ## Lists -/

/-- Two elements of a list whose keys are distinct are the same when their keys are. -/
public theorem eq_of_key {α β : Type} {key : α → β} :
    ∀ {items : List α},
      (items.map key).Nodup → ∀ {a b : α}, a ∈ items → b ∈ items → key a = key b → a = b
  | [], _, _, _, member, _, _ => nomatch member
  | _ :: _, distinct, a, b, aIn, bIn, same => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and,
      List.mem_cons] at distinct aIn bIn
    rcases aIn with rfl | aIn <;> rcases bIn with rfl | bIn <;>
      first
      | rfl
      | exact absurd same.symm (distinct.1 _ bIn)
      | exact absurd same (distinct.1 _ aIn)
      | exact eq_of_key distinct.2 aIn bIn same

/-- Evidence that `item` is uniquely picked out from `items` by `test` via a distinct key
projection `key : α → β`. This is a mix: `key` is data, while `distinct`, `member`, and `holds` are
proof-only evidence. -/
public structure UniqueKeyMatch {α β : Type} (test : α → Bool) (items : List α) (item : α) where
  /-- projection extracting the unique key -/
  key : α → β
  /-- keys of `items` are pairwise distinct -/
  distinct : (items.map key).Nodup
  /-- `item` is an element of `items` -/
  member : item ∈ items
  /-- `test` accepts exactly elements with `item`'s key -/
  holds : ∀ other, test other = true ↔ key other = key item

/-- In a list whose keys are distinct, `find?` of a test that holds exactly at one element's key
finds that element. -/
public theorem find?_key {α β : Type} {test : α → Bool} {items : List α} {item : α}
    (matched : UniqueKeyMatch (β := β) test items item) : items.find? test = some item := by
  cases found : items.find? test with
  | none =>
    exact
      absurd ((matched.holds item).2 rfl)
        (by simpa using List.find?_eq_none.mp found item matched.member)
  | some other =>
    rw [eq_of_key matched.distinct (List.mem_of_find?_eq_some found) matched.member
        ((matched.holds other).1 (List.find?_some found))]

/-- A list with, at each position of `items`, an element that `rel` relates to the element there,
when `rel` relates some element to each. -/
theorem exists_list {α β : Type} :
    ∀ {items : List α} {rel : Nat → α → β → Prop},
      (∀ index item, items[index]? = some item → ∃ result, rel index item result) →
        ∃ results : List β,
          results.length = items.length ∧
            ∀ index item,
              items[index]? = some item →
                ∃ result, results[index]? = some result ∧ rel index item result
  | [], _, _ => ⟨[], rfl, fun _ _ found => nomatch found⟩
  | first :: _, rel, each => by
    obtain ⟨head, headRel⟩ := each 0 first rfl
    obtain ⟨tail, tailLen, tailRel⟩ :=
      exists_list (rel := fun i => rel (i + 1)) fun i x h => each (i + 1) x (by simpa using h)
    refine
      ⟨head :: tail, by simp [tailLen], fun
        | 0, _, rfl => ⟨head, rfl, headRel⟩
        | i + 1, x, h => ?_⟩
    simpa using tailRel i x (by simpa using h)

/-! ## The checks of the module -/

/-- Each function of a module that passes `Check.module` passes the type checker with the
module's imports and the functions before it. -/
public theorem check_module_at {width : Width} {m : Module}
    (checked : Check.module width m = .ok ()) :
    ∀ index f,
      m.fns[index]? = some f →
        Check.fn width (m.imports ++ (m.fns.take index).map fun g => (g.name, g.sig)) f =
          .ok () := by
  simp only [Check.module, Bytes.bind_eq_ok, pure, Except.pure] at checked
  obtain ⟨_, loop, _⟩ := checked
  generalize m.imports = callable at loop ⊢
  generalize m.fns = fns at loop ⊢
  induction fns generalizing callable with
  | nil =>
    intro _ _ found
    nomatch found
  | cons first rest ih =>
    intro index f found
    simp only [List.forIn_cons, Bytes.bind_eq_ok, pure, Except.pure, Except.ok.injEq] at loop
    obtain ⟨_, firstStep, restOk⟩ := loop
    obtain ⟨_, firstOk, rfl⟩ := firstStep
    cases index with
    | zero =>
      cases found
      simpa using firstOk
    | succ index => simpa [List.take_succ_cons, List.append_assoc] using ih _ restOk index f found

/-- Each function of a module that passes `Borrow.module` passes the borrow checker. -/
public theorem borrow_module_fn {width : Width} {m : Module}
    (checked : Borrow.module width m = .ok ()) : ∀ f ∈ m.fns, Borrow.fn width f = .ok () := by
  unfold Borrow.module at checked
  generalize m.fns = fns at checked ⊢
  induction fns with
  | nil =>
    intro _ member
    nomatch member
  | cons first rest ih =>
    simp only [List.forM, Bytes.bind_eq_ok] at checked
    obtain ⟨_, h1, h2⟩ := checked
    intro f mem
    rcases List.mem_cons.mp mem with rfl | memRest
    · exact h1
    · exact ih h2 f memRest

/-- A symbol a list of functions gives a signature in `lookup` is one of the functions'. -/
public theorem lookup_fns {sym : String} {sig : Sig} :
    ∀ {fns : List Fn},
      (fns.map fun f => (f.name, f.sig)).lookup sym = some sig →
        ∃ f ∈ fns, f.name = sym ∧ f.sig = sig
  | [], found => nomatch found
  | first :: _, found => by
    simp only [List.map_cons, List.lookup_cons] at found
    split at found
    · cases found
      rename_i same
      refine ⟨first, List.mem_cons_self, ?_, rfl⟩
      simp only [beq_iff_eq] at same
      exact same.symm
    · obtain ⟨f, mem, rest⟩ := lookup_fns found
      exact ⟨f, List.mem_cons_of_mem _ mem, rest⟩

/-- The code that passes `checkCodeCalls` for a toolchain calls only the functions its term calls,
of Millipede or of C, or the functions through which the operating system takes system calls. -/
public theorem checkCodeCalls_os {toolchain : Toolchain} {core : Fn}
    {code : List (Lin.Instr (Lin.Loc toolchain.Reg))}
    (checked : checkCodeCalls toolchain core code = .ok ()) :
    ∀ sym ∈ Backend.callSyms code,
      sym ∈ core.body.callees ∨
        sym ∈ (Lower.externSites core.body).map (·.1) ∨
        sym ∈ (toolchain.os.serviceCalls.getD []).map (·.2) :=
  fun sym member => by
  simp only [checkCodeCalls] at checked
  split at checked
  · cases checked
  rename_i none
  have h := List.find?_eq_none.mp none sym member
  simp only [Bool.not_eq_true', Bool.eq_false_iff, Classical.not_not, Bool.or_eq_true,
    List.contains_iff_mem, List.any_eq_true, List.mem_map, beq_iff_eq, or_assoc] at h
  rcases h with h | ⟨_, m, rfl⟩ | ⟨_, m, rfl⟩
  · exact .inl h
  · exact .inr (.inl (List.mem_map_of_mem m))
  · exact .inr (.inr (List.mem_map_of_mem m))

/-- Each function a body that an import publishes calls is declared by an import that is not
generic, when the imports pass `checkPublishedCalls`. -/
public theorem checkPublishedCalls_mem {imports : List Decl}
    (checked : checkPublishedCalls imports = .ok ()) :
    ∀ decl ∈ imports,
      ∀ body,
        decl.inlineBody = some body →
          ∀ sym ∈ body.body.callees, ∃ other ∈ imports, other.name = sym ∧ other.generic = none :=
  fun decl member body published sym called => by
  unfold checkPublishedCalls at checked
  split at checked
  · cases checked
  rename_i none
  simpa using
    List.find?_eq_none.mp none sym
      (List.mem_flatMap.mpr ⟨body, List.mem_filterMap.mpr ⟨decl, member, published⟩, called⟩)

/-- Each function of a Flat module that passes `checkDataAlign` needs an alignment of its data
block that divides 16. -/
public theorem checkDataAlign_mem {flatModule : Flat.Module}
    (checked : checkDataAlign flatModule = .ok ()) : ∀ fn ∈ flatModule.fns, 16 % fn.dataAlign = 0 :=
  fun fn member => by
  unfold checkDataAlign at checked
  split at checked
  · cases checked
  rename_i none
  simpa using List.find?_eq_none.mp none fn member

/-- `lower` lowers each function of a module on its own. -/
public theorem lower_fns {width : Width} {module : Module} {flatModule : Flat.Module}
    (lowered : Lower.lower width module = .ok flatModule) :
    module.fns.mapM (Lower.lowerFn width) = .ok flatModule.fns := by
  simp only [Lower.lower, Bytes.bind_eq_ok, pure, Except.pure, Except.ok.injEq] at lowered
  obtain ⟨_, h, rfl⟩ := lowered
  exact h

/-! ## Declarations -/

/-- The stack a declaration gives a function is its frame and the largest stack that the
declarations before it give the functions its code calls, `cStack` for a function without one. -/
public theorem declare_stack {toolchain : Toolchain} {known : List Decl} {fn : CompiledFn toolchain}
    {decl : Decl} (declared : declare toolchain known fn = .ok decl) :
    decl.stack =
      toolchain.frameBytes fn.allocated +
        ((Backend.callSyms fn.allocated.code).map fun sym =>
              ((Decl.find? known sym).map (·.stack)).getD Driver.cStack).foldr
          max 0 := by
  simp only [declare, Bytes.bind_eq_ok, pure, Except.pure, Except.ok.injEq] at declared
  obtain ⟨bounds, boundsOk, rfl⟩ := declared
  obtain ⟨w, hw⟩ := Driver.bounds_ok boundsOk
  simp only [hw.boundsEq, List.map_map]
  rfl

/-- The stack a call of selected code needs is its frame and the largest stack that the
placement gives the functions it calls. -/
public theorem stackNeed_callSyms (L : LinkTarget) (placement : Backend.Placement)
    (fn : Lin.Fn (Lin.Loc L.Reg)) :
    L.stackNeed placement fn =
      (L.frameOf fn).stackBytes +
        ((Backend.callSyms fn.code).map placement.symbolStack).foldr max 0 := by
  simp only [Backend.SelTarget.stackNeed, Nat.add_left_cancel_iff]
  induction fn.code with
  | nil => rfl
  | cons instr rest ih =>
    cases instr with
    | call sym _ _ _ => exact congrArg (max (placement.symbolStack sym)) ih
    | _ => exact (Nat.zero_max _).trans ih

/-- The data block of selected code, entered below a caller whose stack pointer is a multiple of
16, starts at a multiple of any alignment that divides 16. -/
public theorem dataAddrAt_aligned {L : LinkTarget} (frame : Backend.Frame L.Reg)
    {sp : BitVec L.wordBits} (aligned : (sp.toNat + L.retBytes) % 16 = 0) {align : Nat}
    (divides : 16 % align = 0) : L.dataAddrAt frame sp % align = 0 :=
  have _ := Backend.Frame.stackBytes_aligned frame
  have sixteen : L.dataAddrAt frame sp % 16 = 0 := by
    simp only [Backend.SelTarget.dataAddrAt, Backend.Frame.dataOffset, Backend.roundUp16]
    omega
  Nat.mod_eq_zero_of_dvd
    (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero divides) (Nat.dvd_of_mod_eq_zero sixteen))

/-! ## The module's compile -/

variable {L : LinkTarget} {program : ProgramCode L} {step : CompileStep}

/-- The functions of the module are not generic. -/
theorem UnitSetting.fnsConcrete (setting : UnitSetting program step) :
    ∀ f ∈ step.module.fns, f.params.isEmpty = true :=
  setting.concrete

/-- The declarations a function of a module is declared against give their symbols' stacks and
costs. -/
theorem UnitSetting.known_decl (setting : UnitSetting program step) {index : Nat} {sym : String}
    {d : Decl}
    (found : Decl.find? (step.unit.interface.exports.take index ++ step.known) sym = some d) :
    d.name = sym ∧
      program.symbolStack sym = d.stack ∧
      program.symbolCost sym = d.bound ∧ program.symbolSized sym = d.sizeCost := by
  have named : d.name = sym := by simpa using List.find?_some found
  have declFacts :=
    (setting.placed.decls d
        ((List.mem_append.mp (List.mem_of_find?_eq_some found)).elim
          (fun h => List.mem_append_left _ (List.mem_of_mem_take h)) (List.mem_append_right _))).2
  rw [named] at declFacts
  exact ⟨named, declFacts⟩

/-- A function of the module before a position or a declaration of the compile has a declaration
among those the function at the position is declared against. -/
theorem UnitSetting.known_of (setting : UnitSetting program step) {index : Nat} {sym : String}
    (defined :
      sym ∈ (step.module.fns.take index).map (·.name) ∨ ∃ decl ∈ step.known, decl.name = sym) :
    ∃ d, Decl.find? (step.unit.interface.exports.take index ++ step.known) sym = some d := by
  obtain ⟨d, member, named⟩ :
    ∃ d ∈ step.unit.interface.exports.take index ++ step.known, d.name = sym :=
    defined.elim
      (fun early =>
        have ⟨_, sf⟩ := setting.compiles
        have ⟨d, m, n⟩ :=
          List.mem_map.mp (by rwa [List.map_take, ← sf.names, ← List.map_take] at early)
        ⟨d, List.mem_append_left _ m, n⟩)
      (fun ⟨d, m, n⟩ => ⟨d, List.mem_append_right _ m, n⟩)
  cases found : Decl.find? (step.unit.interface.exports.take index ++ step.known) sym with
  | some d' => exact ⟨d', rfl⟩
  | none => exact absurd (by simp [named]) (List.find?_eq_none.mp found d member)

/-- The inliner's output from the function `f` at position `index` of a module's functions
`fns`, from the bodies the imports publish and the `inline` functions before it. -/
@[expose]
public def inlinedAt (imports : List Decl) (fns : List Fn) (index : Nat) (f : Fn) : Fn :=
  { f with body := Inline.inlineExp (Inline.visible imports (fns.take index)) f.body }

/-- The inliner's output from a module's functions. -/
@[expose]
public def inlined (imports : List Decl) (fns : List Fn) : List Fn :=
  fns.mapIdx (inlinedAt imports fns)

/-- The inliner keeps the names of a module's functions. -/
public theorem inlined_names (imports : List Decl) (fns : List Fn) :
    (inlined imports fns).map (·.name) = fns.map (·.name) :=
  List.ext_getElem? fun i => by
    simp only [inlined, List.getElem?_map, List.getElem?_mapIdx]
    cases fns[i]? <;> rfl

/-- What the compile of a concrete module gives as a whole: the compile up to its object, what it
checked, the declarations of its functions in order, and its functions after the Core passes.
This is proof-only evidence. -/
public structure Compiled {L : LinkTarget} (step : CompileStep) (parts : UnitParts L.toolchain) :
    Prop where
  /-- what the compile gives -/
  stepFacts : StepFacts L.toolchain step parts
  /-- the module's functions after the Core passes -/
  rewritten : parts.rewritten.fns = inlined step.imports step.module.fns

/-- The compile of a module none of whose functions is generic gives it as `Compiled` says. -/
theorem UnitSetting.compiledParts (setting : UnitSetting program step) :
    ∃ parts : UnitParts L.toolchain, Compiled step parts :=
  have ⟨parts, stepFacts⟩ := setting.compiles
  ⟨parts, stepFacts, by
    rw [stepFacts.facts.rewritten]
    simp only [Inline.module, Driver.concreteModule, inlined,
      List.filter_eq_self.mpr setting.fnsConcrete]
    rfl⟩

namespace Compiled

variable {parts : UnitParts L.toolchain}

/-- The functions of a module after the Core passes have distinct names. -/
public theorem distinct (setting : UnitSetting program step) (compiled : Compiled step parts) :
    (parts.rewritten.fns.map (·.name)).Nodup := by
  rw [compiled.rewritten, inlined_names]
  exact setting.distinct

/-- The function at one position of a module as its compile gives it: its definition, its
compiled form, whose term after the Core passes is the inliner's output from it, the declaration
`declare` computes for it against the declarations before it and those of the compile, and the
unit's declaration at that position, which covers it. This is a mix: the first four fields are
data, the rest proofs. -/
public structure At (step : CompileStep) (parts : UnitParts L.toolchain) (index : Nat) where
  /-- the function as its module defines it -/
  src : Fn
  /-- its compiled form -/
  fn : CompiledFn L.toolchain
  /-- the declaration computed from its code -/
  own : Decl
  /-- the unit's declaration of it -/
  decl : Decl
  /-- it is the module's function at the position -/
  found : step.module.fns[index]? = some src
  /-- the compile gives its compiled form -/
  compiled : compiledFn L.toolchain parts src = .ok fn
  /-- the unit's declaration is at the position -/
  exported : step.unit.interface.exports[index]? = some decl
  /-- the declaration computed from its code is against the declarations before it and those of
  the compile -/
  declared : declare L.toolchain (step.unit.interface.exports.take index ++ step.known) fn = .ok own
  /-- the unit's declaration covers it -/
  covers : DeclCovers own decl
  /-- its term after the Core passes is the inliner's output from it -/
  core : fn.core = inlinedAt step.imports step.module.fns index src

/-- Every element of `inlined imports fns` is `inlinedAt` applied to some function in `fns` at
its index. -/
private theorem inlined_mem {imports : List Decl} {fns : List Fn} {g : Fn}
    (mem : g ∈ inlined imports fns) : ∃ i f, fns[i]? = some f ∧ g = inlinedAt imports fns i f := by
  obtain ⟨i, h⟩ := List.getElem?_of_mem mem
  simp only [inlined, List.getElem?_mapIdx, Option.map_eq_some_iff] at h
  obtain ⟨f, hf, rfl⟩ := h
  exact ⟨i, f, hf, rfl⟩

/-- The compile gives the function at each position of a concrete module as `At` says. -/
public theorem at_ (setting : UnitSetting program step) (compiled : Compiled step parts)
    {index : Nat} {src : Fn} (found : step.module.fns[index]? = some src) :
    ∃ fnAt : At step parts index, fnAt.src = src := by
  have declInfo :=
    compiled.stepFacts.declared index src found
      (setting.fnsConcrete src (List.mem_of_getElem? found))
  obtain ⟨fn, own, hDecl⟩ := declInfo
  obtain ⟨decl, hFields⟩ := hDecl
  have rewrittenAt :
    parts.rewritten.fns[index]? = some (inlinedAt step.imports step.module.fns index src) := by
    simp [compiled.rewritten, inlined, List.getElem?_mapIdx, found]
  have core :=
    find?_key (test := (·.name == src.name))
      ⟨Core.Fn.name, compiled.distinct setting, List.mem_of_getElem? rewrittenAt, fun other => by
        simp [inlinedAt]⟩
  exact
    ⟨⟨src, fn, own, decl, found, hFields.1, hFields.2.1, hFields.2.2.1, hFields.2.2.2,
        Option.some.inj ((Driver.compiledFn_facts hFields.1).core.symm.trans core)⟩,
      rfl⟩

/-- Each function of a module after the Core passes has its signature in the setting. -/
theorem rewritten_sig (setting : UnitSetting program step) (compiled : Compiled step parts) :
    ∀ g ∈ parts.rewritten.fns, program.sigs g.name = some g.sig := by
  intro g member
  rw [compiled.rewritten] at member
  obtain ⟨_, src, hSrc⟩ := inlined_mem member
  obtain ⟨fnAt, rfl⟩ := compiled.at_ setting hSrc.1
  obtain ⟨named, signed, -⟩ := Driver.declare_name fnAt.declared
  have decls :=
    (setting.placed.decls fnAt.decl (List.mem_append_left _ (List.mem_of_getElem? fnAt.exported))).1
  rw [hSrc.2]
  rwa [fnAt.covers.name, fnAt.covers.sig, named, signed, fnAt.core] at decls

/-- The calls of the function at a position of a module, after the Core passes, pass
`checkFnCalls` against the functions before it and the declarations of the compile. -/
public theorem recheck (setting : UnitSetting program step) (compiled : Compiled step parts)
    {index : Nat} (fnAt : At step parts index) :
    Driver.checkFnCalls ⟨step.known, parts.rewritten, parts.rewritten.fns.take index, []⟩
        fnAt.fn.core =
      .ok () := by
  have calls := compiled.stepFacts.facts.recheckedCalls step.instances compiled.stepFacts.instances
  have own : Driver.ownInstances step.imports step.module = [] :=
    List.filterMap_eq_nil_iff.mpr fun req _ => by
      split
      · obtain ⟨g, gm, gn⟩ := List.any_eq_true.mp ‹_›
        cases found : step.module.fns.find? (·.name == req.generic)
        · simp [List.find?_eq_none.mp found g gm] at gn
        · have plain := setting.fnsConcrete _ (List.mem_of_find?_eq_some found)
          simp only [List.isEmpty_iff] at plain
          simp [Driver.instanceSig, found, plain]
      · rfl
  rw [own] at calls
  have concrete : ∀ g ∈ parts.rewritten.fns, g.params.isEmpty = true := by
    intro g mem
    rw [compiled.rewritten] at mem
    obtain ⟨_, src, hSrc⟩ := inlined_mem mem
    rw [hSrc.2]
    exact setting.fnsConcrete src (List.mem_of_getElem? hSrc.1)
  have coreAt : parts.rewritten.fns[index]? = some fnAt.fn.core := by
    simp [compiled.rewritten, inlined, List.getElem?_mapIdx, fnAt.found, fnAt.core]
  simpa [CompileStep.known] using Driver.checkFnsCalls_at concrete calls index fnAt.fn.core coreAt

/-- Each function the function at a position of a module calls after the Core passes is a
function of the module before it or a declaration of the compile that is not generic. -/
theorem core_callees (setting : UnitSetting program step) (compiled : Compiled step parts)
    {index : Nat} (fnAt : At step parts index) :
    ∀ sym ∈ fnAt.fn.core.body.callees,
      sym ∈ (step.module.fns.take index).map (·.name) ∨
        ∃ decl ∈ step.known, decl.name = sym ∧ decl.generic = none :=
  fun sym member => by
  rcases Driver.checkFnCalls_callees (compiled.recheck setting fnAt) member with h | h | h
  · rw [List.map_take, ← inlined_names step.imports, ← compiled.rewritten, ← List.map_take]
    exact Or.inl (by simpa using h)
  · simp at h
  · exact Or.inr h

end Compiled

/-! ## One function -/

/-- The module a concrete module is compiled as has the module's functions. -/
theorem UnitSetting.concreteFns (setting : UnitSetting program step) :
    (Driver.concreteModule step.imports step.module).fns = step.module.fns :=
  List.filter_eq_self.mpr setting.fnsConcrete

/-- The signatures the function at a position of a module is checked with: the imports and the
functions before it. -/
@[expose]
public def callableAt (step : CompileStep) (index : Nat) : List (String × Sig) :=
  (Driver.concreteModule step.imports step.module).imports ++
    (step.module.fns.take index).map fun g => (g.name, g.sig)

/-- The function at a position of a concrete module passes the checks, with the imports and the
functions before it. -/
public theorem UnitSetting.checked (setting : UnitSetting program step)
    {parts : UnitParts L.toolchain} (compiled : Compiled step parts) {index : Nat} {f : Fn}
    (found : step.module.fns[index]? = some f) :
    Inline.checked L.width (callableAt step index) f := by
  have foundConcrete : (Driver.concreteModule step.imports step.module).fns[index]? = some f := by
    rw [setting.concreteFns]
    exact found
  have memConcrete : f ∈ (Driver.concreteModule step.imports step.module).fns := by
    rw [setting.concreteFns]
    exact List.mem_of_getElem? found
  have typed := check_module_at compiled.stepFacts.facts.checked.1 index f foundConcrete
  rw [setting.concreteFns] at typed
  exact ⟨typed, borrow_module_fn compiled.stepFacts.facts.checked.2 f memConcrete⟩

/-- Each function a function of the module calls, as the module defines it, is a function before
it or a declaration of the compile that is not generic. -/
theorem UnitSetting.src_callees (setting : UnitSetting program step) {parts : UnitParts L.toolchain}
    (compiled : Compiled step parts) {index : Nat} {f : Fn}
    (found : step.module.fns[index]? = some f) :
    ∀ sym ∈ f.body.callees,
      sym ∈ (step.module.fns.take index).map (·.name) ∨
        ∃ decl ∈ step.known, decl.name = sym ∧ decl.generic = none :=
  compiled.stepFacts.callees setting.fnsConcrete index f found

/-- Each `inline` function the inliner may substitute into the function at a position of a
module is a body an import publishes or a function of the module before it. -/
public theorem visible_cases {imports : List Decl} {fns : List Fn} {index : Nat} {g : Fn}
    (member : g ∈ Inline.visible imports (fns.take index)) :
    (∃ decl ∈ imports, decl.inlineBody = some g) ∨ ∃ earlier < index, fns[earlier]? = some g :=
  (List.mem_append.mp member).imp List.mem_filterMap.mp fun early =>
    have ⟨e, lt, f⟩ := List.mem_take_iff_getElem.mp (List.mem_filter.mp early).1
    ⟨e, by omega, by simp [← f]⟩

/-- A declaration that covers another bounds a call by a number only when the other does, by one
no larger. -/
public theorem _root_.Millipede.Driver.DeclCovers.bound {own decl : Decl}
    (covers : DeclCovers own decl) :
    ∀ n, decl.bound = some n → ∃ b, own.bound = some b ∧ b ≤ n := by
  intro n isSome
  simp only [Decl.bound, Bool.and_eq_true, List.isEmpty_iff] at isSome
  split at isSome <;> cases isSome
  rename_i plain
  obtain ⟨b, c, le⟩ := covers.cost plain.1 plain.2
  exact ⟨_, by simp [Decl.bound, b, c], le⟩

/-- What the build of the function at one position of a module gives `UnitBuild`: it is the
module's function there, it was inlined from the bodies before it, its term after the Core passes
is the module's, and its body calls only functions before it and declarations of the compile. This
is proof-only evidence. -/
public structure FnBuild.At (fn : FnBuild program) (step : CompileStep)
    (parts : UnitParts L.toolchain) (index : Nat) : Prop where
  /-- it is the module's function at the position -/
  src : step.module.fns[index]? = some fn.src
  /-- the inliner saw the bodies before it -/
  inlinable : fn.inlinable = Inline.visible step.imports (step.module.fns.take index)
  /-- its term after the Core passes is the module's -/
  core : fn.core ∈ parts.rewritten.fns
  /-- its body calls only functions before it and declarations of the compile that are not
  generic -/
  calls :
    ∀ sym ∈ fn.sourceCalls,
      sym ∈ (step.module.fns.take index).map (·.name) ∨
        ∃ decl ∈ step.known, decl.name = sym ∧ decl.generic = none

/-- Lowered and placed code facts for one function in a module. This is a mix: `flatFn` and `addr`
are data, the rest proofs. -/
private structure FnCodeStage (program : ProgramCode L) (step : CompileStep)
    (parts : UnitParts L.toolchain) (index : Nat) (fnAt : Compiled.At step parts index) where
  /-- the lowered Flat function -/
  flatFn : Flat.Fn
  /-- the address where the function is placed -/
  addr : Nat
  /-- the symbol resolves to `addr` -/
  placed : program.symbolAddr fnAt.src.name = some addr
  /-- no C entry sits at `addr` -/
  noCEntry : L.cCall program.env addr = none
  /-- `lowerFn` produces `flatFn` -/
  lowered : Lower.lowerFn L.width fnAt.fn.core = .ok flatFn
  /-- the backend and placement facts hold -/
  compiled : FlatCompiled flatFn fnAt.fn.allocated program.env (program.placementAt addr)
  /-- the data block is aligned in its frame -/
  dataAligned :
    ∀ sp : BitVec L.wordBits,
      (sp.toNat + L.retBytes) % 16 = 0 →
        L.dataAddrAt (L.frameOf fnAt.fn.allocated) sp % flatFn.dataAlign = 0
  /-- the data block fits the frame -/
  dataFits : flatFn.dataBytes ≤ (L.frameOf fnAt.fn.allocated).dataBytes

/-- Named witness unpacking `UnitPlaced.code` for one allocated function. This is data and
proof-only evidence bundled together. -/
private structure PlacedCodeOut (program : ProgramCode L) (allocated : Lin.Fn (Lin.Loc L.Reg)) where
  /-- the symbol's placed address -/
  addr : Nat
  /-- the selected machine instructions -/
  instrs : List L.Instr
  /-- the assembled code -/
  asm : Backend.AsmOut
  /-- the patched code bytes -/
  bytes : List UInt8
  /-- `program.symbolAddr` resolves `allocated.name` to `addr` -/
  addrOk : program.symbolAddr allocated.name = some addr
  /-- no C entry sits at `addr` -/
  noCEntry : L.cCall program.env addr = none
  /-- `select` produces `instrs` -/
  selected : L.kit.select allocated = .ok instrs
  /-- `assemble` produces `asm` -/
  assembled : L.assemble instrs = .ok asm
  /-- `addr` is code-aligned -/
  aligned : addr % L.codeAlign = 0
  /-- `patch` produces `bytes` -/
  patched : L.patch (program.placementAt addr) asm = some bytes
  /-- the code piece sits in `program.code` -/
  piece : ⟨addr, bytes⟩ ∈ program.code

/-- `UnitPlaced.code` unpacks into a named `PlacedCodeOut` record. -/
private theorem unpack_placedCode {allocated : Lin.Fn (Lin.Loc L.Reg)}
    (h :
      ∃ addr,
        program.symbolAddr allocated.name = some addr ∧
          L.cCall program.env addr = none ∧
          ∃ (instrs : List L.Instr) (asm : Backend.AsmOut) (bytes : List UInt8),
            L.kit.select allocated = .ok instrs ∧
              L.assemble instrs = .ok asm ∧
              addr % L.codeAlign = 0 ∧
              L.patch (program.placementAt addr) asm = some bytes ∧ ⟨addr, bytes⟩ ∈ program.code) :
    Nonempty (PlacedCodeOut program allocated) := by
  obtain ⟨addr, hAddr⟩ := h
  obtain ⟨instrs, asm, hAsm⟩ := hAddr.2.2
  obtain ⟨bytes, hBytes⟩ := hAsm
  exact
    ⟨{ addr := addr, instrs := instrs, asm := asm, bytes := bytes, addrOk := hAddr.1,
       noCEntry := hAddr.2.1, selected := hBytes.1, assembled := hBytes.2.1,
       aligned := hBytes.2.2.1, patched := hBytes.2.2.2.1, piece := hBytes.2.2.2.2 }⟩

/-- A concrete function of a compiled module has a lowered, backend-compiled, and placed
`FnCodeStage`. -/
private theorem fnCodeStage_of (setting : UnitSetting program step) {parts : UnitParts L.toolchain}
    (compiled : Compiled step parts) {index : Nat} (fnAt : Compiled.At step parts index)
    (coreMem : fnAt.fn.core ∈ parts.rewritten.fns) :
    Nonempty (FnCodeStage program step parts index fnAt) := by
  have facts := Driver.compiledFn_facts fnAt.compiled
  have coreName : fnAt.fn.core.name = fnAt.src.name := by
    rw [fnAt.core]
    rfl
  obtain ⟨flatModule, lowered, hLow⟩ := compiled.stepFacts.facts.lowered
  obtain ⟨hRunLen, hRunAt⟩ := serviceLower_allocate_ok hLow.2
  have allocatedMem := List.mem_of_find?_eq_some facts.allocated
  have allocatedName : fnAt.fn.allocated.name = fnAt.src.name := by
    simpa using List.find?_some facts.allocated
  obtain ⟨pos, allocatedAt⟩ := List.getElem?_of_mem allocatedMem
  have lt : pos < flatModule.fns.length := by
    have h := (List.getElem?_eq_some_iff.mp allocatedAt).1
    simpa [hRunLen, linearize] using h
  obtain ⟨allocated, allocatedAt', backendOk⟩ :=
    hRunAt pos (Linearize.fn flatModule.fns[pos]) (by simp [linearize, lt])
  obtain rfl : fnAt.fn.allocated = allocated :=
    Option.some.inj (allocatedAt.symm.trans allocatedAt')
  obtain ⟨servicedFn, hServ, hRun⟩ := Bytes.bind_eq_ok.mp backendOk
  obtain ⟨g, gMem, gLowered⟩ := Linker.mapM_ok_result (lower_fns lowered) _ (List.getElem_mem lt)
  let runInput : RunFnInput L.Reg := ⟨L.kit.conv, servicedFn, fnAt.fn.allocated, L.wordBits⟩
  obtain rfl : g = fnAt.fn.core :=
    eq_of_key (compiled.distinct setting) gMem coreMem
      (by
        have hName := (runFn_keeps runInput hRun).1.trans (serviceLowerFn_name hServ)
        rw [← lowerFn_name gLowered, coreName, ← allocatedName, hName]
        rfl)
  obtain ⟨pc⟩ :=
    unpack_placedCode (setting.placed.code parts compiled.stepFacts.partsOk _ allocatedMem)
  have placed : program.symbolAddr fnAt.src.name = some pc.addr := by
    rw [← allocatedName]
    exact pc.addrOk
  exact
    ⟨{  flatFn := flatModule.fns[pos]
        addr := pc.addr
        placed := placed
        noCEntry := pc.noCEntry
        lowered := gLowered
        compiled :=
          ⟨backendOk, pc.instrs, pc.asm, pc.bytes, pc.selected, pc.assembled, pc.aligned,
            pc.patched, pc.piece⟩
        dataAligned := fun sp spAligned =>
          dataAddrAt_aligned _ spAligned (checkDataAlign_mem hLow.1 _ (List.getElem_mem lt))
        dataFits :=
          Nat.le_of_eq
            (((runFn_keeps runInput hRun).2.trans (serviceLowerFn_dataBytes hServ)).symm) }⟩

/-- Every call site in `fnAt.fn.core.body` agrees with the program's signature table. -/
private theorem fnBuild_callSigs (setting : UnitSetting program step)
    {parts : UnitParts L.toolchain} (compiled : Compiled step parts) {index : Nat}
    (fnAt : Compiled.At step parts index) :
    ∀ sym sig, (sym, sig) ∈ Lower.callSites fnAt.fn.core.body → program.sigs sym = some sig := by
  intro sym sig member
  have sigs :=
    Driver.checkCallSigs_mem (Driver.checkFnCalls_sigs (compiled.recheck setting fnAt)) sym sig
      member
  simp only [List.append_nil] at sigs
  rcases sigs with own | ⟨d, imported⟩
  · obtain ⟨g, early, hLookup⟩ := lookup_fns own
    have hsig := compiled.rewritten_sig setting g (List.mem_of_mem_take early)
    rw [hLookup.1, hLookup.2] at hsig
    exact hsig
  · have hname : d.name = sym := by simpa using List.find?_some imported.found
    have hsig :=
      (setting.placed.decls d
          (List.mem_append_right _ (List.mem_of_find?_eq_some imported.found))).1
    rw [hname, imported.sigEq] at hsig
    exact hsig

/-- Context for checking that one compiled function's stack need fits its declared stack. This is
data and proof-only evidence bundled together. -/
private structure FnStackCtx (program : ProgramCode L) (step : CompileStep)
    (parts : UnitParts L.toolchain) (index : Nat) (fnAt : Compiled.At step parts index) where
  /-- the unit setting -/
  setting : UnitSetting program step
  /-- the compiled module facts -/
  compiled : Compiled step parts
  /-- `fnAt.fn.core` belongs to `parts.rewritten.fns` -/
  coreMem : fnAt.fn.core ∈ parts.rewritten.fns
  /-- the function's placed address -/
  addr : Nat
  /-- the program assigns the function its declared stack -/
  stackEq : program.symbolStack fnAt.src.name = fnAt.decl.stack

/-- Pointwise inequality lifts across `List.foldr max 0`. -/
private theorem foldr_max_le {α : Type} {f g : α → Nat} :
    ∀ {xs : List α}, (∀ x ∈ xs, f x ≤ g x) → (xs.map f).foldr max 0 ≤ (xs.map g).foldr max 0
  | [], _ => Nat.le_refl 0
  | head :: _, hle =>
    Nat.max_le.mpr
      ⟨Nat.le_trans (hle head List.mem_cons_self) (Nat.le_max_left _ _),
        Nat.le_trans (foldr_max_le fun x hx => hle x (List.mem_cons_of_mem _ hx))
          (Nat.le_max_right _ _)⟩

/-- The stack needed by `fnAt.fn.allocated` fits inside the symbol's declared stack. -/
private theorem fnBuild_stack {parts : UnitParts L.toolchain} {index : Nat}
    {fnAt : Compiled.At step parts index} (ctx : FnStackCtx program step parts index fnAt) :
    L.stackNeed (program.placementAt ctx.addr) fnAt.fn.allocated ≤
      program.symbolStack fnAt.src.name := by
  have facts := Driver.compiledFn_facts fnAt.compiled
  refine
    Nat.le_trans
      (Nat.le_of_eq (stackNeed_callSyms L (program.placementAt ctx.addr) fnAt.fn.allocated))
      (Nat.le_trans (Nat.add_le_add_left (foldr_max_le fun sym member => ?_) _)
        (Nat.le_trans (Nat.le_of_eq (declare_stack fnAt.declared).symm)
          (Nat.le_trans fnAt.covers.stack (Nat.le_of_eq ctx.stackEq.symm))))
  cases found : Decl.find? (step.unit.interface.exports.take index ++ step.known) sym with
  | some d => simpa [found] using Nat.le_of_eq (ctx.setting.known_decl found).2.1
  | none =>
    simp only [Option.map_none, Option.getD_none]
    rcases checkCodeCalls_os facts.calls sym member with called | extern | hSvc
    · obtain ⟨d, dfound⟩ :=
        ctx.setting.known_of
          ((ctx.compiled.core_callees ctx.setting fnAt sym called).imp_right fun ⟨d, m, n, _⟩ =>
            ⟨d, m, n⟩)
      rw [dfound] at found
      cases found
    · have imp :=
        Driver.cImports_externs ctx.compiled.stepFacts.cImports ⟨fnAt.fn.core, ctx.coreMem, extern⟩
      exact Nat.le_of_eq (ctx.setting.cStack sym imp)
    · exact ctx.setting.placed.services.stackLe sym hSvc

/-- Every call in `sourceCalls` of a function in the module targets an earlier function or a
non-generic known declaration. -/
private theorem fnBuild_sourceCalls (setting : UnitSetting program step)
    {parts : UnitParts L.toolchain} (compiled : Compiled step parts) {index : Nat}
    (fnAt : Compiled.At step parts index) :
    ∀
      sym ∈
        fnAt.fn.core.body.callees ++
          (fnAt.src.body.callees ++
            (Inline.callees (Inline.visible step.imports (step.module.fns.take index))
                  fnAt.src).flatMap
              (·.body.callees)),
      sym ∈ (step.module.fns.take index).map (·.name) ∨
        ∃ decl ∈ step.known, decl.name = sym ∧ decl.generic = none := by
  intro sym member
  simp only [List.mem_append, List.mem_flatMap] at member
  rcases member with called | called | ⟨g, isCallee, called⟩
  · exact compiled.core_callees setting fnAt sym called
  · exact setting.src_callees compiled fnAt.found sym called
  · rcases visible_cases (List.mem_filter.mp isCallee).1 with ⟨d, im, pub⟩ | ⟨_, before, found⟩
    · obtain ⟨o, m, hPub⟩ :=
        checkPublishedCalls_mem compiled.stepFacts.facts.publishedCalls d im g pub sym called
      exact Or.inr ⟨o, List.mem_append_left _ m, hPub⟩
    · exact
        (setting.src_callees compiled found sym called).imp_left fun h =>
          List.map_subset _ (List.take_subset_take_left _ (by omega)) h

/-- Every `inline` function visible to the function at `index` passes the checks. -/
private theorem fnBuild_inlinableChecked (setting : UnitSetting program step)
    {parts : UnitParts L.toolchain} (compiled : Compiled step parts) {index : Nat} (src : Fn) :
    ∀ g ∈ Inline.callees (Inline.visible step.imports (step.module.fns.take index)) src,
      ∃ calls, Inline.checked L.width calls g := by
  intro g h
  rcases visible_cases (List.mem_filter.mp h).1 with ⟨d, im, pub⟩ | ⟨_, _, f⟩
  · exact
      ⟨_,
        (Driver.recheckFn_ok
            (Driver.recheckFns_mem compiled.stepFacts.facts.published g
              (List.mem_filterMap.mpr ⟨d, im, pub⟩))).1⟩
  · exact ⟨_, setting.checked compiled f⟩

/-- Every `inline` function visible to the function at `index` has its body's Core meaning. -/
private theorem fnBuild_envMeans (setting : UnitSetting program step) {index : Nat} (src : Fn) :
    ∀ g ∈ Inline.callees (Inline.visible step.imports (step.module.fns.take index)) src,
      program.core g.name = g.meaning program.coreCtx := by
  intro g h
  rcases visible_cases (List.mem_filter.mp h).1 with ⟨d, im, pub⟩ | ⟨_, _, f⟩
  · exact setting.means.published d im g pub
  · exact setting.means.own g (List.mem_of_getElem? f)

/-- No Core callee of `fnAt.fn.core` is an OS service symbol. -/
private theorem fnBuild_calleesNotService (setting : UnitSetting program step)
    {parts : UnitParts L.toolchain} (compiled : Compiled step parts) {index : Nat}
    (fnAt : Compiled.At step parts index) :
    ∀ sym ∈ fnAt.fn.core.body.callees, sym ∉ serviceSymbols L.toolchain := by
  intro sym called
  rcases compiled.core_callees setting fnAt sym called with early | ⟨d, dm, dn, dg⟩
  · obtain ⟨f, fm, fnm⟩ := List.mem_map.mp early
    rw [← fnm]
    exact
      setting.placed.declsNotService.1 f (List.mem_of_mem_take fm)
        (setting.fnsConcrete f (List.mem_of_mem_take fm))
  · rw [← dn]
    exact setting.placed.declsNotService.2 d dm dg

/-- Every call symbol in the allocated code of `fnAt` is a source callee, an extern call, or an
enabled OS service symbol. -/
private theorem fnBuild_codeCalls (setting : UnitSetting program step)
    {parts : UnitParts L.toolchain} (compiled : Compiled step parts) {index : Nat}
    (fnAt : Compiled.At step parts index) :
    ∀ sym ∈ Backend.callSyms fnAt.fn.allocated.code,
      sym ∈ fnAt.fn.core.body.callees ∨
        sym ∈ (Lower.externSites fnAt.fn.core.body).map Prod.fst ∨
        program.servicesEnabled = true ∧ sym ∈ serviceSymbols L.toolchain :=
  fun sym member =>
  have facts := Driver.compiledFn_facts fnAt.compiled
  (checkCodeCalls_os facts.calls sym member).imp_right fun h =>
    h.imp_right fun hSvc =>
      match hEn : program.servicesEnabled with
      | true => ⟨rfl, hSvc⟩
      | false =>
        absurd hSvc
          (setting.placed.noDisabledService hEn parts compiled.stepFacts.partsOk fnAt.fn.allocated
            (List.mem_of_find?_eq_some facts.allocated) sym member)

/-- The function at a position of a concrete module has a `FnBuild`, read off its compile: its
stages are found by its position, its code is placed where the setting places its symbol, and its
declaration is the unit's at the position. -/
theorem fnBuild_at (setting : UnitSetting program step) {parts : UnitParts L.toolchain}
    (compiled : Compiled step parts) {index : Nat} (fnAt : Compiled.At step parts index) :
    ∃ fn : FnBuild program, fn.src = fnAt.src ∧ fn.At step parts index := by
  have facts := Driver.compiledFn_facts fnAt.compiled
  have coreMem : fnAt.fn.core ∈ parts.rewritten.fns :=
    List.mem_of_getElem?
      (by simp [compiled.rewritten, inlined, List.getElem?_mapIdx, fnAt.found, fnAt.core] :
        parts.rewritten.fns[index]? = some fnAt.fn.core)
  have coreName : fnAt.fn.core.name = fnAt.src.name := by
    rw [fnAt.core]
    rfl
  obtain ⟨stage⟩ := fnCodeStage_of setting compiled fnAt coreMem
  obtain ⟨declName, declSig, -⟩ := Driver.declare_name fnAt.declared
  have declFacts :=
    setting.placed.decls fnAt.decl (List.mem_append_left _ (List.mem_of_getElem? fnAt.exported))
  rw [fnAt.covers.name, declName, coreName] at declFacts
  have hCodeLen :
    Driver.checkCodeLength L.toolchain (Driver.fnCostModel L.toolchain fnAt.fn.core) fnAt.fn.core
        fnAt.fn.allocated =
      .ok () := by
    have h := facts.codeLength
    rw [facts.model] at h
    exact h
  have hDeclared :
    declare L.toolchain (step.unit.interface.exports.take index ++ step.known)
        { published := fnAt.src, core := fnAt.fn.core,
          model := Driver.fnCostModel L.toolchain fnAt.fn.core, allocated := fnAt.fn.allocated } =
      .ok fnAt.own := by
    have h := fnAt.declared
    rwa [show fnAt.fn = ⟨_, _, _, _⟩ from rfl, facts.published, facts.model] at h
  refine
    ⟨{  src := fnAt.src, core := fnAt.fn.core, flatFn := stage.flatFn,
        allocated := fnAt.fn.allocated, addr := stage.addr, callable := callableAt step index,
        inlinable := Inline.visible step.imports (step.module.fns.take index), decl := fnAt.own,
        known := step.unit.interface.exports.take index ++ step.known, placed := stage.placed,
        noCEntry := stage.noCEntry, inlined := fnAt.core,
        sig := by
          have h := declFacts.1
          rwa [fnAt.covers.sig, declSig, fnAt.core] at h
        envMeans := fnBuild_envMeans setting fnAt.src
        inlinableChecked := fnBuild_inlinableChecked setting compiled fnAt.src
        fnChecked := setting.checked compiled fnAt.found
        lowered := stage.lowered
        compiled := stage.compiled
        dataAligned := stage.dataAligned
        dataFits := stage.dataFits
        callSigs := fnBuild_callSigs setting compiled fnAt
        stack := fnBuild_stack ⟨setting, compiled, coreMem, stage.addr, declFacts.2.1⟩
        declared := hDeclared
        codeLength := hCodeLen
        cost := fun n h =>
          fnAt.covers.bound n
            (by
              rw [← declFacts.2.2.1]
              exact h)
        knownCost := fun _ _ f => (setting.known_decl f).2.2.1
        sized := fun b h => fnAt.covers.sized b (declFacts.2.2.2.symm.trans h)
        knownSized := fun _ _ f => (setting.known_decl f).2.2.2
        codeCalls := fnBuild_codeCalls setting compiled fnAt
        calleesNotService := fnBuild_calleesNotService setting compiled fnAt }, rfl,
      ⟨fnAt.found, rfl, coreMem, fnBuild_sourceCalls setting compiled fnAt⟩⟩

/-! ## The module -/

/-- **The compile of a module builds its functions.** A concrete module whose functions have
distinct names and that compiles to a unit, in a setting that places it, gives the C functions it
calls the stack the compile charges them, and gives its symbols and the bodies its imports publish
their meanings, has a `UnitBuild` of that compile. The build of each function is `fnBuild_at`, and
`exists_list` gathers them in order. -/
public theorem unitBuilt (setting : UnitSetting program step) :
    ∃ unit : UnitBuild program, unit.step = step := by
  obtain ⟨parts, compiled⟩ := setting.compiledParts
  obtain ⟨fns, length, each⟩ :=
    exists_list (items := step.module.fns) (rel := fun index _ (fn : FnBuild program) =>
      fn.At step parts index) fun _ _ h =>
      have ⟨fnAt, _⟩ := compiled.at_ setting h
      have ⟨fn, _, built⟩ := fnBuild_at setting compiled fnAt
      ⟨fn, built⟩
  have atOf : ∀ i (fn : FnBuild program), fns[i]? = some fn → fn.At step parts i := by
    intro i fn h
    have lt : i < step.module.fns.length := by
      rw [← length]
      exact (List.getElem?_eq_some_iff.mp h).1
    obtain ⟨fn', h', b⟩ := each i _ (List.getElem?_eq_getElem lt)
    have eq : fn = fn' := Option.some.inj (h.symm.trans h')
    rw [eq]
    exact b
  have srcs : fns.map (·.src) = step.module.fns :=
    List.ext_getElem? fun i => by
      rw [List.getElem?_map]
      cases h : fns[i]? with
      | none =>
        have ge : step.module.fns.length ≤ i := by
          rw [← length]
          exact List.getElem?_eq_none_iff.mp h
        simp [List.getElem?_eq_none ge]
      | some fn => exact (atOf i fn h).src.symm
  refine
    ⟨{ step, parts, partsOk := compiled.stepFacts.partsOk, fns,
       srcs := by rw [srcs, List.filter_eq_self.mpr setting.fnsConcrete],
       cores := fun fn m =>
         have ⟨i, f⟩ := List.getElem?_of_mem m
         (atOf i fn f).core,
       calls := fun i fn h sym m => ?_,
       inlinable := fun i fn h => by rw [(atOf i fn h).inlinable, List.map_take, srcs] },
      rfl⟩
  rcases (atOf i fn h).calls sym m with early | imp
  · obtain ⟨f, fm, fnm⟩ := List.mem_map.mp (by rwa [← srcs, ← List.map_take, List.map_map] at early)
    obtain ⟨e, lt, at_⟩ := List.mem_take_iff_getElem.mp fm
    refine Or.inl ⟨e, by omega, ?_⟩
    rw [List.getElem?_eq_getElem (by omega), at_]
    simpa using fnm
  · exact Or.inr imp

end Millipede.Link
