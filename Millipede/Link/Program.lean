module

public import Millipede.Core.Sem
public import Millipede.Core.Layout
public import Millipede.Compile.Driver
public import Millipede.Link.Simulation
public import Std.Data.HashMap.Basic
public import Std.Data.HashSet.Basic
import Std.Data.HashMap.Lemmas
import Std.Data.HashSet.Lemmas

/-!
# Programs and the reactor

A program is a reactor: it holds one value, the root, which `init` sets up once, and then calls
`step` on it again and again. Both functions take the root by exclusive reference, and the root
starts as the value whose bytes are all zero. The program ends when it makes an extern call that
ends the process, such as Linux's `exit`.

This file gives the two things the headline theorem compares. `Reactor.semantics` is the
source's behaviour, a semantics whose every step is one call of `init` or `step`, built from the
meanings Core gives the program's functions. `linkUnits` links the units of separately compiled
modules with the target's reactor, which keeps the root in its frame, sets it to zero, calls
`init` and then calls `step` forever, and writes the executable. It reads the units' objects and
interfaces only. The reactor of x86-64 is `X64.reactorInstrs`, assembled by Millipede's own
assembler.

`Separate` says how the two are related: the program's modules are compiled one at a time by
`Driver.compileUnit`, each against the declarations of earlier units, and the source meanings
are extended one module at a time in the same order.
-/

namespace Millipede.Link

/-- What the linker needs to know of a program besides its units: its name, the type of the
root and the symbols of `init` and `step`. This is data. -/
public structure ProgramEntry where
  /-- the program's name -/
  name : String
  /-- the type of the root -/
  root : Core.Ty
  /-- the symbol of `init`, whose signature is `(&mut root) → Unit` -/
  init : String
  /-- the symbol of `step`, whose signature is `(&mut root) → Unit` -/
  step : String

/-- The signature `init` and `step` must have. -/
@[expose]
public def ProgramEntry.reactorSig (entry : ProgramEntry) : Core.Sig :=
  { params := [.ref true entry.root], result := .unit }

/-- The value the root starts as, the value whose bytes are all zero, if the root's type has
one. -/
@[expose]
public def ProgramEntry.rootStart (width : Core.Width) (entry : ProgramEntry) : Option Core.Val :=
  entry.root.decode width (List.replicate (entry.root.size width) 0)

/-- The meanings of `before` extended by each function of a list, each function given the
meanings before it. -/
@[expose]
public def extendEnv (width : Core.Width) (oracle : Oracle) (before : Core.Env)
    (fns : List Core.Fn) : Core.Env :=
  fns.foldl
    (fun before fn sym =>
      if sym = fn.name then fn.meaning { width, env := before, oracle } else before sym)
    before

/-- The meaning of each function of a list, each given the meanings of the functions before it.
A symbol that no function of the list defines has no meaning, so a call of it is stuck. -/
@[expose]
public def fnEnv (width : Core.Width) (oracle : Oracle) (fns : List Core.Fn) : Core.Env :=
  extendEnv width oracle (fun _ _ _ => none) fns

/-- The meanings of `before` extended by one module's functions: each function of the module
sees the meanings of the earlier modules and of the module's functions before it. -/
@[expose]
public def moduleEnv (width : Core.Width) (oracle : Oracle) (before : Core.Env)
    (module : Core.Module) : Core.Env :=
  extendEnv width oracle before module.fns

namespace Reactor

/-- The state of the source reactor: before `init`, between calls of `step`, or ended. This is
data. -/
public inductive State where
  /-- `init` is next, and the root holds its starting value -/
  | beforeInit (root : Core.Val) (world : World)
  /-- `step` is next -/
  | running (root : Core.Val) (world : World)
  /-- an extern call has ended the process -/
  | ended (world : World)
  deriving DecidableEq, Repr

/-- What one call of `init` or `step` does to the reactor: the events it emits and the state it
leaves. This is data. -/
public structure Transition where
  /-- the events of the call, up to and including the first that ends the process -/
  events : List Event
  /-- the state after the call -/
  next : State
  deriving DecidableEq, Repr

/-- The events up to and including the first that ends the process, and whether one does. -/
@[expose]
public def cutAtExit (exits : ExternCall → Bool) : List Event → List Event × Bool
  | [] => ([], false)
  | event :: rest =>
    if exits event.call then ([event], true)
    else
      let cut := cutAtExit exits rest
      (event :: cut.1, cut.2)

/-- One call of the function `sym` on the root, in the meanings `env`, or `none` when the call is
stuck. -/
@[expose]
public def call (exits : ExternCall → Bool) (env : Core.Env) (sym : String) (root : Core.Val)
    (world : World) : Option Transition :=
  match env sym [root] world with
  | some { result := .unit, finals := [root'], world := world' } =>
    let cut := cutAtExit exits (world'.drop world.length)
    some
      { events := cut.1, next := if cut.2 then .ended (world ++ cut.1) else .running root' world' }
  | _ => none

/-- The transition from a state, or `none` when the state is stuck or ended. -/
@[expose]
public def transition (exits : ExternCall → Bool) (env : Core.Env) (entry : ProgramEntry) :
    State → Option Transition
  | .beforeInit root world => call exits env entry.init root world
  | .running root world => call exits env entry.step root world
  | .ended _ => none

/-- The source reactor's semantics, for the meanings `env` of the program's functions under one
oracle: each step is one call of `init` or `step`. -/
@[reducible, expose]
public def semantics (exits : ExternCall → Bool) (env : Core.Env) (entry : ProgramEntry) :
    Sim.Semantics
    where
  State := State
  Step state events next := transition exits env entry state = some { events, next }
  Halted state := ∃ world, state = .ended world

/-- The reactor's first state, if the root's type has a starting value. -/
@[expose]
public def start (width : Core.Width) (entry : ProgramEntry) : Option State :=
  (entry.rootStart width).map fun root => .beforeInit root []

end Reactor

/-- What `linkUnits` gives for a program. This is data. -/
public structure Build where
  /-- the relocatable object of each unit, then of the entry stub -/
  objects : List Obj.Object
  /-- the linked image -/
  image : Obj.Image
  /-- the bytes of the executable -/
  executable : List UInt8
  /-- the C functions no object defines, with the addresses the link gave them -/
  cSymbols : List (String × Nat)
  /-- the bytes of stack the reactor's frame and the code of `init` and `step` need below the stack
  pointer it starts with, as their declarations state it, where a call of a C function that
  declares no stack is charged its return address only -/
  codeStack : Nat
  /-- the bytes of stack the program needs below the stack pointer it starts with, `codeStack`, when
  the declarations of `init` and `step` bound their stack -/
  stackBound : Option Nat
  /-- a bound on the instructions the machine runs for one call of `init` or `step`, the reactor's
  own instructions included, rounded up to a power of two, when the declarations of `init` and
  `step` bound their cost by a number -/
  stepBound : Option Nat

/-- The convention a call of `init` or `step` has: the root passed by reference, no result. -/
@[expose]
public def reactorConvention : Lower.Convention :=
  { params := [.ref], result := .none }

/-- Check that the root has a starting value, written as zero bytes, and is passed by reference
to `init` and `step`, or refuse with a message. -/
@[expose]
public def checkRoot (width : Core.Width) (entry : ProgramEntry) : Except String Unit := do
  let some root := entry.rootStart width
    | throw "link: the root's type has no value whose bytes are all zero"
  if entry.root.encode width root ≠ some (List.replicate (entry.root.size width) 0) then
    throw "link: the root's starting value is not written as zero bytes"
  if (Lower.Convention.ofSig width entry.reactorSig).toOption ≠ some reactorConvention then
    throw "link: the root cannot be passed by reference"

/-- The symbols the units declare, in order. -/
@[expose]
public def declaredSymbols (units : List CompiledUnit) : List String :=
  (CompiledUnit.exports units).map (·.name)

/-- The declared cost and stack bounds of the C function `sym` in `unit`, when both are bounded. -/
@[expose]
public def cImportBounds (unit : CompiledUnit) (sym : String) : Option (Nat × Nat) :=
  ((Core.Decl.find? unit.imports sym).filter (·.bounded)).map fun d => (d.cost.const, d.stack)

/-- Why the C functions the units call cannot be linked: each must be defined by some object or
given an address, declared by no unit, because a symbol a unit declares is Millipede code,
which a call of C would reach with the wrong meaning, and compiled with the same declared bounds
across every unit that calls it. -/
@[expose]
public def cImportProblems (units : List CompiledUnit) (cSymbols : List (String × Nat)) :
    List String :=
  units.flatMap fun unit =>
    unit.cImports.filterMap fun sym =>
      if sym ∈ declaredSymbols units then
        some s!"link: {sym} is called as a C function, but a Millipede unit defines it"
      else
        if
            !(units.any fun other => other.object.definedGlobals.contains sym) &&
              !(cSymbols.any (·.1 == sym)) then
          some s!"link: no object defines the C function {sym} and no address is given for it"
        else
          if
              units.any fun other =>
                sym ∈ other.cImports && cImportBounds other sym != cImportBounds unit sym then
            some s!"link: the C function {sym} is declared with conflicting bounds across units"
          else none

/-- Check that no symbol is declared by two units, as `ld` refuses a symbol defined twice, and
that each C function a unit calls is defined by an object or given an address, and declared by no
unit. -/
@[expose]
public def checkSymbols (units : List CompiledUnit) (cSymbols : List (String × Nat)) :
    Except String Unit :=
  let names : List String := declaredSymbols units
  if names.Nodup then
    match cImportProblems units cSymbols with
    | [] => .ok ()
    | problem :: _ => .error problem
  else
    let twice : List String := names.filter fun name => names.count name > 1
    .error ("link: " ++ twice.headD "" ++ " is defined by more than one unit")

/-- The exports the linker gives `objects` linked with `opts`, the C functions' first, or `none`
when their symbols do not resolve. -/
@[expose]
public def symbolExports (objects : List Obj.Object) (opts : Linker.LinkOptions) :
    Option (List Linker.Export) :=
  (Linker.resolve (Linker.imageLayout objects opts) 0 opts.cExports objects).toOption.map
    (·.exports)

/-- The address of the first export of `sym`, if any. -/
@[expose]
public def exportAddress (exports : Option (List Linker.Export)) (sym : String) : Option Nat := do
  let exports ← exports
  (exports.find? fun ex => ex.name == sym).map (·.addr)

/-- The address, before the load bias, that the linker gives the global symbol `sym` of `objects`
or the C function `sym` of `opts`, or `none` when the objects do not resolve or no such symbol is
defined. -/
@[expose]
public def symbolAddress (objects : List Obj.Object) (opts : Linker.LinkOptions) (sym : String) :
    Option Nat :=
  exportAddress (symbolExports objects opts) sym

/-- Whether no symbol in `syms` is at the address of a C function a unit calls, given the
address of each symbol. -/
@[expose]
public def symbolsApart (syms : List String) (units : List CompiledUnit)
    (addr : String → Option Nat) : Bool :=
  syms.all fun sym =>
    units.all fun unit => unit.cImports.all fun c => addr sym == none || addr sym != addr c

/-- Whether no symbol a unit declares is at the address of a C function a unit calls, so that no
call of Millipede code is a call of C, given the address of each symbol. -/
@[expose]
public def cApart (units : List CompiledUnit) (addr : String → Option Nat) : Bool :=
  symbolsApart (declaredSymbols units) units addr

/-- The symbols of the OS service stubs of `toolchain`, when the target enters them via C symbols. -/
@[expose]
public def serviceSymbols (toolchain : Toolchain) : List String :=
  (toolchain.os.serviceCalls.getD []).map Prod.snd

/-- Whether no OS service symbol of `toolchain` is at the address of a C function a unit calls,
given the address of each symbol. -/
@[expose]
public def osApart (toolchain : Toolchain) (units : List CompiledUnit)
    (addr : String → Option Nat) : Bool :=
  symbolsApart (serviceSymbols toolchain) units addr

/-- Insert an export into `map` only when its name is absent, so the first export wins. -/
def insertFirstExport (map : Std.HashMap String Nat) (ex : Linker.Export) :
    Std.HashMap String Nat :=
  if map.contains ex.name then map else map.insert ex.name ex.addr

/-- Map each exported symbol name to the address of its first export. -/
def buildExportMap (exports : List Linker.Export) : Std.HashMap String Nat :=
  exports.foldl insertFirstExport {}

/-- Folding `insertFirstExport` over `exports` maps `sym` to its existing entry or its first export
address. -/
private theorem foldl_insertFirstExport_getElem? (exports : List Linker.Export)
    (map : Std.HashMap String Nat) (sym : String) :
    (exports.foldl insertFirstExport map)[sym]? =
      match map[sym]? with
      | some addr => some addr
      | none => (exports.find? fun ex => ex.name == sym).map (·.addr) := by
  induction exports generalizing map with
  | nil =>
    simp
    cases map[sym]? <;> rfl
  | cons ex rest ih =>
    rw [List.foldl_cons, ih, List.find?_cons]
    simp only [insertFirstExport]
    by_cases had : map.contains ex.name
    · simp only [had, ↓reduceIte]
      cases hname : (ex.name == sym)
      · rfl
      · have heq : ex.name = sym := eq_of_beq hname
        subst heq
        rw [Std.HashMap.contains_eq_isSome_getElem?] at had
        cases hget : map[ex.name]? <;> simp_all
    · simp only [had, Bool.false_eq_true, ↓reduceIte, Std.HashMap.getElem?_insert]
      cases hname : (ex.name == sym)
      · simp
      · have heq : ex.name = sym := eq_of_beq hname
        subst heq
        rw [Std.HashMap.contains_eq_isSome_getElem?] at had
        cases hget : map[ex.name]? <;> simp_all

/-- Collect the addresses of all C functions that `unit` imports, as found in `addrMap`. -/
def collectUnitCAddrs (addrMap : Std.HashMap String Nat) (set : Std.HashSet Nat)
    (unit : CompiledUnit) : Std.HashSet Nat :=
  unit.cImports.foldl
    (fun s name =>
      match addrMap[name]? with
      | some addr => s.insert addr
      | none => s)
    set

/-- `collectUnitCAddrs` contains `addr` when `set` contains it or `unit` imports a C symbol at
`addr`. -/
private theorem foldl_collectUnitCAddrs_contains (addrMap : Std.HashMap String Nat)
    (unit : CompiledUnit) (set : Std.HashSet Nat) (addr : Nat) :
    (collectUnitCAddrs addrMap set unit).contains addr =
      (set.contains addr || unit.cImports.any fun c => addrMap[c]? == some addr) := by
  unfold collectUnitCAddrs
  induction unit.cImports generalizing set with
  | nil => simp
  | cons c rest ih =>
    rw [List.foldl_cons, ih, List.any_cons]
    cases h : addrMap[c]? with
    | none => simp
    | some a =>
      rw [Std.HashSet.contains_insert]
      simp [Bool.or_left_comm, Bool.or_assoc]

/-- Folding `collectUnitCAddrs` over `units` contains `addr` when `set` contains it or any unit
imports a C symbol at `addr`. -/
private theorem foldl_units_cAddrs_contains (addrMap : Std.HashMap String Nat)
    (units : List CompiledUnit) (set : Std.HashSet Nat) (addr : Nat) :
    (units.foldl (collectUnitCAddrs addrMap) set).contains addr =
      (set.contains addr ||
        units.any fun unit => unit.cImports.any fun c => addrMap[c]? == some addr) := by
  induction units generalizing set with
  | nil => simp
  | cons unit rest
    ih =>
    rw [List.foldl_cons, ih, List.any_cons, foldl_collectUnitCAddrs_contains]
    simp [Bool.or_assoc]

/-- Checking `sym`'s address against the hash set of C import addresses agrees with scanning every
unit's C imports. -/
private theorem symbolApart_hashMap_eq {addrMap : Std.HashMap String Nat}
    {units : List CompiledUnit} (cAddrs : Std.HashSet Nat)
    (hContains :
      ∀ addr,
        cAddrs.contains addr =
          units.any fun unit => unit.cImports.any fun c => addrMap[c]? == some addr)
    (sym : String) :
    (match addrMap[sym]? with
      | none => true
      | some addr => !cAddrs.contains addr) =
      units.all fun unit =>
        unit.cImports.all fun c => addrMap[sym]? == none || addrMap[sym]? != addrMap[c]? := by
  cases hSym : addrMap[sym]? with
  | none => simp
  | some addr =>
    rw [Bool.eq_iff_iff]
    simp only [hContains, Bool.not_eq_true', List.all_eq_true, List.any_eq_false, List.any_eq_true,
      Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, reduceCtorEq, false_or]
    constructor
    · intro h unit unitMem c cMem hEq
      exact h unit unitMem ⟨c, cMem, hEq.symm⟩
    · intro h unit unitMem ⟨c, cMem, hEq⟩
      exact h unit unitMem c cMem hEq.symm

/-- Check that no symbol in `syms` shares an address with a C function imported by `units`,
computing symbol exports at most once and looking up addresses in a hash map. -/
def symbolsApartFast (syms : List String) (units : List CompiledUnit) (objects : List Obj.Object)
    (opts : Linker.LinkOptions) : Bool :=
  if units.all (·.cImports.isEmpty) then true
  else
    if syms.isEmpty then true
    else
      match symbolExports objects opts with
      | none => true
      | some exports =>
        let addrMap : Std.HashMap String Nat := buildExportMap exports
        let cAddrs : Std.HashSet Nat := units.foldl (collectUnitCAddrs addrMap) {}
        syms.all fun sym =>
          match addrMap[sym]? with
          | none => true
          | some addr => !cAddrs.contains addr

/-- `symbolsApart` holds when no unit imports any C function. -/
private theorem symbolsApart_noC {syms : List String} {units : List CompiledUnit}
    {addrOf : String → Option Nat} (noC : units.all (·.cImports.isEmpty) = true) :
    symbolsApart syms units addrOf = true := by
  simp only [symbolsApart, List.all_eq_true]
  intro _ _ unit unitMem
  have emptyC : unit.cImports = [] := List.isEmpty_iff.mp (List.all_eq_true.mp noC unit unitMem)
  simp [emptyC]

/-- Every symbol has address `none` when `symbolExports` returns `none`. -/
private theorem symbolAddress_none_of_exports {objects : List Obj.Object}
    {opts : Linker.LinkOptions} (hExp : symbolExports objects opts = none) (s : String) :
    symbolAddress objects opts s = none := by simp [symbolAddress, exportAddress, hExp]

/-- When `symbolExports` returns `exports`, `symbolAddress` agrees with lookup in
`buildExportMap exports`. -/
private theorem symbolAddress_eq_map {objects : List Obj.Object} {opts : Linker.LinkOptions}
    {exports} (hExp : symbolExports objects opts = some exports) (s : String) :
    symbolAddress objects opts s = (buildExportMap exports)[s]? := by
  simp [symbolAddress, exportAddress, hExp, buildExportMap, foldl_insertFirstExport_getElem?]

/-- `symbolsApartFast` agrees with `symbolsApart` on the linker's symbol addresses. -/
theorem symbolsApartFast_eq (syms : List String) (units : List CompiledUnit)
    (objects : List Obj.Object) (opts : Linker.LinkOptions) :
    symbolsApartFast syms units objects opts =
      symbolsApart syms units (symbolAddress objects opts) := by
  unfold symbolsApartFast
  split
  · next noC => exact (symbolsApart_noC noC).symm
  · split
    · next emptySyms => simp [symbolsApart, List.isEmpty_iff.mp emptySyms]
    · cases hExp : symbolExports objects opts with
      | none => simp [symbolAddress_none_of_exports hExp, symbolsApart]
      | some exports =>
        simp only [symbolsApart, symbolAddress_eq_map hExp]
        congr 1
        funext sym
        exact
          symbolApart_hashMap_eq (units.foldl (collectUnitCAddrs (buildExportMap exports)) {})
            (fun addr => by simp [foldl_units_cAddrs_contains]) sym

/-- Check that no OS service symbol of `toolchain` shares an address with a C function imported by
`units`, computing symbol exports at most once and looking up addresses in a hash map. -/
def osApartFast (toolchain : Toolchain) (units : List CompiledUnit) (objects : List Obj.Object)
    (opts : Linker.LinkOptions) : Bool :=
  symbolsApartFast (serviceSymbols toolchain) units objects opts

/-- `osApartFast` agrees with `osApart` on the linker's symbol addresses. -/
theorem osApartFast_eq (toolchain : Toolchain) (units : List CompiledUnit)
    (objects : List Obj.Object) (opts : Linker.LinkOptions) :
    osApartFast toolchain units objects opts =
      osApart toolchain units (symbolAddress objects opts) :=
  symbolsApartFast_eq (serviceSymbols toolchain) units objects opts

/-- Check that no symbol declared by `units` shares an address with a C function imported by
`units`, computing symbol exports at most once and looking up addresses in a hash map. -/
def cApartFast (units : List CompiledUnit) (objects : List Obj.Object) (opts : Linker.LinkOptions) :
    Bool :=
  if units.all (·.cImports.isEmpty) then true
  else
    match symbolExports objects opts with
    | none => true
    | some exports =>
      let addrMap : Std.HashMap String Nat := buildExportMap exports
      let cAddrs : Std.HashSet Nat := units.foldl (collectUnitCAddrs addrMap) {}
      units.all fun unit =>
        unit.interface.exports.all fun decl =>
          match addrMap[decl.name]? with
          | none => true
          | some addr => !cAddrs.contains addr

/-- `cApartFast` agrees with `cApart` on the linker's symbol addresses. -/
theorem cApartFast_eq (units : List CompiledUnit) (objects : List Obj.Object)
    (opts : Linker.LinkOptions) :
    cApartFast units objects opts = cApart units (symbolAddress objects opts) := by
  unfold cApartFast cApart
  split
  · next noC => exact (symbolsApart_noC noC).symm
  · unfold symbolsApart declaredSymbols CompiledUnit.exports
    rw [List.all_map, List.all_flatMap]
    cases hExp : symbolExports objects opts with
    | none => simp [symbolAddress_none_of_exports hExp]
    | some exports =>
      simp only [symbolAddress_eq_map hExp]
      congr 1
      funext u
      congr 1
      funext decl
      exact
        symbolApart_hashMap_eq (units.foldl (collectUnitCAddrs (buildExportMap exports)) {})
          (fun addr => by simp [foldl_units_cAddrs_contains]) decl.name

/-- Link compiled units into a program for a toolchain, or refuse with a message. The linker reads
the units' objects, interfaces and C imports and nothing else: no symbol may be declared twice,
each C function a unit calls must be defined by an object or given an address in `cSymbols`, and
declared by no unit, no symbol a unit declares may be at a C function's address, `init` and
`step` must be declared by some unit with the reactor's signature and not be generic, and with bounded stacks when no
unit calls C on a system whose system calls the program makes itself, the root must have a
starting value written as zero bytes and be passed by reference, and the program's bounds come
from the declarations of `init` and `step` and the reactor's own. -/
@[expose]
public def linkUnits (toolchain : Toolchain) (units : List CompiledUnit) (entry : ProgramEntry)
    (cSymbols : List (String × Nat) := []) : Except String Build := do
  checkRoot toolchain.width entry
  checkSymbols units cSymbols
  let decls : List Core.Decl := CompiledUnit.exports units
  let declOf (sym : String) : Except String Core.Decl :=
    match Core.Decl.find? decls sym with
    | none => .error s!"link: no unit declares {sym}"
    | some decl =>
      if decl.sig = entry.reactorSig ∧ decl.generic = none then .ok decl
      else .error s!"link: {sym} is generic or does not have the signature (&mut root) → Unit"
  let init ← declOf entry.init
  let step ← declOf entry.step
  if
      toolchain.os.serviceCalls.isNone && units.all (·.cImports.isEmpty) &&
        !(init.bounded && step.bounded) then
    throw s!"link: the stack of {entry.init} or {entry.step} is not bounded, though no unit calls C"
  let rootBytes : Nat := entry.root.size toolchain.width
  let stub ← toolchain.entryStub { init := entry.init, step := entry.step, rootBytes }
  let objects : List Obj.Object := units.map (·.object) ++ [stub]
  let opts : Linker.LinkOptions := { entry := toolchain.entrySymbol, cSymbols }
  let image ← toolchain.objectFormat.link objects opts
  let (all, opts') := toolchain.objectFormat.resolveInputs objects opts
  unless
    cApart units (symbolAddress all opts') && osApart toolchain units (symbolAddress all opts') do
    throw "link: a symbol a unit declares or an OS service is at the address of a C function"
  let bounded : Bool := init.bounded && step.bounded
  let constant : Bool := init.cost.terms.isEmpty && step.cost.terms.isEmpty
  let stubSteps : Nat × Nat := toolchain.stubSteps rootBytes
  let codeStack : Nat := toolchain.stubStack rootBytes + max init.stack step.stack
  return { objects, image, executable := toolchain.objectFormat.writeExecutable image, cSymbols,
           codeStack, stackBound := if bounded then some codeStack else none,
           stepBound :=
             if bounded && constant then
               some
                 (Driver.powerOfTwoAbove
                   (max (stubSteps.1 + init.cost.const) (stubSteps.2 + step.cost.const)))
             else none }

/-- Runtime version of `linkUnits` using `cApartFast` so symbol exports are computed once. -/
public def linkUnitsFast (toolchain : Toolchain) (units : List CompiledUnit) (entry : ProgramEntry)
    (cSymbols : List (String × Nat) := []) : Except String Build := do
  checkRoot toolchain.width entry
  checkSymbols units cSymbols
  let decls : List Core.Decl := CompiledUnit.exports units
  let declOf (sym : String) : Except String Core.Decl :=
    match Core.Decl.find? decls sym with
    | none => .error s!"link: no unit declares {sym}"
    | some decl =>
      if decl.sig = entry.reactorSig ∧ decl.generic = none then .ok decl
      else .error s!"link: {sym} is generic or does not have the signature (&mut root) → Unit"
  let init ← declOf entry.init
  let step ← declOf entry.step
  if
      toolchain.os.serviceCalls.isNone && units.all (·.cImports.isEmpty) &&
        !(init.bounded && step.bounded) then
    throw s!"link: the stack of {entry.init} or {entry.step} is not bounded, though no unit calls C"
  let rootBytes : Nat := entry.root.size toolchain.width
  let stub ← toolchain.entryStub { init := entry.init, step := entry.step, rootBytes }
  let objects : List Obj.Object := units.map (·.object) ++ [stub]
  let opts : Linker.LinkOptions := { entry := toolchain.entrySymbol, cSymbols }
  let image ← toolchain.objectFormat.link objects opts
  let (all, opts') := toolchain.objectFormat.resolveInputs objects opts
  unless cApartFast units all opts' && osApartFast toolchain units all opts' do
    throw "link: a symbol a unit declares or an OS service is at the address of a C function"
  let bounded : Bool := init.bounded && step.bounded
  let constant : Bool := init.cost.terms.isEmpty && step.cost.terms.isEmpty
  let stubSteps : Nat × Nat := toolchain.stubSteps rootBytes
  let codeStack : Nat := toolchain.stubStack rootBytes + max init.stack step.stack
  return { objects, image, executable := toolchain.objectFormat.writeExecutable image, cSymbols,
           codeStack, stackBound := if bounded then some codeStack else none,
           stepBound :=
             if bounded && constant then
               some
                 (Driver.powerOfTwoAbove
                   (max (stubSteps.1 + init.cost.const) (stubSteps.2 + step.cost.const)))
             else none }

/-- `linkUnitsFast` equals `linkUnits`. -/
theorem linkUnitsFast_eq (toolchain : Toolchain) (units : List CompiledUnit) (entry : ProgramEntry)
    (cSymbols : List (String × Nat) := []) :
    linkUnitsFast toolchain units entry cSymbols = linkUnits toolchain units entry cSymbols := by
  simp only [linkUnitsFast, linkUnits, cApartFast_eq, osApartFast_eq]

/-- The ledger of the executable `linkUnits` built for `entry` from `units`, named after the
program. It names no theorem, because none covers the executable's bytes yet, and no system calls
or extern contracts, which the caller adds. -/
@[expose]
public def Build.ledger (built : Build) (toolchain : Toolchain) (units : List CompiledUnit)
    (entry : ProgramEntry) : Ledger.Ledger :=
  { program := entry.name, executable := entry.name, size := built.executable.length,
    syscalls := [], cFunctions := Driver.cFunctions units,
    models := Ledger.loaderModel toolchain.objectFormat.name :: Ledger.leanModels,
    theoremName := none, entryCode := toolchain.entryCode, stackBound := built.stackBound,
    instructionBound := built.stepBound.map toString, assumptions := [Ledger.stackAssumption] }

/-! ## Programs built from separately compiled modules -/

/-- One compile of a program: the declarations it is compiled against, the module, the
declarations of the instances the module calls and its unit. The compile of a module computes the
declarations of the instances from the generic declarations among its imports, and an instance is
compiled as a module of one function. This is data. -/
public structure CompileStep where
  /-- the declarations the module is compiled against -/
  imports : List Core.Decl
  /-- the module -/
  module : Core.Module
  /-- the declarations of the instances the module calls, which its compile computes -/
  instances : List Core.Decl := []
  /-- the unit its compile gives -/
  unit : CompiledUnit

/-- The declarations a compile's calls are checked against: its imports and the instances its
module calls. -/
@[expose]
public def CompileStep.known (step : CompileStep) : List Core.Decl :=
  step.imports ++ step.instances

/-- Whether a module is one the headline covers as it is: its functions are not generic and it
calls instances only at arguments without placeholders, or all its functions are generic, so its
unit holds no code and declares only generic functions. -/
@[expose]
public def CompileStep.separable (module : Core.Module) : Bool :=
  (module.fns.all (·.params.isEmpty) && module.instances.all (·.closed)) ||
    module.fns.all (!·.params.isEmpty)

/-- How a compile gives its unit, after the units `units`. A module is compiled by
`Driver.compileUnit`, which computes the declarations of the instances it calls. An instance of a
generic function is compiled by `Driver.compileInstance` in the unit `owner` that defines the
function, one of `units`, against the declarations `Driver.instanceKnown` reads from that unit, as
the module of its one function, which calls each instance the generic body calls at the instance's
arguments. This is proof-only evidence. -/
public inductive CompileStep.Compiles (toolchain : Toolchain) (units : List CompiledUnit) :
    CompileStep → Prop where
  /-- a module, compiled against its imports -/
  |
  module {step : CompileStep} :
    CompileStep.separable step.module = true →
      Driver.importedInstances toolchain.width step.imports step.module.instances =
        .ok step.instances →
      Driver.compileUnit toolchain step.imports step.module = .ok step.unit →
      CompileStep.Compiles toolchain units step
  /-- an instance, compiled in its owner's unit -/
  |
  inst {step : CompileStep} (owner : CompiledUnit) (request : Core.Instance) (generic : Core.Fn) :
    owner ∈ units →
      owner.generics.find? (·.name == request.generic) = some generic →
      Driver.instanceKnown toolchain owner request = .ok step.imports →
      step.module = Driver.instanceModule (Driver.instanceFn owner generic request.symbol request) →
      step.instances = [] →
      Driver.compileInstance toolchain step.imports owner request = .ok step.unit →
      CompileStep.Compiles toolchain units step

/-- A compile after the units `units`: it is compiled against declarations of those units only,
the instances its module calls among them, and gives its unit as `Compiles` says. This is
proof-only evidence. -/
public structure CompileStep.After (toolchain : Toolchain) (units : List CompiledUnit)
    (step : CompileStep) : Prop where
  /-- it is compiled against declarations of the units before it -/
  imports : ∀ decl ∈ step.known, decl ∈ CompiledUnit.exports units
  /-- it gives its unit -/
  compiles : step.Compiles toolchain units

/-- A program compiled one module at a time, as the theorem sees it: `meaning` gives, for each
oracle, the source meanings of the functions of the modules so far, and `units` their compiled
units, in link order. Each module is compiled by `Driver.compileUnit` against declarations of
earlier units only, and its functions' meanings extend those of the earlier modules. Nothing here
joins the bodies of several modules: each step adds one module, seen by its compile only through
the declarations it imports, or the instance of a generic function that `Driver.withInstances`
compiles in the unit of an earlier module, whose meaning is the instance's function. This is
proof-only evidence. -/
public inductive Separate (toolchain : Toolchain) :
    (Oracle → Core.Env) → List CompiledUnit → Prop where
  /-- the program with no modules -/
  | empty : Separate toolchain (fun _ _ _ _ => none) []
  /-- one more module or instance, compiled against declarations of the units before it -/
  |
  add {meaning : Oracle → Core.Env} {units : List CompiledUnit} (step : CompileStep) :
    Separate toolchain meaning units →
      step.After toolchain units →
      Separate toolchain
        (fun oracle => moduleEnv toolchain.width oracle (meaning oracle) step.module)
        (units ++ [step.unit])

end Millipede.Link
