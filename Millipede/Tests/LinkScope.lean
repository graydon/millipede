module

public import Millipede.Link.Built

/-!
# The scope of the theorems of one function and one module

The theorem of one function, `FnBuild.realises`, assumes of the program only that the symbols the
function calls realise their declarations, and the theorem of one module, `UnitBuild.realises`,
only what `UnitLinked` says of the module's own symbols and the declarations it is compiled
against. The guards below pin their statements, the records the claims of the build give, and
the premises of `TypeSound.fn_fits` and `TypeSound.fn_refFree`, so a premise about every symbol of the program cannot be added unseen: seeding one,
such as a hypothesis or a field that every symbol realises its declaration, changes the printed
statement and fails the guard. The shared modularity patterns refuse such a hypothesis, and the
earlier whole-program premise, by name.
-/

open Millipede Millipede.Link

/--
info: Millipede.Link.FnBuild.realises {program : ProgramCode} (claims : FnClaims) (fn : FnBuild program)
  (facts : FnFacts program fn) (callees : ∀ (sym : String), sym ∈ fn.calls → program.Realises sym) :
  program.Realises fn.src.name
-/
#guard_msgs in #check FnBuild.realises

/--
info: Millipede.Link.UnitBuild.realises {program : ProgramCode} (claims : FnClaims) (unit : UnitBuild program)
  (linked : UnitLinked program unit.step) (fn : FnBuild program) : fn ∈ unit.fns → program.Realises fn.src.name
-/
#guard_msgs in #check UnitBuild.realises

/-- The premises `UnitLinked` and `UnitMeans` speak of the module's own functions and the
declarations it is compiled against, and `FnFacts` of the function alone. -/
example (program : ProgramCode) (step : CompileStep) :
    UnitLinked program step ↔
      (Driver.compileUnit X64.linuxToolchain step.imports step.module = .ok step.unit ∧
        step.unit.cImports = [] ∧ program.env.syscalls = X64.linuxToolchain.syscalls ∧
        UnitMeans program step ∧ ∀ decl ∈ step.imports, program.Realises decl.name) :=
  ⟨fun linked => ⟨linked.compiled, linked.noC, linked.syscalls, linked.means, linked.imports⟩,
    fun ⟨compiled, noC, syscalls, means, imports⟩ => ⟨compiled, noC, syscalls, means, imports⟩⟩


/-! The records the claims of the build give, and the claims themselves, pinned so that no
premise about every symbol of the program can be added to them unseen. -/

/--
info: structure Millipede.Link.FnBuild (program : ProgramCode) : Type
number of parameters: 1
fields:
  Millipede.Link.FnBuild.src : Core.Fn
  Millipede.Link.FnBuild.core : Core.Fn
  Millipede.Link.FnBuild.flatFn : Flat.Fn
  Millipede.Link.FnBuild.allocated : Lin.Fn (Lin.Loc X64.Reg)
  Millipede.Link.FnBuild.addr : Nat
  Millipede.Link.FnBuild.inlinable : List Core.Fn
  Millipede.Link.FnBuild.callable : List (String × Core.Sig)
  Millipede.Link.FnBuild.decl : Core.Decl
  Millipede.Link.FnBuild.known : List Core.Decl
  Millipede.Link.FnBuild.placed : program.symbolAddr self.src.name = some self.addr
  Millipede.Link.FnBuild.noCEntry : X64.cEntryAt program.env self.addr = none
  Millipede.Link.FnBuild.sig : program.sigs self.src.name = some self.src.sig
  Millipede.Link.FnBuild.inlined : self.core =
      { name := self.src.name, sig := self.src.sig, body := Inline.inlineExp self.inlinable self.src.body,
        inline := self.src.inline, params := self.src.params }
  Millipede.Link.FnBuild.envMeans : ∀ (g : Core.Fn),
      g ∈ Inline.callees self.inlinable self.src → program.core g.name = Core.Fn.meaning program.coreCtx g
  Millipede.Link.FnBuild.inlinableChecked : ∀ (g : Core.Fn),
      g ∈ Inline.callees self.inlinable self.src → ∃ calls, Inline.checked Core.Width.w64 calls g
  Millipede.Link.FnBuild.fnChecked : Inline.checked Core.Width.w64 self.callable self.src
  Millipede.Link.FnBuild.lowered : Lower.lowerFn Core.Width.w64 self.core = Except.ok self.flatFn
  Millipede.Link.FnBuild.compiled : FlatCompiled self.flatFn self.allocated program.env (program.placementAt self.addr)
  Millipede.Link.FnBuild.dataAligned : ∀ (rsp : BitVec 64),
      (rsp.toNat + 8) % 16 = 0 → X64.dataAddrAt (X64.Frame.ofFn self.allocated) rsp % self.flatFn.dataAlign = 0
  Millipede.Link.FnBuild.dataFits : self.flatFn.dataBytes ≤ (X64.Frame.ofFn self.allocated).dataBytes
  Millipede.Link.FnBuild.callSigs : ∀ (sym : String) (sig : Core.Sig),
      (sym, sig) ∈ Lower.callSites self.core.body → program.sigs sym = some sig
  Millipede.Link.FnBuild.stack : X64.stackNeed (program.placementAt self.addr) self.allocated =
      program.symbolStack self.src.name
  Millipede.Link.FnBuild.declared : Driver.declare X64.linuxToolchain self.known
        { published := self.src, core := self.core, model := Driver.fnCostModel X64.linuxToolchain self.core,
          allocated := self.allocated } =
      Except.ok self.decl
  Millipede.Link.FnBuild.codeLength : Driver.checkCodeLength X64.linuxToolchain
        (Driver.fnCostModel X64.linuxToolchain self.core) self.core self.allocated =
      Except.ok ()
  Millipede.Link.FnBuild.cost : program.symbolCost self.src.name = self.decl.bound
  Millipede.Link.FnBuild.knownCost : ∀ (sym : String) (d : Core.Decl),
      Core.Decl.find? self.known sym = some d → program.symbolCost sym = d.bound
constructor:
  Millipede.Link.FnBuild.mk {program : ProgramCode} (src core : Core.Fn) (flatFn : Flat.Fn)
    (allocated : Lin.Fn (Lin.Loc X64.Reg)) (addr : Nat) (inlinable : List Core.Fn) (callable : List (String × Core.Sig))
    (decl : Core.Decl) (known : List Core.Decl) (placed : program.symbolAddr src.name = some addr)
    (noCEntry : X64.cEntryAt program.env addr = none) (sig : program.sigs src.name = some src.sig)
    (inlined :
      core =
        { name := src.name, sig := src.sig, body := Inline.inlineExp inlinable src.body, inline := src.inline,
          params := src.params })
    (envMeans :
      ∀ (g : Core.Fn), g ∈ Inline.callees inlinable src → program.core g.name = Core.Fn.meaning program.coreCtx g)
    (inlinableChecked :
      ∀ (g : Core.Fn), g ∈ Inline.callees inlinable src → ∃ calls, Inline.checked Core.Width.w64 calls g)
    (fnChecked : Inline.checked Core.Width.w64 callable src)
    (lowered : Lower.lowerFn Core.Width.w64 core = Except.ok flatFn)
    (compiled : FlatCompiled flatFn allocated program.env (program.placementAt addr))
    (dataAligned :
      ∀ (rsp : BitVec 64),
        (rsp.toNat + 8) % 16 = 0 → X64.dataAddrAt (X64.Frame.ofFn allocated) rsp % flatFn.dataAlign = 0)
    (dataFits : flatFn.dataBytes ≤ (X64.Frame.ofFn allocated).dataBytes)
    (callSigs : ∀ (sym : String) (sig : Core.Sig), (sym, sig) ∈ Lower.callSites core.body → program.sigs sym = some sig)
    (stack : X64.stackNeed (program.placementAt addr) allocated = program.symbolStack src.name)
    (declared :
      Driver.declare X64.linuxToolchain known
          { published := src, core := core, model := Driver.fnCostModel X64.linuxToolchain core,
            allocated := allocated } =
        Except.ok decl)
    (codeLength :
      Driver.checkCodeLength X64.linuxToolchain (Driver.fnCostModel X64.linuxToolchain core) core allocated =
        Except.ok ())
    (cost : program.symbolCost src.name = decl.bound)
    (knownCost :
      ∀ (sym : String) (d : Core.Decl), Core.Decl.find? known sym = some d → program.symbolCost sym = d.bound) :
    FnBuild program
-/
#guard_msgs in #print FnBuild

/--
info: structure Millipede.Link.UnitBuild (program : ProgramCode) : Type
number of parameters: 1
fields:
  Millipede.Link.UnitBuild.step : CompileStep
  Millipede.Link.UnitBuild.parts : Driver.UnitParts X64.linuxToolchain
  Millipede.Link.UnitBuild.partsOk : Driver.compileUnitParts X64.linuxToolchain self.step.imports self.step.module =
      Except.ok self.parts
  Millipede.Link.UnitBuild.fns : List (FnBuild program)
  Millipede.Link.UnitBuild.srcs : List.map (fun x => x.src) self.fns =
      List.filter (fun x => x.params.isEmpty) self.step.module.fns
  Millipede.Link.UnitBuild.cores : ∀ (fn : FnBuild program), fn ∈ self.fns → fn.core ∈ self.parts.rewritten.fns
  Millipede.Link.UnitBuild.calls : ∀ (index : Nat) (fn : FnBuild program),
      self.fns[index]? = some fn →
        ∀ (sym : String),
          sym ∈ fn.calls →
            (∃ earlier, earlier < index ∧ Option.map (fun x => x.src.name) self.fns[earlier]? = some sym) ∨
              (∃ decl, decl ∈ self.step.imports ∧ decl.name = sym) ∨ sym ∈ self.step.unit.cImports
  Millipede.Link.UnitBuild.inlinable : ∀ (index : Nat) (fn : FnBuild program),
      self.fns[index]? = some fn →
        fn.inlinable = Inline.visible self.step.imports (List.map (fun x => x.src) (List.take index self.fns))
constructor:
  Millipede.Link.UnitBuild.mk {program : ProgramCode} (step : CompileStep) (parts : Driver.UnitParts X64.linuxToolchain)
    (partsOk : Driver.compileUnitParts X64.linuxToolchain step.imports step.module = Except.ok parts)
    (fns : List (FnBuild program))
    (srcs : List.map (fun x => x.src) fns = List.filter (fun x => x.params.isEmpty) step.module.fns)
    (cores : ∀ (fn : FnBuild program), fn ∈ fns → fn.core ∈ parts.rewritten.fns)
    (calls :
      ∀ (index : Nat) (fn : FnBuild program),
        fns[index]? = some fn →
          ∀ (sym : String),
            sym ∈ fn.calls →
              (∃ earlier, earlier < index ∧ Option.map (fun x => x.src.name) fns[earlier]? = some sym) ∨
                (∃ decl, decl ∈ step.imports ∧ decl.name = sym) ∨ sym ∈ step.unit.cImports)
    (inlinable :
      ∀ (index : Nat) (fn : FnBuild program),
        fns[index]? = some fn →
          fn.inlinable = Inline.visible step.imports (List.map (fun x => x.src) (List.take index fns))) :
    UnitBuild program
-/
#guard_msgs in #print UnitBuild

/--
info: structure Millipede.Link.FnFacts (program : ProgramCode) (fn : FnBuild program) : Prop
number of parameters: 2
fields:
  Millipede.Link.FnFacts.source : program.core fn.src.name = Core.Fn.meaning program.coreCtx fn.src
  Millipede.Link.FnFacts.noExterns : Lower.externSites fn.core.body = []
  Millipede.Link.FnFacts.checked : Check.fn Core.Width.w64 (Lower.callSites fn.core.body) fn.core = Except.ok () ∧
      Borrow.fn Core.Width.w64 fn.core = Except.ok ()
  Millipede.Link.FnFacts.syscalls : ∀ (number : Nat) (sig : Core.Sig),
      (number, sig) ∈ Lower.syscallSites fn.core.body →
        Lower.SyscallAgrees Core.Width.w64 program.env.syscalls number sig
constructor:
  Millipede.Link.FnFacts.mk {program : ProgramCode} {fn : FnBuild program}
    (source : program.core fn.src.name = Core.Fn.meaning program.coreCtx fn.src)
    (noExterns : Lower.externSites fn.core.body = [])
    (checked :
      Check.fn Core.Width.w64 (Lower.callSites fn.core.body) fn.core = Except.ok () ∧
        Borrow.fn Core.Width.w64 fn.core = Except.ok ())
    (syscalls :
      ∀ (number : Nat) (sig : Core.Sig),
        (number, sig) ∈ Lower.syscallSites fn.core.body →
          Lower.SyscallAgrees Core.Width.w64 program.env.syscalls number sig) :
    FnFacts program fn
-/
#guard_msgs in #print FnFacts

/--
info: structure Millipede.Link.UnitMeans (program : ProgramCode) (step : CompileStep) : Prop
number of parameters: 2
fields:
  Millipede.Link.UnitMeans.own : ∀ (f : Core.Fn),
      f ∈ step.module.fns → program.core f.name = Core.Fn.meaning program.coreCtx f
  Millipede.Link.UnitMeans.published : ∀ (decl : Core.Decl),
      decl ∈ step.imports →
        ∀ (body : Core.Fn), decl.inlineBody = some body → program.core body.name = Core.Fn.meaning program.coreCtx body
constructor:
  Millipede.Link.UnitMeans.mk {program : ProgramCode} {step : CompileStep}
    (own : ∀ (f : Core.Fn), f ∈ step.module.fns → program.core f.name = Core.Fn.meaning program.coreCtx f)
    (published :
      ∀ (decl : Core.Decl),
        decl ∈ step.imports →
          ∀ (body : Core.Fn),
            decl.inlineBody = some body → program.core body.name = Core.Fn.meaning program.coreCtx body) :
    UnitMeans program step
-/
#guard_msgs in #print UnitMeans

/--
info: structure Millipede.Link.UnitPlaced (program : ProgramCode) (step : CompileStep) : Prop
number of parameters: 2
fields:
  Millipede.Link.UnitPlaced.code : ∀ (parts : Driver.UnitParts X64.linuxToolchain),
      Driver.compileUnitParts X64.linuxToolchain step.imports step.module = Except.ok parts →
        ∀ (allocated : Lin.Fn (Lin.Loc X64.linuxToolchain.Reg)),
          allocated ∈ parts.allocated.fns →
            ∃ addr,
              program.symbolAddr allocated.name = some addr ∧
                X64.cEntryAt program.env addr = none ∧
                  ∃ instrs asm bytes,
                    X64.select allocated = Except.ok instrs ∧
                      X64.assemble instrs = Except.ok asm ∧
                        X64.patchedBytes (program.placementAt addr) asm = some bytes ∧
                          { base := addr, bytes := bytes } ∈ program.code
  Millipede.Link.UnitPlaced.decls : ∀ (decl : Core.Decl),
      decl ∈ step.unit.interface.exports ++ step.imports →
        program.sigs decl.name = some decl.sig ∧
          program.symbolStack decl.name = decl.stack ∧ program.symbolCost decl.name = decl.bound
  Millipede.Link.UnitPlaced.syscalls : program.env.syscalls = X64.linuxToolchain.syscalls
constructor:
  Millipede.Link.UnitPlaced.mk {program : ProgramCode} {step : CompileStep}
    (code :
      ∀ (parts : Driver.UnitParts X64.linuxToolchain),
        Driver.compileUnitParts X64.linuxToolchain step.imports step.module = Except.ok parts →
          ∀ (allocated : Lin.Fn (Lin.Loc X64.linuxToolchain.Reg)),
            allocated ∈ parts.allocated.fns →
              ∃ addr,
                program.symbolAddr allocated.name = some addr ∧
                  X64.cEntryAt program.env addr = none ∧
                    ∃ instrs asm bytes,
                      X64.select allocated = Except.ok instrs ∧
                        X64.assemble instrs = Except.ok asm ∧
                          X64.patchedBytes (program.placementAt addr) asm = some bytes ∧
                            { base := addr, bytes := bytes } ∈ program.code)
    (decls :
      ∀ (decl : Core.Decl),
        decl ∈ step.unit.interface.exports ++ step.imports →
          program.sigs decl.name = some decl.sig ∧
            program.symbolStack decl.name = decl.stack ∧ program.symbolCost decl.name = decl.bound)
    (syscalls : program.env.syscalls = X64.linuxToolchain.syscalls) : UnitPlaced program step
-/
#guard_msgs in #print UnitPlaced

/--
info: @unitBuilt : ∀ {program : ProgramCode} {step : CompileStep}, UnitSetting program step → ∃ unit, unit.step = step
-/
#guard_msgs in #check @unitBuilt

/--
info: structure Millipede.Link.UnitSetting (program : ProgramCode) (step : CompileStep) : Prop
number of parameters: 2
fields:
  Millipede.Link.UnitSetting.concrete : Driver.concrete step.module = true
  Millipede.Link.UnitSetting.distinct : (List.map (fun x => x.name) step.module.fns).Nodup
  Millipede.Link.UnitSetting.compiled : Driver.compileUnit X64.linuxToolchain step.imports step.module =
      Except.ok step.unit
  Millipede.Link.UnitSetting.noC : step.unit.cImports = []
  Millipede.Link.UnitSetting.placed : UnitPlaced program step
  Millipede.Link.UnitSetting.means : UnitMeans program step
constructor:
  Millipede.Link.UnitSetting.mk {program : ProgramCode} {step : CompileStep}
    (concrete : Driver.concrete step.module = true) (distinct : (List.map (fun x => x.name) step.module.fns).Nodup)
    (compiled : Driver.compileUnit X64.linuxToolchain step.imports step.module = Except.ok step.unit)
    (noC : step.unit.cImports = []) (placed : UnitPlaced program step) (means : UnitMeans program step) :
    UnitSetting program step
-/
#guard_msgs in #print UnitSetting

/--
info: @programBuilt : ∀ {run : HeadlineRun},
  HeadlineRun.Assumptions X64.linux run →
    ∀ {steps : List CompileStep}, Steps X64.linuxToolchain run.units steps → Nonempty (ProgramBuilt run steps)
-/
#guard_msgs in #check @programBuilt

/--
info: structure Millipede.Link.ProgramBuilt (run : HeadlineRun) (steps : List CompileStep) : Type
number of parameters: 2
fields:
  Millipede.Link.ProgramBuilt.program : ProgramCode
  Millipede.Link.ProgramBuilt.env : self.program.env = run.env
  Millipede.Link.ProgramBuilt.core : self.program.core = run.meaning run.oracle
  Millipede.Link.ProgramBuilt.units : ∀ (step : CompileStep), step ∈ steps → UnitPlaced self.program step
  Millipede.Link.ProgramBuilt.placement : Backend.Placement
  Millipede.Link.ProgramBuilt.asm : X64.AsmOut
  Millipede.Link.ProgramBuilt.bytes : List UInt8
  Millipede.Link.ProgramBuilt.assembled : X64.assemble (X64.reactorInstrs run.stub) = Except.ok self.asm
  Millipede.Link.ProgramBuilt.patched : X64.patchedBytes self.placement self.asm = some self.bytes
  Millipede.Link.ProgramBuilt.piece : { base := self.placement.codeBase, bytes := self.bytes } ∈ self.placement.code
  Millipede.Link.ProgramBuilt.start : X64.codeAddr self.placement self.asm 0 = BitVec.ofNat 64 run.loaded.entry
  Millipede.Link.ProgramBuilt.code : self.placement.code = self.program.code
  Millipede.Link.ProgramBuilt.symbols : self.placement.symbolAddr = self.program.symbolAddr
  Millipede.Link.ProgramBuilt.codeIn : X64.CodeIn run.env run.loaded.memory self.program.code
  Millipede.Link.ProgramBuilt.entries : ∀ (sym : String),
      sym = run.entry.init ∨ sym = run.entry.step →
        (∃ step, step ∈ steps ∧ ∃ f, f ∈ step.module.fns ∧ f.name = sym) ∧
          (∃ addr, self.program.symbolAddr sym = some addr) ∧
            self.program.sigs sym = some run.entry.reactorSig ∧
              X64.reactorStack run.rootBytes + self.program.symbolStack sym ≤ run.config.stackSize ∧
                ∀ (bound : Nat),
                  run.built.stackBound = some bound →
                    X64.reactorStack run.rootBytes + self.program.symbolStack sym ≤ bound
  Millipede.Link.ProgramBuilt.initSteps : ∀ (bound : Nat),
      run.built.stepBound = some bound →
        ∃ cost, self.program.symbolCost run.entry.init = some cost ∧ (X64.reactorSteps run.rootBytes).fst + cost ≤ bound
  Millipede.Link.ProgramBuilt.stepSteps : ∀ (bound : Nat),
      run.built.stepBound = some bound →
        ∃ cost, self.program.symbolCost run.entry.step = some cost ∧ (X64.reactorSteps run.rootBytes).snd + cost ≤ bound
constructor:
  Millipede.Link.ProgramBuilt.mk {run : HeadlineRun} {steps : List CompileStep} (program : ProgramCode)
    (env : program.env = run.env) (core : program.core = run.meaning run.oracle)
    (units : ∀ (step : CompileStep), step ∈ steps → UnitPlaced program step) (placement : Backend.Placement)
    (asm : X64.AsmOut) (bytes : List UInt8) (assembled : X64.assemble (X64.reactorInstrs run.stub) = Except.ok asm)
    (patched : X64.patchedBytes placement asm = some bytes)
    (piece : { base := placement.codeBase, bytes := bytes } ∈ placement.code)
    (start : X64.codeAddr placement asm 0 = BitVec.ofNat 64 run.loaded.entry) (code : placement.code = program.code)
    (symbols : placement.symbolAddr = program.symbolAddr) (codeIn : X64.CodeIn run.env run.loaded.memory program.code)
    (entries :
      ∀ (sym : String),
        sym = run.entry.init ∨ sym = run.entry.step →
          (∃ step, step ∈ steps ∧ ∃ f, f ∈ step.module.fns ∧ f.name = sym) ∧
            (∃ addr, program.symbolAddr sym = some addr) ∧
              program.sigs sym = some run.entry.reactorSig ∧
                X64.reactorStack run.rootBytes + program.symbolStack sym ≤ run.config.stackSize ∧
                  ∀ (bound : Nat),
                    run.built.stackBound = some bound →
                      X64.reactorStack run.rootBytes + program.symbolStack sym ≤ bound)
    (initSteps :
      ∀ (bound : Nat),
        run.built.stepBound = some bound →
          ∃ cost, program.symbolCost run.entry.init = some cost ∧ (X64.reactorSteps run.rootBytes).fst + cost ≤ bound)
    (stepSteps :
      ∀ (bound : Nat),
        run.built.stepBound = some bound →
          ∃ cost, program.symbolCost run.entry.step = some cost ∧ (X64.reactorSteps run.rootBytes).snd + cost ≤ bound) :
    ProgramBuilt run steps
-/
#guard_msgs in #print ProgramBuilt

/--
info: structure Millipede.Link.ProgramCode.Realises (program : ProgramCode) (sym : String) : Prop
number of parameters: 2
fields:
  Millipede.Link.ProgramCode.Realises.code : ∀ (addr : Nat),
      program.symbolAddr sym = some addr →
        RealisesWithin (program.site addr sym) (program.symbolCost sym) (program.canonical sym)
  Millipede.Link.ProgramCode.Realises.noC : ∀ (addr : Nat),
      program.symbolAddr sym = some addr → X64.cEntryAt program.env addr = none
  Millipede.Link.ProgramCode.Realises.stackRoom : ∀ (addr : Nat),
      program.symbolAddr sym = some addr → 8 ≤ program.symbolStack sym
  Millipede.Link.ProgramCode.Realises.typed : ∀ (sig : Core.Sig),
      program.sigs sym = some sig → TypeSound.MeaningFits sig (program.core sym)
  Millipede.Link.ProgramCode.Realises.appends : ∀ (args : List Core.Val) (world : World) (r : Core.CallResult),
      program.core sym args world = some r → world <+: r.world
  Millipede.Link.ProgramCode.Realises.refFree : Inline.RefFree (program.core sym)
constructor:
  Millipede.Link.ProgramCode.Realises.mk {program : ProgramCode} {sym : String}
    (code :
      ∀ (addr : Nat),
        program.symbolAddr sym = some addr →
          RealisesWithin (program.site addr sym) (program.symbolCost sym) (program.canonical sym))
    (noC : ∀ (addr : Nat), program.symbolAddr sym = some addr → X64.cEntryAt program.env addr = none)
    (stackRoom : ∀ (addr : Nat), program.symbolAddr sym = some addr → 8 ≤ program.symbolStack sym)
    (typed : ∀ (sig : Core.Sig), program.sigs sym = some sig → TypeSound.MeaningFits sig (program.core sym))
    (appends :
      ∀ (args : List Core.Val) (world : World) (r : Core.CallResult),
        program.core sym args world = some r → world <+: r.world)
    (refFree : Inline.RefFree (program.core sym)) : program.Realises sym
-/
#guard_msgs in #print ProgramCode.Realises

/--
info: structure Millipede.TypeSound.FnPremises (ctx : Core.Ctx) (f : Core.Fn) : Prop
number of parameters: 2
fields:
  Millipede.TypeSound.FnPremises.width : ctx.width = Core.Width.w64
  Millipede.TypeSound.FnPremises.checked : Check.fn Core.Width.w64 (Lower.callSites f.body) f = Except.ok ()
  Millipede.TypeSound.FnPremises.borrowed : Borrow.fn Core.Width.w64 f = Except.ok ()
  Millipede.TypeSound.FnPremises.calls : ∀ (sym : String) (sig : Core.Sig),
      (sym, sig) ∈ Lower.callSites f.body → TypeSound.MeaningFits sig (ctx.env sym)
  Millipede.TypeSound.FnPremises.calleesRefFree : ∀ (sym : String), sym ∈ f.body.callees → Inline.RefFree (ctx.env sym)
constructor:
  Millipede.TypeSound.FnPremises.mk {ctx : Core.Ctx} {f : Core.Fn} (width : ctx.width = Core.Width.w64)
    (checked : Check.fn Core.Width.w64 (Lower.callSites f.body) f = Except.ok ())
    (borrowed : Borrow.fn Core.Width.w64 f = Except.ok ())
    (calls :
      ∀ (sym : String) (sig : Core.Sig), (sym, sig) ∈ Lower.callSites f.body → TypeSound.MeaningFits sig (ctx.env sym))
    (calleesRefFree : ∀ (sym : String), sym ∈ f.body.callees → Inline.RefFree (ctx.env sym)) :
    TypeSound.FnPremises ctx f
-/
#guard_msgs in #print TypeSound.FnPremises
