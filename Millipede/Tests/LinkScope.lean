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
info: Millipede.Link.FnBuild.realises {L : LinkTarget} {program : ProgramCode L} (proved : L.Facts) (fn : FnBuild program)
  (facts : FnFacts program fn) (callees : ∀ (sym : String), sym ∈ fn.sourceCalls → program.Realises sym) :
  program.Realises fn.src.name
-/
#guard_msgs in
#check FnBuild.realises

/--
info: Millipede.Link.UnitBuild.realises {L : LinkTarget} {program : ProgramCode L} (proved : L.Facts)
  (unit : UnitBuild program) (linked : UnitLinked program unit.step) (fn : FnBuild program) :
  fn ∈ unit.fns → program.Realises fn.src.name
-/
#guard_msgs in
#check UnitBuild.realises

/-- The premises `UnitLinked` and `UnitMeans` speak of the module's own functions and the
declarations it is compiled against, and `FnFacts` of the function alone. -/
example {L : LinkTarget} (program : ProgramCode L) (step : CompileStep) :
    UnitLinked program step ↔
      ((∀ parts : Driver.UnitParts L.toolchain,
          Driver.compileUnitParts L.toolchain step.imports step.module = .ok parts →
            ∀ fn ∈ parts.rewritten.fns,
              ∀ sym sig, (sym, sig) ∈ Lower.externSites fn.body → program.CFn sym sig) ∧
        L.syscalls program.env = L.toolchain.syscalls ∧
        ServiceProgramSpec program ∧
        UnitMeans program step ∧
        ∀ decl ∈ step.known, decl.generic = none → program.Realises decl.name) :=
  ⟨fun linked => ⟨linked.externs, linked.syscalls, linked.services, linked.means, linked.imports⟩,
    fun ⟨externs, syscalls, services, means, imports⟩ =>
    ⟨externs, syscalls, means, imports, services⟩⟩

/-! The records the claims of the build give, and the claims themselves, pinned so that no
premise about every symbol of the program can be added to them unseen. -/

/--
info: structure Millipede.Link.FnBuild {L : LinkTarget} (program : ProgramCode L) : Type
number of parameters: 2
fields:
  Millipede.Link.FnBuild.src : Core.Fn
  Millipede.Link.FnBuild.core : Core.Fn
  Millipede.Link.FnBuild.flatFn : Flat.Fn
  Millipede.Link.FnBuild.allocated : Lin.Fn (Lin.Loc L.Reg)
  Millipede.Link.FnBuild.addr : Nat
  Millipede.Link.FnBuild.inlinable : List Core.Fn
  Millipede.Link.FnBuild.callable : List (String × Core.Sig)
  Millipede.Link.FnBuild.decl : Core.Decl
  Millipede.Link.FnBuild.known : List Core.Decl
  Millipede.Link.FnBuild.placed : program.symbolAddr self.src.name = some self.addr
  Millipede.Link.FnBuild.noCEntry : L.cCall program.env self.addr = none
  Millipede.Link.FnBuild.sig : program.sigs self.src.name = some self.src.sig
  Millipede.Link.FnBuild.inlined : self.core =
      { name := self.src.name, sig := self.src.sig, body := Inline.inlineExp self.inlinable self.src.body,
        inline := self.src.inline, params := self.src.params, labels := self.src.labels }
  Millipede.Link.FnBuild.envMeans : ∀ (g : Core.Fn),
      g ∈ Inline.callees self.inlinable self.src → program.core g.name = Core.Fn.meaning program.coreCtx g
  Millipede.Link.FnBuild.inlinableChecked : ∀ (g : Core.Fn),
      g ∈ Inline.callees self.inlinable self.src → ∃ calls, Inline.checked L.width calls g
  Millipede.Link.FnBuild.fnChecked : Inline.checked L.width self.callable self.src
  Millipede.Link.FnBuild.lowered : Lower.lowerFn L.width self.core = Except.ok self.flatFn
  Millipede.Link.FnBuild.compiled : FlatCompiled self.flatFn self.allocated program.env (program.placementAt self.addr)
  Millipede.Link.FnBuild.dataAligned : ∀ (sp : BitVec L.wordBits),
      (sp.toNat + L.retBytes) % 16 = 0 → L.dataAddrAt (L.frameOf self.allocated) sp % self.flatFn.dataAlign = 0
  Millipede.Link.FnBuild.dataFits : self.flatFn.dataBytes ≤ (L.frameOf self.allocated).dataBytes
  Millipede.Link.FnBuild.callSigs : ∀ (sym : String) (sig : Core.Sig),
      (sym, sig) ∈ Lower.callSites self.core.body → program.sigs sym = some sig
  Millipede.Link.FnBuild.stack : L.stackNeed (program.placementAt self.addr) self.allocated ≤
      program.symbolStack self.src.name
  Millipede.Link.FnBuild.declared : Driver.declare L.toolchain self.known
        { published := self.src, core := self.core, model := Driver.fnCostModel L.toolchain self.core,
          allocated := self.allocated } =
      Except.ok self.decl
  Millipede.Link.FnBuild.codeLength : Driver.checkCodeLength L.toolchain (Driver.fnCostModel L.toolchain self.core)
        self.core self.allocated =
      Except.ok ()
  Millipede.Link.FnBuild.cost : ∀ (n : Nat),
      program.symbolCost self.src.name = some n → ∃ b, self.decl.bound = some b ∧ b ≤ n
  Millipede.Link.FnBuild.knownCost : ∀ (sym : String) (d : Core.Decl),
      Core.Decl.find? self.known sym = some d → program.symbolCost sym = d.bound
  Millipede.Link.FnBuild.sized : ∀ (b : Core.SizeLin),
      program.symbolSized self.src.name = some b →
        ∃ b', self.decl.sizeCost = some b' ∧ ∀ (sizes : List Nat), b'.eval sizes ≤ b.eval sizes
  Millipede.Link.FnBuild.knownSized : ∀ (sym : String) (d : Core.Decl),
      Core.Decl.find? self.known sym = some d → program.symbolSized sym = d.sizeCost
  Millipede.Link.FnBuild.codeCalls : ∀ (sym : String),
      sym ∈ Backend.callSyms self.allocated.code →
        sym ∈ self.core.body.callees ∨
          sym ∈ List.map (fun x => x.fst) (Lower.externSites self.core.body) ∨
            program.servicesEnabled = true ∧ sym ∈ serviceSymbols L.toolchain
  Millipede.Link.FnBuild.calleesNotService : ∀ (sym : String),
      sym ∈ self.core.body.callees → ¬sym ∈ serviceSymbols L.toolchain
constructor:
  Millipede.Link.FnBuild.mk {L : LinkTarget} {program : ProgramCode L} (src core : Core.Fn) (flatFn : Flat.Fn)
    (allocated : Lin.Fn (Lin.Loc L.Reg)) (addr : Nat) (inlinable : List Core.Fn) (callable : List (String × Core.Sig))
    (decl : Core.Decl) (known : List Core.Decl) (placed : program.symbolAddr src.name = some addr)
    (noCEntry : L.cCall program.env addr = none) (sig : program.sigs src.name = some src.sig)
    (inlined :
      core =
        { name := src.name, sig := src.sig, body := Inline.inlineExp inlinable src.body, inline := src.inline,
          params := src.params, labels := src.labels })
    (envMeans :
      ∀ (g : Core.Fn), g ∈ Inline.callees inlinable src → program.core g.name = Core.Fn.meaning program.coreCtx g)
    (inlinableChecked : ∀ (g : Core.Fn), g ∈ Inline.callees inlinable src → ∃ calls, Inline.checked L.width calls g)
    (fnChecked : Inline.checked L.width callable src) (lowered : Lower.lowerFn L.width core = Except.ok flatFn)
    (compiled : FlatCompiled flatFn allocated program.env (program.placementAt addr))
    (dataAligned :
      ∀ (sp : BitVec L.wordBits),
        (sp.toNat + L.retBytes) % 16 = 0 → L.dataAddrAt (L.frameOf allocated) sp % flatFn.dataAlign = 0)
    (dataFits : flatFn.dataBytes ≤ (L.frameOf allocated).dataBytes)
    (callSigs : ∀ (sym : String) (sig : Core.Sig), (sym, sig) ∈ Lower.callSites core.body → program.sigs sym = some sig)
    (stack : L.stackNeed (program.placementAt addr) allocated ≤ program.symbolStack src.name)
    (declared :
      Driver.declare L.toolchain known
          { published := src, core := core, model := Driver.fnCostModel L.toolchain core, allocated := allocated } =
        Except.ok decl)
    (codeLength :
      Driver.checkCodeLength L.toolchain (Driver.fnCostModel L.toolchain core) core allocated = Except.ok ())
    (cost : ∀ (n : Nat), program.symbolCost src.name = some n → ∃ b, decl.bound = some b ∧ b ≤ n)
    (knownCost :
      ∀ (sym : String) (d : Core.Decl), Core.Decl.find? known sym = some d → program.symbolCost sym = d.bound)
    (sized :
      ∀ (b : Core.SizeLin),
        program.symbolSized src.name = some b →
          ∃ b', decl.sizeCost = some b' ∧ ∀ (sizes : List Nat), b'.eval sizes ≤ b.eval sizes)
    (knownSized :
      ∀ (sym : String) (d : Core.Decl), Core.Decl.find? known sym = some d → program.symbolSized sym = d.sizeCost)
    (codeCalls :
      ∀ (sym : String),
        sym ∈ Backend.callSyms allocated.code →
          sym ∈ core.body.callees ∨
            sym ∈ List.map (fun x => x.fst) (Lower.externSites core.body) ∨
              program.servicesEnabled = true ∧ sym ∈ serviceSymbols L.toolchain)
    (calleesNotService : ∀ (sym : String), sym ∈ core.body.callees → ¬sym ∈ serviceSymbols L.toolchain) :
    FnBuild program
-/
#guard_msgs in
#print FnBuild

/--
info: structure Millipede.Link.UnitBuild {L : LinkTarget} (program : ProgramCode L) : Type
number of parameters: 2
fields:
  Millipede.Link.UnitBuild.step : CompileStep
  Millipede.Link.UnitBuild.parts : Driver.UnitParts L.toolchain
  Millipede.Link.UnitBuild.partsOk : Driver.compileUnitParts L.toolchain self.step.imports self.step.module =
      Except.ok self.parts
  Millipede.Link.UnitBuild.fns : List (FnBuild program)
  Millipede.Link.UnitBuild.srcs : List.map (fun x => x.src) self.fns =
      List.filter (fun x => x.params.isEmpty) self.step.module.fns
  Millipede.Link.UnitBuild.cores : ∀ (fn : FnBuild program), fn ∈ self.fns → fn.core ∈ self.parts.rewritten.fns
  Millipede.Link.UnitBuild.calls : ∀ (index : Nat) (fn : FnBuild program),
      self.fns[index]? = some fn →
        ∀ (sym : String),
          sym ∈ fn.sourceCalls →
            (∃ earlier, earlier < index ∧ Option.map (fun x => x.src.name) self.fns[earlier]? = some sym) ∨
              ∃ decl, decl ∈ self.step.known ∧ decl.name = sym ∧ decl.generic = none
  Millipede.Link.UnitBuild.inlinable : ∀ (index : Nat) (fn : FnBuild program),
      self.fns[index]? = some fn →
        fn.inlinable = Inline.visible self.step.imports (List.map (fun x => x.src) (List.take index self.fns))
constructor:
  Millipede.Link.UnitBuild.mk {L : LinkTarget} {program : ProgramCode L} (step : CompileStep)
    (parts : Driver.UnitParts L.toolchain)
    (partsOk : Driver.compileUnitParts L.toolchain step.imports step.module = Except.ok parts)
    (fns : List (FnBuild program))
    (srcs : List.map (fun x => x.src) fns = List.filter (fun x => x.params.isEmpty) step.module.fns)
    (cores : ∀ (fn : FnBuild program), fn ∈ fns → fn.core ∈ parts.rewritten.fns)
    (calls :
      ∀ (index : Nat) (fn : FnBuild program),
        fns[index]? = some fn →
          ∀ (sym : String),
            sym ∈ fn.sourceCalls →
              (∃ earlier, earlier < index ∧ Option.map (fun x => x.src.name) fns[earlier]? = some sym) ∨
                ∃ decl, decl ∈ step.known ∧ decl.name = sym ∧ decl.generic = none)
    (inlinable :
      ∀ (index : Nat) (fn : FnBuild program),
        fns[index]? = some fn →
          fn.inlinable = Inline.visible step.imports (List.map (fun x => x.src) (List.take index fns))) :
    UnitBuild program
-/
#guard_msgs in
#print UnitBuild

/--
info: structure Millipede.Link.FnFacts {L : LinkTarget} (program : ProgramCode L) (fn : FnBuild program) : Prop
number of parameters: 3
fields:
  Millipede.Link.FnFacts.source : program.core fn.src.name = Core.Fn.meaning program.coreCtx fn.src
  Millipede.Link.FnFacts.externs : ∀ (sym : String) (sig : Core.Sig),
      (sym, sig) ∈ Lower.externSites fn.core.body → program.CFn sym sig
  Millipede.Link.FnFacts.checked : Check.fn L.width (Lower.callSites fn.core.body) fn.core = Except.ok () ∧
      Borrow.fn L.width fn.core = Except.ok ()
  Millipede.Link.FnFacts.syscalls : ∀ (number : Nat) (sig : Core.Sig),
      (number, sig) ∈ Lower.syscallSites fn.core.body → Lower.SyscallAgrees L.width (L.syscalls program.env) number sig
  Millipede.Link.FnFacts.services : ServiceProgramSpec program
constructor:
  Millipede.Link.FnFacts.mk {L : LinkTarget} {program : ProgramCode L} {fn : FnBuild program}
    (source : program.core fn.src.name = Core.Fn.meaning program.coreCtx fn.src)
    (externs : ∀ (sym : String) (sig : Core.Sig), (sym, sig) ∈ Lower.externSites fn.core.body → program.CFn sym sig)
    (checked :
      Check.fn L.width (Lower.callSites fn.core.body) fn.core = Except.ok () ∧ Borrow.fn L.width fn.core = Except.ok ())
    (syscalls :
      ∀ (number : Nat) (sig : Core.Sig),
        (number, sig) ∈ Lower.syscallSites fn.core.body →
          Lower.SyscallAgrees L.width (L.syscalls program.env) number sig)
    (services : ServiceProgramSpec program) : FnFacts program fn
-/
#guard_msgs in
#print FnFacts

/--
info: structure Millipede.Link.UnitMeans {L : LinkTarget} (program : ProgramCode L) (step : CompileStep) : Prop
number of parameters: 3
fields:
  Millipede.Link.UnitMeans.own : ∀ (f : Core.Fn),
      f ∈ step.module.fns → program.core f.name = Core.Fn.meaning program.coreCtx f
  Millipede.Link.UnitMeans.published : ∀ (decl : Core.Decl),
      decl ∈ step.imports →
        ∀ (body : Core.Fn), decl.inlineBody = some body → program.core body.name = Core.Fn.meaning program.coreCtx body
constructor:
  Millipede.Link.UnitMeans.mk {L : LinkTarget} {program : ProgramCode L} {step : CompileStep}
    (own : ∀ (f : Core.Fn), f ∈ step.module.fns → program.core f.name = Core.Fn.meaning program.coreCtx f)
    (published :
      ∀ (decl : Core.Decl),
        decl ∈ step.imports →
          ∀ (body : Core.Fn),
            decl.inlineBody = some body → program.core body.name = Core.Fn.meaning program.coreCtx body) :
    UnitMeans program step
-/
#guard_msgs in
#print UnitMeans

/--
info: structure Millipede.Link.UnitPlaced {L : LinkTarget} (program : ProgramCode L) (step : CompileStep) : Prop
number of parameters: 3
fields:
  Millipede.Link.UnitPlaced.code : ∀ (parts : Driver.UnitParts L.toolchain),
      Driver.compileUnitParts L.toolchain step.imports step.module = Except.ok parts →
        ∀ (allocated : Lin.Fn (Lin.Loc L.toolchain.Reg)),
          allocated ∈ parts.allocated.fns →
            ∃ addr,
              program.symbolAddr allocated.name = some addr ∧
                L.cCall program.env addr = none ∧
                  ∃ instrs asm bytes,
                    L.kit.select allocated = Except.ok instrs ∧
                      L.assemble instrs = Except.ok asm ∧
                        addr % L.codeAlign = 0 ∧
                          L.patch (program.placementAt addr) asm = some bytes ∧
                            { base := addr, bytes := bytes } ∈ program.code
  Millipede.Link.UnitPlaced.decls : ∀ (decl : Core.Decl),
      decl ∈ step.unit.interface.exports ++ step.known →
        program.sigs decl.name = some decl.sig ∧
          program.symbolStack decl.name = decl.stack ∧
            program.symbolCost decl.name = decl.bound ∧ program.symbolSized decl.name = decl.sizeCost
  Millipede.Link.UnitPlaced.syscalls : L.syscalls program.env = L.toolchain.syscalls
  Millipede.Link.UnitPlaced.services : ServiceProgramSpec program
  Millipede.Link.UnitPlaced.declsNotService : (∀ (f : Core.Fn),
        f ∈ step.module.fns → f.params.isEmpty = true → ¬f.name ∈ serviceSymbols L.toolchain) ∧
      ∀ (decl : Core.Decl), decl ∈ step.known → decl.generic = none → ¬decl.name ∈ serviceSymbols L.toolchain
  Millipede.Link.UnitPlaced.noDisabledService : program.servicesEnabled = false →
      ∀ (parts : Driver.UnitParts L.toolchain),
        Driver.compileUnitParts L.toolchain step.imports step.module = Except.ok parts →
          ∀ (allocated : Lin.Fn (Lin.Loc L.toolchain.Reg)),
            allocated ∈ parts.allocated.fns →
              ∀ (sym : String), sym ∈ Backend.callSyms allocated.code → ¬sym ∈ serviceSymbols L.toolchain
constructor:
  Millipede.Link.UnitPlaced.mk {L : LinkTarget} {program : ProgramCode L} {step : CompileStep}
    (code :
      ∀ (parts : Driver.UnitParts L.toolchain),
        Driver.compileUnitParts L.toolchain step.imports step.module = Except.ok parts →
          ∀ (allocated : Lin.Fn (Lin.Loc L.toolchain.Reg)),
            allocated ∈ parts.allocated.fns →
              ∃ addr,
                program.symbolAddr allocated.name = some addr ∧
                  L.cCall program.env addr = none ∧
                    ∃ instrs asm bytes,
                      L.kit.select allocated = Except.ok instrs ∧
                        L.assemble instrs = Except.ok asm ∧
                          addr % L.codeAlign = 0 ∧
                            L.patch (program.placementAt addr) asm = some bytes ∧
                              { base := addr, bytes := bytes } ∈ program.code)
    (decls :
      ∀ (decl : Core.Decl),
        decl ∈ step.unit.interface.exports ++ step.known →
          program.sigs decl.name = some decl.sig ∧
            program.symbolStack decl.name = decl.stack ∧
              program.symbolCost decl.name = decl.bound ∧ program.symbolSized decl.name = decl.sizeCost)
    (syscalls : L.syscalls program.env = L.toolchain.syscalls) (services : ServiceProgramSpec program)
    (declsNotService :
      (∀ (f : Core.Fn), f ∈ step.module.fns → f.params.isEmpty = true → ¬f.name ∈ serviceSymbols L.toolchain) ∧
        ∀ (decl : Core.Decl), decl ∈ step.known → decl.generic = none → ¬decl.name ∈ serviceSymbols L.toolchain)
    (noDisabledService :
      program.servicesEnabled = false →
        ∀ (parts : Driver.UnitParts L.toolchain),
          Driver.compileUnitParts L.toolchain step.imports step.module = Except.ok parts →
            ∀ (allocated : Lin.Fn (Lin.Loc L.toolchain.Reg)),
              allocated ∈ parts.allocated.fns →
                ∀ (sym : String), sym ∈ Backend.callSyms allocated.code → ¬sym ∈ serviceSymbols L.toolchain) :
    UnitPlaced program step
-/
#guard_msgs in
#print UnitPlaced

/--
info: @unitBuilt : ∀ {L : LinkTarget} {program : ProgramCode L} {step : CompileStep},
  UnitSetting program step → ∃ unit, unit.step = step
-/
#guard_msgs in
#check @unitBuilt

/--
info: structure Millipede.Link.UnitSetting {L : LinkTarget} (program : ProgramCode L) (step : CompileStep) : Prop
number of parameters: 3
fields:
  Millipede.Link.UnitSetting.compiles : ∃ parts, StepFacts L.toolchain step parts
  Millipede.Link.UnitSetting.concrete : ∀ (f : Core.Fn), f ∈ step.module.fns → f.params.isEmpty = true
  Millipede.Link.UnitSetting.distinct : (List.map (fun x => x.name) step.module.fns).Nodup
  Millipede.Link.UnitSetting.cStack : ∀ (sym : String),
      sym ∈ step.unit.cImports → program.symbolStack sym = Driver.cStack
  Millipede.Link.UnitSetting.placed : UnitPlaced program step
  Millipede.Link.UnitSetting.means : UnitMeans program step
constructor:
  Millipede.Link.UnitSetting.mk {L : LinkTarget} {program : ProgramCode L} {step : CompileStep}
    (compiles : ∃ parts, StepFacts L.toolchain step parts)
    (concrete : ∀ (f : Core.Fn), f ∈ step.module.fns → f.params.isEmpty = true)
    (distinct : (List.map (fun x => x.name) step.module.fns).Nodup)
    (cStack : ∀ (sym : String), sym ∈ step.unit.cImports → program.symbolStack sym = Driver.cStack)
    (placed : UnitPlaced program step) (means : UnitMeans program step) : UnitSetting program step
-/
#guard_msgs in
#print UnitSetting

/--
info: @programBuilt : ∀ {L : LinkTarget} {run : HeadlineRun} {steps : List CompileStep},
  ProgramBuiltPremises L run steps → Nonempty (ProgramBuilt L run steps)
-/
#guard_msgs in
#check @programBuilt

/--
info: structure Millipede.Link.ProgramBuiltPremises (L : LinkTarget) (run : HeadlineRun) (steps : List CompileStep) : Prop
number of parameters: 3
fields:
  Millipede.Link.ProgramBuiltPremises.proved : L.Facts
  Millipede.Link.ProgramBuiltPremises.format : LinkFormat L run
  Millipede.Link.ProgramBuiltPremises.assumptions : HeadlineRun.Assumptions L.target run
  Millipede.Link.ProgramBuiltPremises.linked : HeadlineRun.CLinked L run
  Millipede.Link.ProgramBuiltPremises.compiles : Steps L.toolchain run.units steps
constructor:
  Millipede.Link.ProgramBuiltPremises.mk {L : LinkTarget} {run : HeadlineRun} {steps : List CompileStep}
    (proved : L.Facts) (format : LinkFormat L run) (assumptions : HeadlineRun.Assumptions L.target run)
    (linked : HeadlineRun.CLinked L run) (compiles : Steps L.toolchain run.units steps) :
    ProgramBuiltPremises L run steps
-/
#guard_msgs in
#print ProgramBuiltPremises

/--
info: structure Millipede.Link.ProgramBuilt (L : LinkTarget) (run : HeadlineRun) (steps : List CompileStep) : Type
number of parameters: 3
fields:
  Millipede.Link.ProgramBuilt.program : ProgramCode L
  Millipede.Link.ProgramBuilt.env : self.program.env = run.env L
  Millipede.Link.ProgramBuilt.core : self.program.core = run.meaning run.oracle
  Millipede.Link.ProgramBuilt.units : ∀ (step : CompileStep), step ∈ steps → UnitPlaced self.program step
  Millipede.Link.ProgramBuilt.services : ServiceProgramSpec self.program
  Millipede.Link.ProgramBuilt.placement : Backend.Placement
  Millipede.Link.ProgramBuilt.asm : Backend.AsmOut
  Millipede.Link.ProgramBuilt.bytes : List UInt8
  Millipede.Link.ProgramBuilt.assembled : L.assemble (L.reactorInstrs (run.stub L.width)) = Except.ok self.asm
  Millipede.Link.ProgramBuilt.aligned : self.placement.codeBase % L.codeAlign = 0
  Millipede.Link.ProgramBuilt.patched : L.patch self.placement self.asm = some self.bytes
  Millipede.Link.ProgramBuilt.piece : { base := self.placement.codeBase, bytes := self.bytes } ∈ self.placement.code
  Millipede.Link.ProgramBuilt.start : Backend.SelTarget.codeAddr self.placement self.asm 0 L.wordBits =
      BitVec.ofNat L.wordBits run.loaded.entry
  Millipede.Link.ProgramBuilt.code : self.placement.code = self.program.code
  Millipede.Link.ProgramBuilt.symbols : self.placement.symbolAddr = self.program.symbolAddr
  Millipede.Link.ProgramBuilt.codeIn : L.CodeIn (run.env L) run.loaded.memory self.program.code
  Millipede.Link.ProgramBuilt.addrs : ∀ (sym : String),
      self.program.symbolAddr sym = Build.cAddress L.toolchain run.built run.config sym
  Millipede.Link.ProgramBuilt.cStack : ∀ (sym : String),
      ¬sym ∈ declaredSymbols run.units → self.program.symbolStack sym = Driver.cStack
  Millipede.Link.ProgramBuilt.entries : ∀ (sym : String),
      sym = run.entry.init ∨ sym = run.entry.step →
        (∃ step, step ∈ steps ∧ ∃ f, f ∈ step.module.fns ∧ f.name = sym ∧ f.params.isEmpty = true) ∧
          (∃ addr, self.program.symbolAddr sym = some addr) ∧
            self.program.sigs sym = some run.entry.reactorSig ∧
              L.stubStack (run.rootBytes L.width) + (self.program.symbolStack sym + self.program.stackPad) ≤
                  run.config.stackSize ∧
                ∀ (bound : Nat),
                  run.built.stackBound = some bound →
                    L.stubStack (run.rootBytes L.width) + (self.program.symbolStack sym + self.program.stackPad) ≤ bound
  Millipede.Link.ProgramBuilt.initSteps : ∀ (bound : Nat),
      run.built.stepBound = some bound →
        ∃ cost,
          self.program.symbolCost run.entry.init = some cost ∧ (L.stubSteps (run.rootBytes L.width)).fst + cost ≤ bound
  Millipede.Link.ProgramBuilt.stepSteps : ∀ (bound : Nat),
      run.built.stepBound = some bound →
        ∃ cost,
          self.program.symbolCost run.entry.step = some cost ∧ (L.stubSteps (run.rootBytes L.width)).snd + cost ≤ bound
constructor:
  Millipede.Link.ProgramBuilt.mk {L : LinkTarget} {run : HeadlineRun} {steps : List CompileStep}
    (program : ProgramCode L) (env : program.env = run.env L) (core : program.core = run.meaning run.oracle)
    (units : ∀ (step : CompileStep), step ∈ steps → UnitPlaced program step) (services : ServiceProgramSpec program)
    (placement : Backend.Placement) (asm : Backend.AsmOut) (bytes : List UInt8)
    (assembled : L.assemble (L.reactorInstrs (run.stub L.width)) = Except.ok asm)
    (aligned : placement.codeBase % L.codeAlign = 0) (patched : L.patch placement asm = some bytes)
    (piece : { base := placement.codeBase, bytes := bytes } ∈ placement.code)
    (start : Backend.SelTarget.codeAddr placement asm 0 L.wordBits = BitVec.ofNat L.wordBits run.loaded.entry)
    (code : placement.code = program.code) (symbols : placement.symbolAddr = program.symbolAddr)
    (codeIn : L.CodeIn (run.env L) run.loaded.memory program.code)
    (addrs : ∀ (sym : String), program.symbolAddr sym = Build.cAddress L.toolchain run.built run.config sym)
    (cStack : ∀ (sym : String), ¬sym ∈ declaredSymbols run.units → program.symbolStack sym = Driver.cStack)
    (entries :
      ∀ (sym : String),
        sym = run.entry.init ∨ sym = run.entry.step →
          (∃ step, step ∈ steps ∧ ∃ f, f ∈ step.module.fns ∧ f.name = sym ∧ f.params.isEmpty = true) ∧
            (∃ addr, program.symbolAddr sym = some addr) ∧
              program.sigs sym = some run.entry.reactorSig ∧
                L.stubStack (run.rootBytes L.width) + (program.symbolStack sym + program.stackPad) ≤
                    run.config.stackSize ∧
                  ∀ (bound : Nat),
                    run.built.stackBound = some bound →
                      L.stubStack (run.rootBytes L.width) + (program.symbolStack sym + program.stackPad) ≤ bound)
    (initSteps :
      ∀ (bound : Nat),
        run.built.stepBound = some bound →
          ∃ cost,
            program.symbolCost run.entry.init = some cost ∧ (L.stubSteps (run.rootBytes L.width)).fst + cost ≤ bound)
    (stepSteps :
      ∀ (bound : Nat),
        run.built.stepBound = some bound →
          ∃ cost,
            program.symbolCost run.entry.step = some cost ∧ (L.stubSteps (run.rootBytes L.width)).snd + cost ≤ bound) :
    ProgramBuilt L run steps
-/
#guard_msgs in
#print ProgramBuilt

/--
info: structure Millipede.Link.ProgramCode.Realises {L : LinkTarget} (program : ProgramCode L) (sym : String) : Prop
number of parameters: 3
fields:
  Millipede.Link.ProgramCode.Realises.code : ∀ (addr : Nat),
      program.symbolAddr sym = some addr →
        RealisesWithin (program.site addr sym) (program.symbolCost sym) (program.canonical sym)
  Millipede.Link.ProgramCode.Realises.noC : ∀ (addr : Nat),
      program.symbolAddr sym = some addr → L.cCall program.env addr = none
  Millipede.Link.ProgramCode.Realises.stackRoom : ∀ (addr : Nat),
      program.symbolAddr sym = some addr → L.retBytes ≤ program.symbolStack sym
  Millipede.Link.ProgramCode.Realises.typed : ∀ (sig : Core.Sig),
      program.sigs sym = some sig → TypeSound.MeaningFits sig (program.core sym) L.width
  Millipede.Link.ProgramCode.Realises.appends : ∀ (args : List Core.Val) (world : World) (r : Core.CallResult),
      program.core sym args world = some r → world <+: r.world
  Millipede.Link.ProgramCode.Realises.refFree : Inline.RefFree (program.core sym)
  Millipede.Link.ProgramCode.Realises.sized : ∀ (b : Core.SizeLin),
      program.symbolSized sym = some b →
        ∀ (addr : Nat),
          program.symbolAddr sym = some addr →
            ∀ (allowed : List (List (Option Nat))) (n : Nat),
              (∀ (bounds : List (Option Nat)), bounds ∈ allowed → ∃ m, b.evalWithin bounds = some m ∧ m ≤ n) →
                RealisesWithin (program.site addr sym) (some n) fun x x_1 world args mem outcome =>
                  canonicalCalls L.width (fun x => Core.FnMeaning.restrict allowed (program.core sym)) program.sigs sym
                      world (⋯ ▸ args) mem =
                    some (⋯ ▸ outcome)
constructor:
  Millipede.Link.ProgramCode.Realises.mk {L : LinkTarget} {program : ProgramCode L} {sym : String}
    (code :
      ∀ (addr : Nat),
        program.symbolAddr sym = some addr →
          RealisesWithin (program.site addr sym) (program.symbolCost sym) (program.canonical sym))
    (noC : ∀ (addr : Nat), program.symbolAddr sym = some addr → L.cCall program.env addr = none)
    (stackRoom : ∀ (addr : Nat), program.symbolAddr sym = some addr → L.retBytes ≤ program.symbolStack sym)
    (typed : ∀ (sig : Core.Sig), program.sigs sym = some sig → TypeSound.MeaningFits sig (program.core sym) L.width)
    (appends :
      ∀ (args : List Core.Val) (world : World) (r : Core.CallResult),
        program.core sym args world = some r → world <+: r.world)
    (refFree : Inline.RefFree (program.core sym))
    (sized :
      ∀ (b : Core.SizeLin),
        program.symbolSized sym = some b →
          ∀ (addr : Nat),
            program.symbolAddr sym = some addr →
              ∀ (allowed : List (List (Option Nat))) (n : Nat),
                (∀ (bounds : List (Option Nat)), bounds ∈ allowed → ∃ m, b.evalWithin bounds = some m ∧ m ≤ n) →
                  RealisesWithin (program.site addr sym) (some n) fun x x_1 world args mem outcome =>
                    canonicalCalls L.width (fun x => Core.FnMeaning.restrict allowed (program.core sym)) program.sigs
                        sym world (⋯ ▸ args) mem =
                      some (⋯ ▸ outcome)) :
    program.Realises sym
-/
#guard_msgs in
#print ProgramCode.Realises

/--
info: structure Millipede.TypeSound.FnPremises (ctx : Core.Ctx) (f : Core.Fn) : Prop
number of parameters: 2
fields:
  Millipede.TypeSound.FnPremises.checked : Check.fn ctx.width (Lower.callSites f.body) f = Except.ok ()
  Millipede.TypeSound.FnPremises.borrowed : Borrow.fn ctx.width f = Except.ok ()
  Millipede.TypeSound.FnPremises.calls : ∀ (sym : String) (sig : Core.Sig),
      (sym, sig) ∈ Lower.callSites f.body → TypeSound.MeaningFits sig (ctx.env sym) ctx.width
  Millipede.TypeSound.FnPremises.calleesRefFree : ∀ (sym : String), sym ∈ f.body.callees → Inline.RefFree (ctx.env sym)
constructor:
  Millipede.TypeSound.FnPremises.mk {ctx : Core.Ctx} {f : Core.Fn}
    (checked : Check.fn ctx.width (Lower.callSites f.body) f = Except.ok ())
    (borrowed : Borrow.fn ctx.width f = Except.ok ())
    (calls :
      ∀ (sym : String) (sig : Core.Sig),
        (sym, sig) ∈ Lower.callSites f.body → TypeSound.MeaningFits sig (ctx.env sym) ctx.width)
    (calleesRefFree : ∀ (sym : String), sym ∈ f.body.callees → Inline.RefFree (ctx.env sym)) :
    TypeSound.FnPremises ctx f
-/
#guard_msgs in
#print TypeSound.FnPremises
