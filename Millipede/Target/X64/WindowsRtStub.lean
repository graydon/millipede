module

public import Millipede.Target.X64.WindowsFlat
import Millipede.Link.CoreChain
import Millipede.Link.StepFacts
import Millipede.Link.CostSteps
import Millipede.Link.Placed

/-!
# Windows program context and runtime stub placement
-/

namespace Millipede.X64

open Millipede.Backend
open Millipede.Core

/-- Extra stack headroom added to each user function on Windows when no static stack bound is
set. -/
@[expose]
public def winStackPad (built : Link.Build) : Nat :=
  if built.stackBound.isSome then 0 else 120

/-- The `Link.ProgramCode` view of a PE-linked `HeadlineRun`. -/
@[expose]
public def windowsProgram (run : Link.HeadlineRun) {objects : List Obj.Object}
    {opts : Linker.LinkOptions} {image : Obj.Image}
    (m : PeLoadedLink objects opts image run.config run.loaded) : Link.ProgramCode windowsLink
    where
  hbits := rfl
  env := run.env windowsLink
  code := m.userCode
  symbolAddr := m.link.symbolAddr
  symbolStack sym :=
    if sym ∈ (Os.windows.serviceCalls.getD []).map Prod.snd then 136
    else
      ((Core.Decl.find? (CompiledUnit.exports run.units) sym).map
            (fun d => d.stack + winStackPad run.built)).getD
        Driver.cStack
  symbolCost sym := (Core.Decl.find? (CompiledUnit.exports run.units) sym).bind (·.bound)
  symbolSized sym := (Core.Decl.find? (CompiledUnit.exports run.units) sym).bind (·.sizeCost)
  core := run.meaning run.oracle
  sigs sym := (Core.Decl.find? (CompiledUnit.exports run.units) sym).map (·.sig)

/-- `List.foldlM` returns the same result for two step functions that agree on every element of
`xs`. -/
private theorem foldlM_congr {α β : Type} {f g : β → α → Option β} :
    ∀ (xs : List α) (init : β), (∀ x ∈ xs, ∀ b, f b x = g b x) → xs.foldlM f init = xs.foldlM g init
  | [], _, _ => rfl
  | x :: xs, init, h => by
    simp only [List.foldlM_cons, h x (.head _) init]
    cases g init x with
    | none => rfl
    | some next => exact foldlM_congr xs next fun y hy => h y (.tail _ hy)

/-- `Backend.patchedBytes` depends only on `codeBase` and `symbolAddr` at the relocation symbols of
`asm`. -/
private theorem patchedBytes_congr {p1 p2 : Placement} {asm : AsmOut}
    (hbase : p1.codeBase = p2.codeBase)
    (hsym : ∀ r ∈ asm.relocs, p1.symbolAddr r.symbol = p2.symbolAddr r.symbol) :
    Backend.patchedBytes p1 asm = Backend.patchedBytes p2 asm :=
  foldlM_congr asm.relocs asm.bytes fun r hr _ => by simp [hbase, hsym r hr]

/-- Every kernel32 symbol resolved by `m.link.symbolAddr` matches its entry in
`spec.loaded.imports`. -/
private theorem rtStub_thunks {spec : PeLinkSpec}
    (m : PeLoadedLink spec.objects spec.opts spec.image spec.config spec.loaded) :
    ∀ impSym impAddr,
      (if Pe.kernel32Imports.any (·.symbol == impSym) then m.link.symbolAddr impSym else none) =
          some impAddr →
        spec.loaded.imports.find?
            (fun imp => BitVec.ofNat 64 imp.entry == BitVec.ofNat 64 impAddr) =
          some { symbol := impSym, entry := impAddr } := by
  intro impSym impAddr hImp
  split at hImp
  · rename_i hk32
    obtain ⟨kimp, hkmem, hkeq⟩ := List.any_eq_true.mp hk32
    obtain ⟨hlenImp, hbounds, _⟩ := m.imports_bounds
    obtain ⟨i, hi, hik⟩ := List.mem_iff_getElem.mp hkmem
    have hiLoaded : i < spec.loaded.imports.length := by
      rw [hlenImp]
      exact hi
    have hsymI : spec.loaded.imports[i].symbol = impSym := by
      rw [(hbounds i hi hiLoaded).1, hik, beq_iff_eq.mp hkeq]
    have hentryI := m.import_symbolAddr (List.getElem_mem hiLoaded)
    rw [hsymI, hImp, Option.some.injEq] at hentryI
    exact
      m.find_import (imp := { symbol := impSym, entry := impAddr })
        (by
          rw [← hsymI, hentryI]
          exact List.getElem_mem hiLoaded)
  · cases hImp

/-- Precomputed assembly witness for one of the three Windows runtime service stubs. This is
proof-only evidence. -/
private structure RuntimeStubAsmOut (sym : String) (num : Nat) (instrs : List Instr)
    (asm : AsmOut) : Prop where
  /-- `sym` maps to `instrs` in `runtimeFns` -/
  runtimeFn : runtimeFns.lookup sym = some instrs
  /-- assembling `instrs` yields `asm` -/
  assembled : assemble instrs = .ok asm
  /-- `(sym, asm)` belongs to the three precomputed runtime stubs -/
  inList :
    (sym, asm) ∈
      [("__mp_read", transferAsm "ReadFile"), ("__mp_write", transferAsm "WriteFile"),
        ("__mp_exit", exitAsm)]
  /-- every relocation in `asm` targets a kernel32 import -/
  relocK32 : ∀ r ∈ asm.relocs, Pe.kernel32Imports.any (·.symbol == r.symbol) = true
  /-- `num` maps to `sym` in `Os.windows.serviceCalls` -/
  service : (Os.windows.serviceCalls.getD []).lookup num = some sym

/-- Every Windows runtime service symbol has a precomputed assembly witness. -/
private theorem runtimeStub_asm_of {sym : String} {num : Nat}
    (hsvc : windowsService sym = some num) :
    ∃ instrs asm, RuntimeStubAsmOut sym num instrs asm := by
  rcases windowsService_cases hsvc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact
      ⟨_, _, rfl, assemble_transfer_eq "ReadFile" (.inl rfl), List.mem_cons_self, by decide, rfl⟩
  · exact
      ⟨_, _, rfl, assemble_transfer_eq "WriteFile" (.inr rfl), .tail _ List.mem_cons_self, by
        decide, rfl⟩
  · exact ⟨_, _, rfl, assemble_exit_eq, .tail _ (.tail _ List.mem_cons_self), by decide, rfl⟩

/-- Every precomputed Windows runtime service stub is placed in `m.userCode` with its kernel32
thunks resolved in `spec.loaded.imports`. -/
public theorem windows_rtStub_placed {spec : PeLinkSpec}
    (m : PeLoadedLink spec.objects spec.opts spec.image spec.config spec.loaded) {sym : String}
    {num : Nat} (hsvc : windowsService sym = some num) :
    ∃ addr,
      m.link.symbolAddr sym = some addr ∧
        Nonempty
          (RuntimeStubPlaced spec.loaded m.userCode
            { code := m.userCode
              codeBase := addr
              symbolAddr := fun s =>
                if Pe.kernel32Imports.any (·.symbol == s) then m.link.symbolAddr s else none
              symbolStack := fun _ => 0 } num) := by
  have hUnfold := runtimeObject_eq.symm.trans m.rtObjOk
  have hAllAsm :
    ∀
      p ∈
        [("__mp_read", transferAsm "ReadFile"), ("__mp_write", transferAsm "WriteFile"),
          ("__mp_exit", exitAsm)],
      ∃ i, assemble i = .ok p.2 := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨_, assemble_transfer_eq "ReadFile" (.inl rfl)⟩
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨_, assemble_transfer_eq "WriteFile" (.inr rfl)⟩
      · rcases List.mem_singleton.mp hp with rfl
        exact ⟨_, assemble_exit_eq⟩
  obtain ⟨instrs, asm, stub⟩ := runtimeStub_asm_of hsvc
  obtain ⟨fn, hfn⟩ :=
    Link.placeObject_fn_of X64.link_facts
      ⟨[("__mp_read", transferAsm "ReadFile"), ("__mp_write", transferAsm "WriteFile"),
          ("__mp_exit", exitAsm)],
        _, m.rtObj, hUnfold, hAllAsm⟩
      stub.inList
  obtain ⟨addr, bytes, placed⟩ :=
    m.fn_placed_in (idx := 0) rfl hfn.placed fun r hr => by
      rw [hfn.asmEq] at hr ⊢
      exact X64.link_facts.relocs instrs asm stub.assembled r hr
  let rtPl : Placement :=
    { code := m.userCode
      codeBase := addr
      symbolAddr := fun s =>
        if Pe.kernel32Imports.any (·.symbol == s) then m.link.symbolAddr s else none
      symbolStack := fun _ => 0 }
  have hpat : Backend.patchedBytes rtPl asm = some bytes := by
    rw [patchedBytes_congr (p1 := rtPl) (p2 :=
        Placement.mk addr m.link.symbolAddr (fun _ => 0) m.userCode) rfl
        (fun r hr => by simp [rtPl, stub.relocK32 r hr]),
      ← hfn.asmEq]
    exact placed.patched (Placement.mk addr m.link.symbolAddr (fun _ => 0) m.userCode) rfl rfl
  exact
    ⟨addr, by
      rw [← hfn.nameEq]
      exact placed.symbolAddr,
      ⟨⟨sym, instrs, asm, bytes, stub.service, stub.runtimeFn, stub.assembled, hpat, placed.piece,
          rtStub_thunks m⟩⟩⟩

/-- On any non-service symbol, `windowsServiceCalls` delegates directly to `calls`. -/
public theorem windowsServiceCalls_eq_self {oracle : Oracle} {calls : CallEnv 64} {sym : String}
    (notSvc : windowsService sym = none) : windowsServiceCalls oracle calls sym = calls sym := by
  funext _ _ _
  simp [windowsServiceCalls, notSvc]

/-- Any symbol absent from `Os.windows.serviceCalls` has `windowsService sym = none`. -/
public theorem windowsService_none_of_not_mem {sym : String}
    (hnot : sym ∉ (Os.windows.serviceCalls.getD []).map Prod.snd) : windowsService sym = none := by
  cases h : windowsService sym with
  | none => rfl
  | some _ => exact absurd (windowsService_mem_iff.mpr ⟨_, h⟩) hnot

/-- Intermediate compilation stages of a Windows `Driver.UnitParts` module. This is proof-only
evidence. -/
public structure WindowsUnitAllocated (parts : Driver.UnitParts windowsToolchain)
    (flatModule : Flat.Module) (servicedModule : Lin.Module Nat) : Prop where
  /-- `Lower.lower` lowers `parts.rewritten` to `flatModule` -/
  lowered : Lower.lower .w64 parts.rewritten = .ok flatModule
  /-- `flatModule` passes `Driver.checkDataAlign` -/
  aligned : Driver.checkDataAlign flatModule = .ok ()
  /-- `Os.windows` service lowering maps `linearize flatModule` to `servicedModule` -/
  serviced : Backend.callServices Os.windows (linearize flatModule) = .ok servicedModule
  /-- register allocation maps `servicedModule` to `parts.allocated` -/
  allocated : Backend.run X64.regConv 64 servicedModule = .ok parts.allocated

/-- `Driver.compileUnitParts` on Windows unpacks into its lowering, service-lowering, and allocation
stages. -/
public theorem windows_allocated_of_compileUnitParts {imports : List Core.Decl}
    {module : Core.Module} {parts : Driver.UnitParts windowsToolchain}
    (partsOk : Driver.compileUnitParts windowsToolchain imports module = .ok parts) :
    ∃ flatModule servicedModule, WindowsUnitAllocated parts flatModule servicedModule := by
  obtain ⟨flatModule, hlow⟩ := (Driver.compileUnitParts_facts partsOk).lowered
  have ⟨hlowered, haligned, halloc⟩ := hlow
  change
    Bind.bind (Backend.callServices Os.windows (linearize flatModule))
        (fun mid => Backend.run X64.regConv 64 mid) =
      .ok parts.allocated at halloc
  cases hserv : Backend.callServices Os.windows (linearize flatModule) with
  | error _ => simp [hserv, Bind.bind, Except.bind] at halloc
  | ok servicedModule =>
    simp only [hserv, Bind.bind, Except.bind] at halloc
    exact ⟨flatModule, servicedModule, hlowered, haligned, hserv, halloc⟩

/-- Every declaration exported or imported by a compile step belongs to `CompiledUnit.exports
units`. -/
public theorem step_decl_in_exports {units : List CompiledUnit} {steps : List Link.CompileStep}
    (hcompiles : Link.Steps windowsToolchain units steps) {step : Link.CompileStep}
    (hstepMem : step ∈ steps) :
    step.unit.interface.exports ++ step.known ⊆ CompiledUnit.exports units := by
  intro decl hmem
  obtain ⟨stepIdx, hlt, hstepEq⟩ := List.mem_iff_getElem.mp hstepMem
  have hstepAt : steps[stepIdx]? = some step := List.getElem?_eq_some_iff.mpr ⟨hlt, hstepEq⟩
  have hafter := hcompiles.compile stepIdx step hstepAt
  rw [hcompiles.units]
  rcases List.mem_append.mp hmem with hexp | hknown
  · exact List.mem_flatMap.mpr ⟨step.unit, List.mem_map_of_mem hstepMem, hexp⟩
  · have himp := hafter.imports decl hknown
    simp only [CompiledUnit.exports, List.mem_flatMap, List.mem_map] at himp ⊢
    obtain ⟨u, hsu, hu⟩ := himp
    obtain ⟨s, hs, rfl⟩ := hsu
    exact ⟨s.unit, ⟨s, List.mem_of_mem_take hs, rfl⟩, hu⟩

/-- Looking up a member `d` by name in a declaration list with distinct names returns `some d`. -/
public theorem decl_find?_of_nodup {decls : List Core.Decl} (nodup : (decls.map (·.name)).Nodup)
    {d : Core.Decl} (hmem : d ∈ decls) : Core.Decl.find? decls d.name = some d := by
  cases hf : Core.Decl.find? decls d.name with
  | none => exact absurd (beq_self_eq_true d.name) (List.find?_eq_none.mp hf d hmem)
  | some d' =>
    exact
      congrArg some
        (Link.eq_of_key nodup (List.mem_of_find?_eq_some hf) hmem
          (by simpa [Core.Decl.find?] using List.find?_some hf))

end Millipede.X64
