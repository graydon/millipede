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

@[expose] public def winStackPad (built : Link.Build) : Nat :=
  if built.stackBound.isSome then 0 else 120

/-- The `Link.ProgramCode` view of a PE-linked `HeadlineRun`. -/
@[expose] public def windowsProgram (run : Link.HeadlineRun) {objects : List Obj.Object} {opts : Linker.LinkOptions}
    {image : Obj.Image} (m : PeLoadedLink objects opts image run.config run.loaded) :
    Link.ProgramCode windowsLink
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

private theorem foldlM_congr {α β : Type} {f g : β → α → Option β} :
    ∀ (xs : List α) (init : β),
      (∀ x ∈ xs, ∀ b, f b x = g b x) → xs.foldlM f init = xs.foldlM g init
  | [], _, _ => rfl
  | x :: xs, init, h => by
    simp only [List.foldlM_cons, h x (.head _) init]
    cases g init x with
    | none => rfl
    | some next => exact foldlM_congr xs next fun y hy => h y (.tail _ hy)

private theorem patchedBytes_congr {p1 p2 : Placement} {asm : AsmOut}
    (hbase : p1.codeBase = p2.codeBase)
    (hsym : ∀ r ∈ asm.relocs, p1.symbolAddr r.symbol = p2.symbolAddr r.symbol) :
    Backend.patchedBytes p1 asm = Backend.patchedBytes p2 asm :=
  foldlM_congr asm.relocs asm.bytes fun r hr _ => by simp [hbase, hsym r hr]

private theorem rtStub_thunks {objects : List Obj.Object} {opts : Linker.LinkOptions}
    {image : Obj.Image} {config : Loader.LoadConfig} {loaded : Loader.Loaded}
    (m : PeLoadedLink objects opts image config loaded) :
    ∀ impSym impAddr,
      (if Pe.kernel32Imports.any (·.symbol == impSym) then m.link.symbolAddr impSym else none) =
          some impAddr →
        loaded.imports.find? (fun imp => BitVec.ofNat 64 imp.entry == BitVec.ofNat 64 impAddr) =
          some { symbol := impSym, entry := impAddr } := by
  intro impSym impAddr hImp
  split at hImp
  · rename_i hk32
    obtain ⟨kimp, hkmem, hkeq⟩ := List.any_eq_true.mp hk32
    obtain ⟨_, hbounds, _⟩ := m.imports_bounds
    obtain ⟨i, hi, hik⟩ := List.mem_iff_getElem.mp hkmem
    have hiLoaded : i < loaded.imports.length := m.imports_bounds.1 ▸ hi
    have hsymI : loaded.imports[i].symbol = impSym := by
      rw [(hbounds i hi hiLoaded).1, hik, beq_iff_eq.mp hkeq]
    have hentryI := m.import_symbolAddr (List.getElem_mem hiLoaded)
    rw [hsymI, hImp, Option.some.injEq] at hentryI
    exact m.find_import (imp := { symbol := impSym, entry := impAddr })
      (by rw [← hsymI, hentryI]; exact List.getElem_mem hiLoaded)
  · cases hImp

public theorem windows_rtStub_placed {objects : List Obj.Object} {opts : Linker.LinkOptions}
    {image : Obj.Image} {config : Loader.LoadConfig} {loaded : Loader.Loaded}
    (m : PeLoadedLink objects opts image config loaded) {sym : String} {num : Nat}
    (hsvc : windowsService sym = some num) :
    ∃ addr,
      m.link.symbolAddr sym = some addr ∧
        Nonempty
          (RuntimeStubPlaced loaded m.userCode
            { code := m.userCode, codeBase := addr,
              symbolAddr := fun s =>
                if Pe.kernel32Imports.any (·.symbol == s) then m.link.symbolAddr s else none,
              symbolStack := fun _ => 0 }
            num) := by
  have hUnfold := runtimeObject_eq.symm.trans m.rtObjOk
  have hAllAsm :
    ∀ p ∈
        [("__mp_read", transferAsm "ReadFile"), ("__mp_write", transferAsm "WriteFile"),
          ("__mp_exit", exitAsm)],
      ∃ i, assemble i = .ok p.2 := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨_, assemble_transfer_eq "ReadFile" (.inl rfl)⟩
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨_, assemble_transfer_eq "WriteFile" (.inr rfl)⟩
      · rcases List.mem_singleton.mp hp with rfl; exact ⟨_, assemble_exit_eq⟩
  have hnum := windowsService_cases hsvc
  have hasmPair :
    ∃ instrs asm,
      runtimeFns.lookup sym = some instrs ∧
        assemble instrs = .ok asm ∧
        (sym, asm) ∈
          [("__mp_read", transferAsm "ReadFile"), ("__mp_write", transferAsm "WriteFile"),
            ("__mp_exit", exitAsm)] ∧
        (∀ r ∈ asm.relocs, Pe.kernel32Imports.any (·.symbol == r.symbol) = true) ∧
        (Os.windows.serviceCalls.getD []).lookup num = some sym := by
    rcases hnum with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, _, rfl, assemble_transfer_eq "ReadFile" (.inl rfl), List.mem_cons_self, by decide, rfl⟩
    · exact ⟨_, _, rfl, assemble_transfer_eq "WriteFile" (.inr rfl), .tail _ List.mem_cons_self,
        by decide, rfl⟩
    · exact ⟨_, _, rfl, assemble_exit_eq, .tail _ (.tail _ List.mem_cons_self), by decide, rfl⟩
  obtain ⟨instrs, asm, hrtFn, hasm, hpair, hrelocK32, hsvcLook⟩ := hasmPair
  obtain ⟨fn, hfnName, hfnAsm, hfnPlaced⟩ :=
    Link.placeObject_fn_of X64.link_facts hUnfold hAllAsm hpair
  obtain ⟨addr, bytes, hsymAddr, _, _, _, hpatched, hpiece⟩ :=
    m.fn_placed_in (idx := 0) rfl hfnPlaced
      (fun r hr => hfnAsm ▸ X64.link_facts.relocs instrs asm hasm r (hfnAsm ▸ hr))
  let rtPl : Placement :=
    { code := m.userCode, codeBase := addr,
      symbolAddr := fun s =>
        if Pe.kernel32Imports.any (·.symbol == s) then m.link.symbolAddr s else none,
      symbolStack := fun _ => 0 }
  have hpat : Backend.patchedBytes rtPl asm = some bytes := by
    rw [patchedBytes_congr (p1 := rtPl)
      (p2 := Placement.mk addr m.link.symbolAddr (fun _ => 0) m.userCode) rfl
      (fun r hr => by simp [rtPl, hrelocK32 r hr]), ← hfnAsm]
    exact hpatched (Placement.mk addr m.link.symbolAddr (fun _ => 0) m.userCode) rfl rfl
  exact ⟨addr, hfnName ▸ hsymAddr,
    ⟨⟨sym, instrs, asm, bytes, hsvcLook, hrtFn, hasm, hpat, hpiece, rtStub_thunks m⟩⟩⟩

public theorem windowsServiceCalls_eq_self {oracle : Oracle} {calls : CallEnv 64} {sym : String}
    (notSvc : windowsService sym = none) : windowsServiceCalls oracle calls sym = calls sym := by
  funext _ _ _; simp [windowsServiceCalls, notSvc]

public theorem windowsService_none_of_not_mem {sym : String}
    (hnot : sym ∉ (Os.windows.serviceCalls.getD []).map Prod.snd) : windowsService sym = none := by
  cases h : windowsService sym with
  | none => rfl
  | some _ => exact absurd (windowsService_mem_iff.mpr ⟨_, h⟩) hnot

public theorem windows_allocated_of_compileUnitParts {imports : List Core.Decl} {module : Core.Module}
    {parts : Driver.UnitParts windowsToolchain}
    (partsOk : Driver.compileUnitParts windowsToolchain imports module = .ok parts) :
    ∃ flatModule servicedModule,
      Lower.lower .w64 parts.rewritten = .ok flatModule ∧
        Driver.checkDataAlign flatModule = .ok () ∧
        Backend.callServices Os.windows (linearize flatModule) = .ok servicedModule ∧
        Backend.run X64.regConv 64 servicedModule = .ok parts.allocated := by
  obtain ⟨flatModule, hlower, halign, halloc⟩ := (Driver.compileUnitParts_facts partsOk).lowered
  change
    Bind.bind (Backend.callServices Os.windows (linearize flatModule))
        (fun mid => Backend.run X64.regConv 64 mid) =
      .ok parts.allocated at halloc
  cases hserv : Backend.callServices Os.windows (linearize flatModule) with
  | error _ => simp [hserv, Bind.bind, Except.bind] at halloc
  | ok servicedModule =>
    simp only [hserv, Bind.bind, Except.bind] at halloc
    exact ⟨flatModule, servicedModule, hlower, halign, hserv, halloc⟩

public theorem step_decl_in_exports {units : List CompiledUnit} {steps : List Link.CompileStep}
    {stepIdx : Nat} {step : Link.CompileStep} (hunitsEq : units = steps.map (·.unit))
    (hcompiles : Link.Steps windowsToolchain units steps) (hstepAt : steps[stepIdx]? = some step)
    {decl : Core.Decl} (hmem : decl ∈ step.unit.interface.exports ++ step.known) :
    decl ∈ CompiledUnit.exports units := by
  have hafter := hcompiles.compile stepIdx step hstepAt
  rw [hunitsEq]
  rcases List.mem_append.mp hmem with hexp | hknown
  · exact List.mem_flatMap.mpr ⟨step.unit, List.mem_map_of_mem (List.mem_of_getElem? hstepAt), hexp⟩
  · have himp := hafter.imports decl hknown
    simp only [CompiledUnit.exports, List.mem_flatMap, List.mem_map] at himp ⊢
    obtain ⟨u, ⟨s, hs, rfl⟩, hu⟩ := himp
    exact ⟨s.unit, ⟨s, List.mem_of_mem_take hs, rfl⟩, hu⟩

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
