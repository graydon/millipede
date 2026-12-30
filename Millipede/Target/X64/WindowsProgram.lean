module

public import Millipede.Target.X64.WindowsFlat
import Millipede.Link.Placed
import Millipede.Object.PeLoadProofs

/-!
# PE `LinkFormat` instantiation for `x86_64-windows`

Connects `PeLoadedLink`, `windows_rtStub_placed`, `callServiceStub_realises`, and
`windowsServiceSpec` to the shared `Link.LinkFormat` interface via `windowsLinkFormat`. Under
`WindowsIO` and disjointness of C entries from kernel32 import thunks, `windowsLinkFormat`
supplies the per-run `Link.ServiceStackPolicy` (`winStackPad`, `servicesEnabled`, minimum stack
`136`, and stub step cost `30`) and `Link.LoadedImage` witness so `x64_windows_headline` and
`x64_windows_cheadline` instantiate the shared `Link.Compose.link_run_of_code` composition
directly.
-/

namespace Millipede.X64

open Millipede.Backend
open Millipede.Core

/-! ## Relocation witnesses for `WindowsIO.noBoundedService` -/

/-- Selecting any Lin instruction list calling `sym` emits `Instr.call sym`. -/
private theorem selectCode_call_mem (ctx : Backend.SelCtx Reg) (sym : String) :
    ∀ {pc : Nat} {code : List (Lin.Instr (Lin.Loc Reg))} {instrs : List Instr},
      Backend.SelKit.selectCode X64.Sel.kit ctx pc code = .ok instrs →
        sym ∈ Backend.callSyms code → Instr.call sym ∈ instrs
  | _, [], _, _, hmem => by simp [Backend.callSyms] at hmem
  | pc, hd :: tl, instrs, hok, hmem => by
    simp only [Backend.SelKit.selectCode, bind, Except.bind, pure, Except.pure] at hok
    cases h1 : Backend.SelKit.selectInstr X64.Sel.kit ctx pc hd with
    | error _ =>
      rw [h1] at hok
      cases hok
    | ok c1 =>
      rw [h1] at hok
      dsimp only at hok
      cases h2 : Backend.SelKit.selectCode X64.Sel.kit ctx (pc + 1) tl with
      | error _ =>
        rw [h2] at hok
        cases hok
      | ok c2 =>
        rw [h2] at hok
        cases hok
        simp only [Backend.callSyms, List.mem_filterMap, List.mem_cons] at hmem
        obtain ⟨instr, rfl | htl, hmatch⟩ := hmem
        · cases instr <;> simp at hmatch
          subst hmatch
          dsimp only [Backend.SelKit.selectInstr, Backend.SelKit.selectCallAt] at h1
          rw [show X64.Sel.kit.conv.hiddenArgs = none from rfl] at h1
          dsimp only [Backend.SelKit.selectCall, Backend.SelCtx.refuse, bind, Except.bind, pure,
            Except.pure] at h1
          split at h1
          · cases h1
          split at h1
          · cases h1
          cases h3 : X64.Sel.kit.parallelMove X64.Sel.kit.temp _ with
          | error _ =>
            rw [h3] at h1
            cases h1
          | ok ac =>
            rw [h3] at h1
            dsimp only at h1
            cases h4 : X64.Sel.kit.parallelMove X64.Sel.kit.temp _ with
            | error _ =>
              rw [h4] at h1
              cases h1
            | ok rc =>
              rw [h4] at h1
              cases h1
              exact
                List.mem_append_left _
                  (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)))
        · exact
            List.mem_append_right _
              (selectCode_call_mem ctx sym h2 (List.mem_filterMap.mpr ⟨instr, htl, hmatch⟩))

/-- Selecting an allocated function that calls `sym` emits `Instr.call sym`. -/
private theorem select_call_mem {f : Lin.Fn (Lin.Loc Reg)} {instrs : List Instr} {sym : String}
    (hsel : windowsLink.kit.select f = .ok instrs) (hsym : sym ∈ Backend.callSyms f.code) :
    Instr.call sym ∈ instrs := by
  dsimp only [windowsLink, windowsTarget, X64.target, X64.select] at hsel
  simp only [Backend.SelKit.select, bind, Except.bind, pure, Except.pure] at hsel
  repeat
    first
    | (split at hsel <;> (try contradiction))
    |
      (cases hpc : Backend.SelKit.parallelMove _ _ _ with
        | error _ =>
          rw [hpc] at hsel
          cases hsel
        | ok _ =>
          rw [hpc] at hsel
          dsimp only at hsel)
  cases hsel
  exact
    List.mem_append.mpr (.inr (selectCode_call_mem (X64.Sel.kit.ctxOf f) sym (by assumption) hsym))

/-- Every symbol called by an allocated function of an emitted unit produces a relocation in
`step.unit.object`. -/
private theorem allocated_callSym_in_object {step : Link.CompileStep}
    {parts : Driver.UnitParts windowsLink.toolchain}
    (ready :
      Driver.compileUnitParts windowsLink.toolchain step.imports step.module = .ok parts ∧
        step.unit.object = parts.object)
    {allocated : Lin.Fn (Lin.Loc Reg)} {sym : String}
    (call : allocated ∈ parts.allocated.fns ∧ sym ∈ Backend.callSyms allocated.code) :
    ∃ r ∈ step.unit.object.relocs, step.unit.object.symbols[r.symbol]?.map (·.name) = some sym := by
  have hemit := (Driver.compileUnitParts_facts ready.1).emitted
  rw [← ready.2] at hemit
  obtain ⟨instrs0, asm, hem⟩ :=
    Link.emitModule_fn windowsLink_facts ⟨parts.allocated, step.unit.object, hemit⟩ call.1
  let instrs : List Instr := instrs0
  obtain ⟨pfn, hpfn⟩ := hem.placed
  obtain ⟨k, hk, hkeq⟩ :=
    List.mem_iff_getElem.mp (select_call_mem (instrs := instrs) hem.selected call.2)
  have hrelMem :
    {   offset := asm.offsets.getD k 0 + 1
        symbol := sym, kind := .pc32, addend := -4 } ∈ asm.relocs := by
    have hh := X64.assemble_holds instrs asm hem.assembled
    unfold AsmOut.holds at hh
    simp only [Bool.and_eq_true, beq_iff_eq] at hh
    rw [hh.1.2]
    unfold X64.AsmOut.expectedRelocs
    exact
      List.mem_filterMap.mpr
        ⟨(Instr.call sym, k), List.mem_iff_getElem.mpr ⟨k, by simp [hk], by simp [hkeq]⟩, by
          simp [relocAt]⟩
  rw [← hpfn.asmEq] at hrelMem
  obtain ⟨before, own, hafter⟩ := hpfn.placed.relocs
  obtain ⟨after, hrelBody⟩ := hafter
  obtain ⟨posR, hposR⟩ := List.getElem?_of_mem hrelMem
  obtain ⟨objRel, hownAt, hstepOk⟩ := Linker.mapM_ok_getElem? hrelBody.2.1 hposR
  cases hidx : step.unit.object.symbols.findIdx? (·.name == sym) with
  | none =>
    rw [hidx] at hstepOk
    cases hstepOk
  | some idx =>
    rw [hidx] at hstepOk
    cases hstepOk
    obtain ⟨hlt, hpred, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hidx
    refine
      ⟨_, by
        rw [hrelBody.1]
        exact List.mem_append_left _ (List.mem_append_right _ (List.mem_of_getElem? hownAt)), ?_⟩
    rw [List.getElem?_eq_getElem hlt]
    simpa using hpred

/-! ## PE `LoadedImage` and `LinkFormat` -/

/-- The per-run `Link.ServiceStackPolicy` for `x86_64-windows`. -/
private def windowsPolicy (built : Link.Build) : Link.ServiceStackPolicy :=
  { stackPad := winStackPad built
    servicesEnabled := !built.stackBound.isSome
    serviceMinStack := 136
    serviceSteps := 30 }

/-- Loading an image preserves the `stdHandles` configured in `spec.config`. -/
private theorem loaded_stdHandles_eq {spec : PeLinkSpec} (m : PeLoadedLink spec) :
    spec.loaded.stdHandles = spec.config.stdHandles := by
  have hloaded := m.base.loadedIs
  dsimp only [PeLinkSpec.toImport] at hloaded
  rw [hloaded]
  unfold Loader.Loaded.ofImage Loader.Loaded.ofSegments
  simp
  split <;> rfl

/-- Builds a `Link.LoadedImage` for a linked and loaded `x86_64-windows` PE executable. -/
private theorem windowsLoadedImage_of {run : Link.HeadlineRun}
    (wio :
      WindowsIO (run.meaning run.oracle) run.oracle run.units run.built run.config ∧
        ∀ imp ∈ run.loaded.imports, ∀ entry ∈ run.entries, entry.addr ≠ imp.entry)
    {objects : List Obj.Object} {opts : Linker.LinkOptions} {image : Obj.Image}
    (ready :
      windowsLink.objectFormat.link objects opts = .ok image ∧
        windowsLink.objectFormat.load run.config (windowsLink.objectFormat.writeExecutable image) =
          .ok run.loaded) :
    Nonempty
      (Link.LoadedImage windowsLink (windowsPolicy run.built) run.oracle run.entries objects opts
        image run.config run.loaded) := by
  let spec : PeLinkSpec := ⟨objects, opts, image, run.config, run.loaded⟩
  obtain ⟨m⟩ := peLoadedLink_of (spec := spec) ready.1 ready.2
  have hstdEq : run.loaded.stdHandles = run.config.stdHandles := loaded_stdHandles_eq m
  refine
    ⟨{  code := m.base.userCode
        symbolAddr := m.base.link.symbolAddr
        symbolAddr_eq := fun built hObj hOpts hImg sym => by
          rw [windowsLink_toolchain_eq]
          exact (m.base.symbolAddr_eq_cAddress (m.resolveInputs_eq ⟨hObj, hOpts⟩) hImg sym).symm
        entry_symbolAddr := m.base.entry_symbolAddr
        codeIn := fun _ hExec => m.base.userCode_in rfl hExec
        fn_placed := fun _pos _obj _fn hFound hPlaced hRelocs => by
          obtain ⟨addr, bytes, hUser⟩ :=
            m.base.fn_placed_user windowsLink_facts ⟨hFound, hPlaced, hRelocs⟩
          exact
            ⟨addr, bytes, hUser.symbolAddr, hUser.aligned, m.user_not_service ⟨hFound, hPlaced⟩,
              hUser.patched, hUser.piece⟩
        serviceAddr_lt := fun sym hSvc addr hPlaced => by
          obtain ⟨_, hNum⟩ := windowsService_mem_iff.mp hSvc
          obtain ⟨rtAddr, hrtAddr, ⟨hRt⟩⟩ := windows_rtStub_placed m hNum
          obtain rfl : addr = rtAddr := Option.some.inj (hPlaced.symm.trans hrtAddr)
          exact m.base.userCode_lt_2p64 hRt.piece
        serviceRealises :=
          fun _env _hOra _hSys _hExec _hNoC sym hSvc addr need cost calls hPlaced hRoom hCost => by
          obtain ⟨svcNum, hsvcEq⟩ := windowsService_mem_iff.mp hSvc
          obtain ⟨rtAddr, hrtAddr, ⟨hplaced⟩⟩ := windows_rtStub_placed m hsvcEq
          obtain rfl : addr = rtAddr := Option.some.inj (hPlaced.symm.trans hrtAddr)
          have hsymPlaced : hplaced.symbol = sym := by
            have hs := hplaced.service
            rcases windowsService_cases hsvcEq with ⟨rfl, hsym⟩ | ⟨rfl, hsym⟩ | ⟨rfl, hsym⟩ <;>
              exact (Option.some.inj hs).symm.trans hsym.symm
          have hstub :=
            callServiceStub_realises (s :=
              ⟨withC (machEnv run.oracle run.loaded) run.entries, run.loaded, m.base.userCode,
                { code := m.base.userCode, codeBase := addr
                  symbolAddr := fun s =>
                    if Pe.kernel32Imports.any (·.symbol == s) then m.base.link.symbolAddr s
                    else none
                  symbolStack := fun _ => 0 }, svcNum, calls, need, hplaced⟩)
              ⟨rfl,
                ⟨m.stdHandlesOk.1, m.stdHandlesOk.2, fun h hh =>
                  wio.1.handles64 h (by rwa [← hstdEq])⟩,
                fun imp himp => m.base.import_entry_lt_64 himp, wio.1.oracleResult, fun s a hsa =>
                by
                have himpMem := List.mem_of_find?_eq_some (hplaced.thunks s a hsa)
                have hlt := m.base.import_entry_lt_64 himpMem
                have hno := wio.2 _ himpMem
                simp only [withC, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
                exact List.find?_eq_none.mpr fun e he hq => hno e he (by simpa using hq), hRoom⟩
          intro entry sp retAddr args linMem hidden outcome hCodeIn hEntry hView hUndef hCall
          obtain ⟨steps, final, hres⟩ :=
            hstub entry sp retAddr args linMem hidden outcome hCodeIn hEntry hView hUndef
              (by rwa [hsymPlaced])
          exact
            ⟨steps, final, hres.1, hres.2.1, hres.2.2.1, fun c hc =>
              Nat.le_trans (hres.2.2.2 30 rfl) (hCost c hc)⟩ }⟩

/-- `Link.LinkFormat` instantiation for `x86_64-windows` under `WindowsIO` and disjointness of C
entries from kernel32 import thunks. -/
public theorem windowsLinkFormat {run : Link.HeadlineRun}
    (wio : WindowsIO (run.meaning run.oracle) run.oracle run.units run.built run.config)
    (impNoC : ∀ imp ∈ run.loaded.imports, ∀ entry ∈ run.entries, entry.addr ≠ imp.entry) :
    Link.LinkFormat windowsLink run
    where
  serviceGuard := ⟨IoArgsOk, windowsServiceSpec, wio.ioArgs⟩
  loadStack _ _ _ hLoad := Pe.load_stackPlaced hLoad
  policyAndImage :=
    ⟨windowsPolicy run.built,
      { headroom := fun hFits => by
          cases hsb : run.built.stackBound with
          | none => simpa [windowsPolicy, winStackPad, hsb] using wio.stackHeadroom hsb
          | some _ => simpa [windowsPolicy, winStackPad, hsb] using hFits
        boundedZero := fun hsb => by simp [windowsPolicy, winStackPad, hsb]
        enabledStack := fun hEn => by
          have hsb : run.built.stackBound.isSome = false := by simpa [windowsPolicy] using hEn
          simp [windowsPolicy, winStackPad, hsb, Driver.cStack]
        noDisabledService :=
          fun hDis step hUnit parts hParts hObj allocated hAlloc sym hCall hSvc => by
          have hsb : run.built.stackBound.isSome = true := by simpa [windowsPolicy] using hDis
          obtain ⟨r, hrMem, hrName⟩ := allocated_callSym_in_object ⟨hParts, hObj⟩ ⟨hAlloc, hCall⟩
          obtain ⟨p, hpMem, hpEq⟩ := List.mem_map.mp hSvc
          have hmemSvc :
            step.unit.object.symbols[r.symbol]?.map (·.name) ∈
              ((Os.windows.serviceCalls.getD []).map Prod.snd).map some := by
            rw [hrName]
            exact List.mem_map.mpr ⟨sym, List.mem_map.mpr ⟨p, hpMem, hpEq⟩, rfl⟩
          exact wio.noBoundedService hsb step.unit hUnit r hrMem hmemSvc
        shadowOk := fun d hd hSvc _ _ => absurd hSvc (wio.noServiceDecls d hd) },
      fun objects opts image _ hLink hLoad => windowsLoadedImage_of ⟨wio, impNoC⟩ ⟨hLink, hLoad⟩⟩

end Millipede.X64
