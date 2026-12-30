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

/-- Selection context and target `Lin.Instr.call` instruction for `selectCode_call_mem`. This is
data. -/
private structure SelectCallCtx where
  /-- selection context for the enclosing function -/
  ctx : Backend.SelCtx Reg
  /-- called symbol name -/
  sym : String
  /-- call argument operands -/
  args : List (Lin.Operand (Lin.Loc Reg))
  /-- destination locations -/
  dsts : List (Lin.Loc Reg)
  /-- whether the call targets a C function -/
  isC : Bool

/-- Selecting a single `Lin.Instr.call` instruction emits `Instr.call c.sym`. -/
private theorem selectInstr_call_mem {c : SelectCallCtx} {pc : Nat} {c1 : List Instr}
    (h1 :
      Backend.SelKit.selectInstr X64.Sel.kit c.ctx pc (.call c.sym c.args c.dsts c.isC) = .ok c1) :
    Instr.call c.sym ∈ c1 := by
  dsimp only [Backend.SelKit.selectInstr, Backend.SelKit.selectCallAt] at h1
  rw [show X64.Sel.kit.conv.hiddenArgs = none from rfl] at h1
  dsimp only [Backend.SelKit.selectCall, Backend.SelCtx.refuse, bind, Except.bind, pure,
    Except.pure] at h1
  split at h1
  · cases h1
  · split at h1
    · cases h1
    · cases h3 : X64.Sel.kit.parallelMove X64.Sel.kit.temp _ with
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
              (List.mem_append_right _
                (by
                  change Instr.call c.sym ∈ [Instr.call c.sym]
                  exact List.mem_singleton.mpr rfl))

/-- Selecting any Lin instruction list containing `.call c.sym c.args c.dsts c.isC` emits
`Instr.call c.sym`. -/
private theorem selectCode_call_mem {c : SelectCallCtx} {pc : Nat}
    {code : List (Lin.Instr (Lin.Loc Reg))} {instrs : List Instr}
    (hok : Backend.SelKit.selectCode X64.Sel.kit c.ctx pc code = .ok instrs)
    (hmem : Lin.Instr.call c.sym c.args c.dsts c.isC ∈ code) : Instr.call c.sym ∈ instrs := by
  induction code generalizing pc instrs with
  | nil => cases hmem
  | cons hd tl
    ih =>
    simp only [Backend.SelKit.selectCode, bind, Except.bind, pure, Except.pure] at hok
    cases h1 : Backend.SelKit.selectInstr X64.Sel.kit c.ctx pc hd with
    | error _ =>
      rw [h1] at hok
      cases hok
    | ok c1 =>
      rw [h1] at hok
      dsimp only at hok
      cases h2 : Backend.SelKit.selectCode X64.Sel.kit c.ctx (pc + 1) tl with
      | error _ =>
        rw [h2] at hok
        cases hok
      | ok c2 =>
        rw [h2] at hok
        cases hok
        rcases List.mem_cons.mp hmem with rfl | htl
        · exact List.mem_append_left _ (selectInstr_call_mem h1)
        · exact List.mem_append_right _ (ih h2 htl)

/-- Selecting an allocated function that calls `sym` emits `Instr.call sym`. -/
private theorem select_call_mem {f : Lin.Fn (Lin.Loc Reg)} {instrs : List Instr} {sym : String}
    (hsel : windowsLink.kit.select f = .ok instrs) (hsym : sym ∈ Backend.callSyms f.code) :
    Instr.call sym ∈ instrs := by
  simp only [Backend.callSyms, List.mem_filterMap] at hsym
  obtain ⟨instr, hinstr, hmatch⟩ := hsym
  cases instr <;> simp at hmatch
  rename_i sym' args dsts isC
  subst hmatch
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
    List.mem_append.mpr
      (.inr
        (selectCode_call_mem (c := { ctx := X64.Sel.kit.ctxOf f, sym := sym', args, dsts, isC })
          (by assumption) hinstr))

/-- Assembling an instruction list containing `Instr.call sym` produces a relocation for `sym`. -/
private theorem asm_call_reloc {code : List Instr} {asm : AsmOut} {sym : String}
    (hasm : X64.assemble code = .ok asm) (hcall : Instr.call sym ∈ code) :
    ∃ reloc ∈ asm.relocs, reloc.symbol = sym := by
  have hlayout : asm.relocs = X64.AsmOut.expectedRelocs asm code := by
    have hh := X64.assemble_holds code asm hasm
    unfold AsmOut.holds at hh
    simp only [Bool.and_eq_true, beq_iff_eq] at hh
    exact hh.1.2
  obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hcall
  refine
    ⟨{ offset := asm.offsets.getD k 0 + 1, symbol := sym, kind := .pc32, addend := -4 }, ?_, rfl⟩
  rw [hlayout]
  unfold X64.AsmOut.expectedRelocs
  rw [List.mem_filterMap]
  exact
    ⟨(Instr.call sym, k), List.mem_iff_getElem.mpr ⟨k, by simp [hk], by simp [hkeq]⟩, by
      simp [relocAt]⟩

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
  obtain ⟨instrs, asm, hem⟩ :=
    Link.emitModule_fn windowsLink_facts ⟨parts.allocated, step.unit.object, hemit⟩ call.1
  obtain ⟨pfn, hpfn⟩ := hem.placed
  obtain ⟨reloc, hrelMem, hrelSym⟩ :=
    asm_call_reloc hem.assembled (select_call_mem hem.selected call.2)
  rw [← hpfn.asmEq] at hrelMem
  obtain ⟨before, own, hafter⟩ := hpfn.placed.relocs
  obtain ⟨after, hrelBody⟩ := hafter
  obtain ⟨posR, hposR⟩ := List.getElem?_of_mem hrelMem
  obtain ⟨objRel, hownAt, hstepOk⟩ := Linker.mapM_ok_getElem? hrelBody.2.1 hposR
  cases hidx : step.unit.object.symbols.findIdx? (·.name == reloc.symbol) with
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
    simpa [hrelSym] using hpred

/-! ## PE `LoadedImage` and `LinkFormat` -/

/-- The per-run `Link.ServiceStackPolicy` for `x86_64-windows`. -/
private def windowsPolicy (built : Link.Build) : Link.ServiceStackPolicy :=
  { stackPad := winStackPad built
    servicesEnabled := !built.stackBound.isSome
    serviceMinStack := 136
    serviceSteps := 30 }

/-- Request parameters and proof obligations for realising a Windows runtime service stub at a
resolved address in `m`. This is a mix of data and proof-only evidence. -/
private structure WinServiceRealiseReq {spec : PeLinkSpec} (m : PeLoadedLink spec) where
  /-- oracle supplying syscall results -/
  oracle : Oracle
  /-- loaded C function entries -/
  entries : List CEntry
  /-- Windows runtime service symbol name -/
  sym : String
  /-- resolved stub address -/
  addr : Nat
  /-- stack room required by the caller -/
  need : Nat
  /-- optional step cost bound -/
  cost : Option Nat
  /-- fallback call environment for non-service symbols -/
  calls : CallEnv 64
  /-- `sym` is a Windows runtime service symbol -/
  isService : sym ∈ Link.serviceSymbols windowsLink.toolchain
  /-- `sym` resolves to `addr` in `m.base.link.symbolAddr` -/
  placed : m.base.link.symbolAddr sym = some addr
  /-- at least 136 bytes of stack room are available -/
  needGe : 136 ≤ need
  /-- any explicit cost bound is at least `30` -/
  costGe : ∀ c, cost = some c → 30 ≤ c
  /-- the oracle returns 32-bit byte counts for `read` and `write` -/
  oracle32 : ∀ w c, (c.name = .syscall 0 ∨ c.name = .syscall 1) → (oracle w c).result < 2 ^ 32
  /-- the three standard Win32 handles fit in 64 bits -/
  handles64 : ∀ h ∈ spec.config.stdHandles, h < 2 ^ 64
  /-- no C entry collides with a kernel32 import thunk -/
  impNoC : ∀ imp ∈ spec.loaded.imports, ∀ entry ∈ entries, entry.addr ≠ imp.entry

/-- Any loaded import address absent from `req.entries` has no C entry in `withC`. -/
private theorem win_imp_noC {spec : PeLinkSpec} (m : PeLoadedLink spec)
    (req : WinServiceRealiseReq m) {a : Nat} (himp : ∃ imp ∈ spec.loaded.imports, imp.entry = a) :
    (withC (machEnv req.oracle spec.loaded) req.entries).cEntries.find?
        (·.addr == (BitVec.ofNat 64 a).toNat) =
      none := by
  obtain ⟨imp, himpMem, rfl⟩ := himp
  have hnoC :=
    windowsLink_cfacts.noC req.oracle spec.loaded req.entries imp.entry
      (m.base.import_entry_lt_64 himpMem) (req.impNoC _ himpMem)
  change
    Option.map (cCallMeaning req.oracle)
        ((withC (machEnv req.oracle spec.loaded) req.entries).cEntries.find?
          (·.addr == (BitVec.ofNat 64 imp.entry).toNat)) =
      none at hnoC
  cases hf :
    (withC (machEnv req.oracle spec.loaded) req.entries).cEntries.find?
      (·.addr == (BitVec.ofNat 64 imp.entry).toNat) with
  | none => rfl
  | some _ =>
    rw [hf] at hnoC
    cases hnoC

/-- Calling a Windows runtime service symbol at its resolved address in `m` realises
`windowsServiceCalls` within any cost bound that is either unbounded or at least `30`. -/
private theorem windows_service_realises {spec : PeLinkSpec} (m : PeLoadedLink spec)
    (req : WinServiceRealiseReq m) :
    windowsLink.RealisesWithin
      (windowsLink.withC (windowsLink.loadEnv req.oracle spec.loaded) req.entries) m.base.userCode
      req.addr req.need false req.cost fun _ _ world args mem outcome =>
      windowsLink.serviceCalls req.oracle req.calls req.sym world args mem = some outcome := by
  obtain ⟨svcNum, hsvcEq⟩ := windowsService_mem_iff.mp req.isService
  obtain ⟨rtAddr, hrtAddr, ⟨hplaced⟩⟩ := windows_rtStub_placed m hsvcEq
  obtain rfl : req.addr = rtAddr := Option.some.inj (req.placed.symm.trans hrtAddr)
  have hsymPlaced : hplaced.symbol = req.sym := by
    have hs := hplaced.service
    rcases windowsService_cases hsvcEq with ⟨rfl, hsym⟩ | ⟨rfl, hsym⟩ | ⟨rfl, hsym⟩ <;>
      exact (Option.some.inj hs).symm.trans hsym.symm
  have hstdEq : spec.loaded.stdHandles = spec.config.stdHandles := by
    have hloaded := m.base.loadedIs
    dsimp only [PeLinkSpec.toImport] at hloaded
    rw [hloaded]
    unfold Loader.Loaded.ofImage Loader.Loaded.ofSegments
    simp
    split <;> rfl
  have hstub :=
    callServiceStub_realises (s :=
      { env := withC (machEnv req.oracle spec.loaded) req.entries
        loaded := spec.loaded
        code := m.base.userCode
        rtPlacement :=
          { code := m.base.userCode
            codeBase := req.addr
            symbolAddr := fun s =>
              if Pe.kernel32Imports.any (·.symbol == s) then m.base.link.symbolAddr s else none
            symbolStack := fun _ => 0 }
        number := svcNum
        calls := req.calls
        need := req.need
        placed := hplaced })
      { syscalls := rfl
        handles :=
          ⟨m.stdHandlesOk.1, m.stdHandlesOk.2, fun h hh => req.handles64 h (by rwa [← hstdEq])⟩
        imp64 := fun imp himp => m.base.import_entry_lt_64 himp
        oracle32 := req.oracle32
        noC := fun s a hsa =>
          win_imp_noC m req ⟨_, List.mem_of_find?_eq_some (hplaced.thunks s a hsa), rfl⟩
        needGe := req.needGe }
  intro entry sp retAddr args linMem hidden outcome hCodeIn hEntry hView hUndef hCall
  obtain ⟨steps, final, hres⟩ :=
    hstub entry sp retAddr args linMem hidden outcome hCodeIn hEntry hView hUndef
      (by
        rw [hsymPlaced]
        exact hCall)
  exact
    ⟨steps, final, hres.1, hres.2.1, hres.2.2.1, fun c hc =>
      Nat.le_trans (hres.2.2.2 30 rfl) (req.costGe c hc)⟩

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
  refine
    ⟨{  code := m.base.userCode
        symbolAddr := m.base.link.symbolAddr
        symbolAddr_eq := fun built hObj hOpts hImg sym => by
          rw [windowsLink_toolchain_eq]
          exact (m.base.symbolAddr_eq_cAddress (m.resolveInputs_eq ⟨hObj, hOpts⟩) hImg sym).symm
        entry_symbolAddr := m.base.entry_symbolAddr
        codeIn := fun env hExec => m.base.userCode_in rfl hExec
        fn_placed := fun position obj fn hFound hPlaced hRelocs => by
          obtain ⟨addr, bytes, hUser⟩ :=
            m.base.fn_placed_user windowsLink_facts ⟨hFound, hPlaced, hRelocs⟩
          exact
            ⟨addr, bytes,
              ⟨hUser.symbolAddr, hUser.aligned, m.user_not_service ⟨hFound, hPlaced⟩, hUser.patched,
                hUser.piece⟩⟩
        serviceAddr_lt := fun sym hSvc addr hPlaced => by
          obtain ⟨_, hNum⟩ := windowsService_mem_iff.mp hSvc
          obtain ⟨rtAddr, hrtAddr, ⟨hRt⟩⟩ := windows_rtStub_placed m hNum
          obtain rfl : addr = rtAddr := Option.some.inj (hPlaced.symm.trans hrtAddr)
          exact m.base.userCode_lt_2p64 hRt.piece
        serviceRealises := fun _e _o _s _x _c sym hSvc addr need cost calls hPlaced hRoom hCost =>
          windows_service_realises m
            ⟨run.oracle, run.entries, sym, addr, need, cost, calls, hSvc, hPlaced, hRoom, hCost,
              wio.1.oracleResult, wio.1.handles64, wio.2⟩ }⟩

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
          | none =>
            have hpad : (windowsPolicy run.built).stackPad = 120 := by
              simp [windowsPolicy, winStackPad, hsb]
            rw [hpad]
            exact wio.stackHeadroom hsb
          | some
            _ =>
            have hpad : (windowsPolicy run.built).stackPad = 0 := by
              simp [windowsPolicy, winStackPad, hsb]
            rw [hpad]
            simpa using hFits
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
