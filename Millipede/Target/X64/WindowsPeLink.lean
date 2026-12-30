module

public import Millipede.Target.X64.WindowsTarget
public import Millipede.Object.LinkProofs
public import Millipede.Link.ImportLink
import Millipede.Object.PeLoadProofs

/-!
# PE linked executables, `windowsLink` facts, and runtime stub placement

Defines `windowsLink : Link.LinkTarget`, proves `windowsLink_toolchain_eq`,
`windowsLink_target_eq`, `windowsLink_facts`, and `windowsLink_cfacts`, verifies
the precomputed runtime object assembly (`runtimeObject_eq`, `runtimeObject_ok`), builds
`PeLoadedLink` from `ObjectFormat.pe.link` and `Pe.load`, and proves `windows_rtStub_placed`.
-/

namespace Millipede.X64

open Millipede.Backend
open Millipede.Core

/-! ## `windowsLink`, target facts, and C-call facts -/

/-- The Windows `LinkTarget`, backing `X64.windows`. -/
@[reducible, expose]
public def windowsLink : Link.LinkTarget :=
  { toSelTarget := windowsTarget
    inhabited := (inferInstance : Inhabited Reg)
    name := "x86_64-windows"
    textLayout := textLayout
    reactorInstrs := fun stub => .aluRI .sub .rsp 8 :: reactorInstrs stub
    rootFits := fun stub => decide (rootReserve stub.rootBytes < 2 ^ 31)
    stubStack := fun rootBytes => reactorStack rootBytes + 8
    stubSteps := fun rootBytes =>
      let s := reactorSteps rootBytes
      (s.1 + 1, s.2)
    codeLength := codeLength
    entryCode :=
      "X64.windowsReactorObject, run on the Windows model by Millipede.X64.windowsReactorRun"
    loadEnv := fun oracle loaded => (machEnv oracle loaded, loaded)
    withC := fun env entries => (withC env.1 entries, env.2)
    start := fun loaded => startState loaded
    cMade := fun env addr sym sig =>
      ∃ entry, cEntryAt env.1 addr = some entry ∧ CEntry.ofSig addr sym sig = .ok entry
    objectFormat := .pe runtimePrelude
    os := Os.windows
    execAt := fun loaded addr count =>
      Link.defaultExecAt loaded addr count && windowsImportFree loaded.imports addr count
    serviceCalls := windowsServiceCalls }

/-- `windowsLink.toolchain` equals `X64.windowsToolchain`. -/
public theorem windowsLink_toolchain_eq : windowsLink.toolchain = X64.windowsToolchain := by
  dsimp only [Link.LinkTarget.toolchain, X64.windowsToolchain]
  congr 1
  funext stub
  unfold windowsReactorObject
  dsimp only [windowsLink, windowsTarget, X64.target, Os.windows]
  by_cases h : 2 ^ 31 ≤ rootReserve stub.rootBytes
  · have hnot : ¬rootReserve stub.rootBytes < 2 ^ 31 := by omega
    simp [h, hnot]
  · have hlt : rootReserve stub.rootBytes < 2 ^ 31 := by omega
    simp [h, hlt]

/-- `windowsLink.target` equals `X64.windows`. -/
public theorem windowsLink_target_eq : windowsLink.target = X64.windows := by
  change
    Target.mk windowsLink.toolchain windowsLink.machineModel =
      Target.mk X64.windowsToolchain X64.windowsMachine
  rw [windowsLink_toolchain_eq]
  rfl

/-- Composition facts for `windowsLink`. -/
public theorem windowsLink_facts : windowsLink.Facts where
  wordBits_eq := Or.inr rfl
  selectWithin := windows_select_within
  codeLength_ge := X64.link_facts.codeLength_ge
  retBytes_le := by decide
  ended _ _ halted := windowsStep_ended halted
  stepEvents _oracle _loaded _state _next stepped := windowsStep_events rfl stepped
  codeKept _env steps _state _next _code ran codeIn :=
    codeIn.of_kept (SelTarget.MemKept.of_stepN windows_laws steps ran)
  loadEnv_oracle _ _ := rfl
  loadEnv_syscalls _ _ := rfl
  loadEnv_executable _oracle _loaded _addr _count := rfl
  loadEnv_noC _ _ _ := rfl
  withC_nil _ _ := rfl
  cCall_appends env addr meaning isC := X64.link_facts.cCall_appends env.1 addr meaning isC
  cCall_keepsRegions env addr meaning isC :=
    X64.link_facts.cCall_keepsRegions env.1 addr meaning isC
  cHidden_made env addr sym sig made := X64.link_facts.cHidden_made env.1 addr sym sig made
  offset_zero := windows_laws.offset_zero
  relocs := X64.link_facts.relocs
  patch_eq := X64.link_facts.patch_eq
  fnAlign_pos := by decide
  fnAlign_dvd_page := by decide
  codeAlign_dvd := by decide
  machineWidth := rfl

/-- C-call composition facts for `windowsLink`. -/
public theorem windowsLink_cfacts : windowsLink.CFacts where
  oracle _ _ := rfl
  syscalls _ _ := rfl
  executable _env _entries _addr _count := rfl
  stepEvents _oracle _loaded _entries _state _next stepped := windowsStep_events rfl stepped
  noC _ _ entries addr below absent := by
    show (cEntryAt (withC _ entries) addr).map _ = none
    have hbelow : addr < 2 ^ 64 := below
    simp only [cEntryAt, withC, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbelow]
    rw [List.find?_eq_none.mpr fun entry member same => absent entry member (by simpa using same)]
    rfl
  made oracle loaded entries entry member alone below sym sig ofSig := by
    have hbelow : entry.addr < 2 ^ 64 := below
    have found : cEntryAt (withC (machEnv oracle loaded) entries) entry.addr = some entry := by
      simp only [cEntryAt, withC, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbelow]
      cases hf : entries.find? (·.addr == entry.addr) with
      | none => exact absurd (List.find?_eq_none.mp hf entry member) (by simp)
      | some other =>
        rw [alone other (List.mem_of_find?_eq_some hf) (by simpa using List.find?_some hf)]
    refine ⟨⟨entry, found, ofSig⟩, cCallMeaning oracle entry, ?_⟩
    show (cEntryAt (withC (machEnv oracle loaded) entries) entry.addr).map _ = _
    rw [found]
    rfl
  ccall :=
    Link.Pending.CCall.of_table (L := windowsLink) (fun env addr => cEntryAt env.1 addr)
      (fun _env _addr _sym _sig made => made) (fun _ _ => rfl)

/-! ## Fast verification of the precomputed runtime object -/

/-- Precomputed assembled output of `transferInstrs tf` for `"ReadFile"` or `"WriteFile"`. -/
private def transferAsm (tf : String) : AsmOut :=
  { bytes :=
      [85, 72, 137, 229, 83, 65, 84, 72, 131, 236, 48, 72, 137, 243, 73, 137, 212, 72, 199, 193,
        246, 255, 255, 255, 72, 41, 249, 232, 0, 0, 0, 0, 72, 137, 193, 72, 137, 218, 77, 137, 224,
        76, 141, 76, 36, 40, 184, 0, 0, 0, 0, 72, 137, 68, 36, 32, 232, 0, 0, 0, 0, 139, 68, 36, 40,
        185, 0, 0, 0, 0, 72, 137, 12, 36, 72, 137, 76, 36, 8, 72, 137, 76, 36, 16, 72, 137, 76, 36,
        24, 72, 131, 196, 48, 65, 92, 91, 93, 195]
    relocs :=
      [{ offset := 28, symbol := "GetStdHandle", kind := .pc32, addend := -4 },
        { offset := 57, symbol := tf, kind := .pc32, addend := -4 }]
    labels := []
    offsets :=
      [0, 1, 4, 5, 7, 11, 14, 17, 24, 27, 32, 35, 38, 41, 46, 51, 56, 61, 65, 70, 74, 79, 84, 89,
        93, 95, 96, 97, 98] }

/-- Precomputed assembled output of `exitInstrs`. -/
private def exitAsm : AsmOut :=
  { bytes := [85, 72, 137, 229, 72, 131, 236, 32, 72, 137, 249, 232, 0, 0, 0, 0, 235, 254]
    relocs := [{ offset := 12, symbol := "ExitProcess", kind := .pc32, addend := -4 }]
    labels := [{ label := 0, offset := 16 }]
    offsets := [0, 1, 4, 8, 11, 16, 16, 18] }

/-- Pure list-based emission of assembler items, equivalent to the `forIn` loop in
`assembleUnchecked`. -/
private def emitList (labels : List LabelOffset) :
    List (AsmItem × Nat) → Except String (List UInt8 × List AsmReloc)
  | [] => .ok ([], [])
  | (item, offset) :: rest => do
    let emitted ← emitItem labels item offset
    let (bs, rs) ← emitList labels rest
    return (emitted.bytes ++ bs, emitted.relocs ++ rs)

/-- Evidence relating `emitList` to the `forIn` array accumulator in `assembleUnchecked`. This is
proof-only evidence. -/
private structure AssembleLoopOut (labels : List LabelOffset) (pairs : List (AsmItem × Nat))
    (bs : Array UInt8) (rs : Array AsmReloc) (bsOut : List UInt8) (rsOut : List AsmReloc)
    (b : Array UInt8) (r : Array AsmReloc) : Prop where
  /-- the `forIn` loop terminates with `(b, r)` -/
  forInEq :
    (forIn pairs (bs, rs) fun x s =>
          @Except.map.match_1 String Emitted
            (fun _ => Except String (ForInStep (Array UInt8 × Array AsmReloc)))
            (emitItem labels x.fst x.snd) (fun err => Except.error err)
            (fun v =>
              Except.ok (ForInStep.yield (s.fst ++ v.bytes.toArray, s.snd ++ v.relocs.toArray))) :
        Except String (Array UInt8 × Array AsmReloc)) =
      .ok (b, r)
  /-- `b.toList` appends `bsOut` to `bs.toList` -/
  bytesEq : b.toList = bs.toList ++ bsOut
  /-- `r.toList` appends `rsOut` to `rs.toList` -/
  relocsEq : r.toList = rs.toList ++ rsOut

/-- The `forIn` emission loop in `assembleUnchecked` produces the same bytes and relocations as
`emitList`. -/
private theorem assembleLoop_eq (labels : List LabelOffset) :
    ∀ (pairs : List (AsmItem × Nat)) (bs : Array UInt8) (rs : Array AsmReloc) (bsOut : List UInt8)
      (rsOut : List AsmReloc),
      emitList labels pairs = .ok (bsOut, rsOut) →
        ∃ b r, AssembleLoopOut labels pairs bs rs bsOut rsOut b r
  | [], bs, rs, bsOut, rsOut, h => by
    simp only [emitList, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨bs, rs, rfl, by simp, by simp⟩
  | (item, offset) :: rest, bs, rs, bsOut, rsOut, h => by
    simp only [emitList, bind, Except.bind, pure, Except.pure] at h
    cases he : emitItem labels item offset with
    | error e => simp [he] at h
    | ok em =>
      simp only [he] at h
      cases hl : emitList labels rest with
      | error e => simp [hl] at h
      | ok p =>
        simp only [hl, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨b, r, out⟩ :=
          assembleLoop_eq labels rest (bs ++ em.bytes.toArray) (rs ++ em.relocs.toArray) p.1 p.2 hl
        exact
          ⟨b, r, by
            simp only [List.forIn_cons, he]
            exact out.forInEq, by simp [out.bytesEq, List.append_assoc], by
            simp [out.relocsEq, List.append_assoc]⟩

/-- Decidable fast checker verifying that `assemble instrs` produces `out`. -/
private def checkAssembleFast (instrs : List Instr) (out : AsmOut) : Bool :=
  match instrs.mapM AsmItem.ofInstr with
  | .error _ => false
  | .ok items0 =>
    let jumpCount :=
      (items0.filter fun
          | .jump .. => true
          | _ => false).length
    let items := growJumps (jumpCount + 1) items0
    let labels := labelOffsets items
    Backend.labelsDistinct labels &&
      match emitList labels (items.zip (itemOffsets items 0)) with
      | .error _ => false
      | .ok (bs, rs) =>
        decide
            (bs = out.bytes ∧
              rs = out.relocs ∧
              labels = out.labels ∧ itemOffsets items 0 ++ [out.bytes.length] = out.offsets) &&
          out.holds instrs

/-- A true result from `checkAssembleFast` implies `assemble instrs = .ok out`. -/
private theorem assemble_eq_of_fast {instrs : List Instr} {out : AsmOut}
    (h : checkAssembleFast instrs out = true) : assemble instrs = .ok out := by
  unfold checkAssembleFast at h
  cases hm : instrs.mapM AsmItem.ofInstr with
  | error _ => simp [hm] at h
  | ok items0 =>
    simp only [hm, Bool.and_eq_true] at h
    have ⟨hdist, hbody⟩ := h
    split at hbody
    · cases hbody
    · rename_i bs rs he
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hbody
      have ⟨hfields, hholds⟩ := hbody
      obtain ⟨b, r, loop⟩ := assembleLoop_eq _ _ #[] #[] bs rs he
      have hb' : b.toList = bs := by simpa using loop.bytesEq
      have hr' : r.toList = rs := by simpa using loop.relocsEq
      have hsz : b.size = bs.length := by rw [← Array.length_toList, hb']
      have hun : assembleUnchecked instrs = .ok out := by
        unfold assembleUnchecked
        simp only [bind, Except.bind, pure, Except.pure, hm]
        rw [List.filter_congr (q := fun
            | .jump .. => true
            | _ => false) (fun x _ => by cases x <;> rfl)]
        simp only [hdist, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [loop.forInEq]
        dsimp only
        cases out
        simp only [Except.ok.injEq, AsmOut.mk.injEq]
        dsimp only at hfields
        grind
      unfold assemble
      rw [hun]
      dsimp only
      rw [hholds]
      rfl

/-- Assembling `transferInstrs tf` produces `transferAsm tf` for `"ReadFile"` and `"WriteFile"`. -/
private theorem assemble_transfer_eq (tf : String) (htf : tf = "ReadFile" ∨ tf = "WriteFile") :
    assemble (transferInstrs tf) = .ok (transferAsm tf) := by
  rcases htf with rfl | rfl <;> exact assemble_eq_of_fast (by decide)

/-- Assembling `exitInstrs` produces `exitAsm`. -/
private theorem assemble_exit_eq : assemble exitInstrs = .ok exitAsm :=
  assemble_eq_of_fast (by decide)

/-- `runtimeObject` equals `Backend.placeObject` applied to the three precomputed runtime stubs. -/
private theorem runtimeObject_eq :
    runtimeObject =
      Backend.placeObject textLayout
        [("__mp_read", transferAsm "ReadFile"), ("__mp_write", transferAsm "WriteFile"),
          ("__mp_exit", exitAsm)]
        (Pe.kernel32Imports.map (·.symbol)) := by
  unfold runtimeObject runtimeFns
  dsimp only [bind, Except.bind, pure, Except.pure]
  rw [List.mapM_cons]
  dsimp only
  rw [assemble_transfer_eq "ReadFile" (.inl rfl)]
  dsimp only
  rw [List.mapM_cons]
  dsimp only
  rw [assemble_transfer_eq "WriteFile" (.inr rfl)]
  dsimp only
  rw [List.mapM_cons]
  dsimp only
  rw [assemble_exit_eq]
  dsimp only
  rw [List.mapM_nil]
  rfl

/-- Assembling and placing `runtimeObject` succeeds. -/
private theorem runtimeObject_ok : ∃ rtObj, runtimeObject = .ok rtObj := by
  have hplace :
    (Backend.placeObject textLayout
          [("__mp_read", transferAsm "ReadFile"), ("__mp_write", transferAsm "WriteFile"),
            ("__mp_exit", exitAsm)]
          (Pe.kernel32Imports.map (·.symbol))).isOk =
      true := by
    decide
  rw [← runtimeObject_eq] at hplace
  cases hp : runtimeObject with
  | error _ =>
    rw [hp] at hplace
    cases hplace
  | ok obj => exact ⟨obj, rfl⟩

/-! ## PE linked executables and runtime placement -/

/-- Input parameters for constructing a `PeLoadedLink` from `ObjectFormat.pe` linking and loading.
This is data. -/
public structure PeLinkSpec where
  /-- user object files linked into the PE image -/
  objects : List Obj.Object
  /-- linker options -/
  opts : Linker.LinkOptions
  /-- linked PE image -/
  image : Obj.Image
  /-- loader configuration -/
  config : Loader.LoadConfig
  /-- loaded process image produced by `Pe.load` -/
  loaded : Loader.Loaded

/-- View `spec` with runtime object `rtObj` as a `Link.ImportLinkInput`. -/
public abbrev PeLinkSpec.toImport (spec : PeLinkSpec) (rtObj : Obj.Object) : Link.ImportLinkInput :=
  { objects := spec.objects
    opts := spec.opts
    formatOpts := Pe.linkOptions [rtObj] spec.opts
    image := spec.image
    config := spec.config
    loaded := spec.loaded }

/-- Data and proof witness relating a PE `ObjectFormat.pe runtimePrelude` link and `Pe.load` to
its `Link.ImportLoadedLink` and Win32 standard handles. This mixes data and proofs. -/
public structure PeLoadedLink (spec : PeLinkSpec) where
  /-- assembled Windows runtime object containing `__mp_read`, `__mp_write`, and `__mp_exit` -/
  rtObj : Obj.Object
  /-- `runtimeObject` produces `rtObj` -/
  rtObjOk : runtimeObject = .ok rtObj
  /-- underlying format-agnostic import-link witness -/
  base : Link.ImportLoadedLink (spec.toImport rtObj)
  /-- `spec.loaded.stdHandles` holds three distinct handle values -/
  stdHandlesOk : spec.loaded.stdHandles.length = 3 ∧ spec.loaded.stdHandles.Nodup

/-- Linking and loading with `ObjectFormat.pe` constructs `PeLoadedLink`. -/
public theorem peLoadedLink_of {spec : PeLinkSpec}
    (hlink : (ObjectFormat.pe runtimePrelude).link spec.objects spec.opts = .ok spec.image)
    (hload :
      (ObjectFormat.pe runtimePrelude).load spec.config
          ((ObjectFormat.pe runtimePrelude).writeExecutable spec.image) =
        .ok spec.loaded) :
    Nonempty (PeLoadedLink spec) := by
  obtain ⟨rtObj, hrtObj⟩ := runtimeObject_ok
  have hpreEq : runtimePrelude = [rtObj] := by
    dsimp [runtimePrelude]
    rw [hrtObj]
  simp only [ObjectFormat.pe, bind, Except.bind, Pure.pure, Except.pure, hpreEq] at hlink hload
  split at hlink
  · cases hlink
  rename_i imgRes hlinkImp
  split at hlink
  · cases hlink
  cases hlink
  rename_i hfitsNeg
  have hfits : Pe.imageFits spec.image = true := by simpa using hfitsNeg
  obtain ⟨hdisj, hsized⟩ := Pe.load_mappings hload
  have hbias := (Pe.load_bias_aligned hload).1
  obtain ⟨base⟩ :=
    Link.ImportLoadedLink.ofLinkImports (inp := spec.toImport rtObj)
      { linked := hlinkImp
        importsNonEmpty := rfl
        entryEq := rfl
        width64 := rfl
        loadedIs := Pe.load_executableBytes hfits spec.loaded hload
        disjoint := hdisj
        sized := hsized
        biasAligned := fun _ => by
          change spec.config.loadBias % 4096 = 0
          omega }
  exact ⟨⟨rtObj, hrtObj, base, Pe.load_stdHandles hload⟩⟩

/-- `(ObjectFormat.pe runtimePrelude).resolveInputs` agrees with `(m.base.link.objects,
m.base.link.opts)`. -/
public theorem PeLoadedLink.resolveInputs_eq {spec : PeLinkSpec} (m : PeLoadedLink spec)
    {built : Link.Build}
    (ready :
      built.objects = spec.objects ∧
        spec.opts = { entry := "_start", cSymbols := built.cSymbols }) :
    windowsToolchain.objectFormat.resolveInputs built.objects
        { entry := windowsToolchain.entrySymbol, cSymbols := built.cSymbols } =
      (m.base.link.objects, m.base.link.opts) := by
  obtain ⟨hObj, hOpts⟩ := ready
  have hopts' :
    { entry := windowsToolchain.entrySymbol, cSymbols := built.cSymbols } = spec.opts := by
    rw [hOpts]
    rfl
  have hpre : runtimePrelude = [m.rtObj] := by
    unfold runtimePrelude
    rw [m.rtObjOk]
  rw [hObj, hopts']
  simp only [windowsToolchain, ObjectFormat.pe, Linker.linkImportInputs, hpre]
  have hth : Linker.thunkOf (Pe.linkOptions [m.rtObj] spec.opts).machine = some m.base.thunk :=
    m.base.linkedImports.thunkIs
  rw [show (Pe.linkOptions [m.rtObj] spec.opts).imports.isEmpty = false from rfl, hth]
  simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some]
  rw [m.base.objectsEq, m.base.optsEq]

/-! ## Runtime stub placement and service-call helpers -/

/-- Extra stack headroom added to each user function on Windows when no static stack bound is
set. -/
@[expose]
public def winStackPad (built : Link.Build) : Nat :=
  if built.stackBound.isSome then 0 else 120

/-- `Backend.patchedBytes` depends only on `codeBase` and `symbolAddr` at the relocation symbols of
`asm`. -/
private theorem patchedBytes_congr {p1 p2 : Placement} {asm : AsmOut}
    (hbase : p1.codeBase = p2.codeBase)
    (hsym : ∀ r ∈ asm.relocs, p1.symbolAddr r.symbol = p2.symbolAddr r.symbol) :
    Backend.patchedBytes p1 asm = Backend.patchedBytes p2 asm := by
  have go :
    ∀ {α β : Type} {f g : β → α → Option β} (xs : List α) (init : β),
      (∀ x ∈ xs, ∀ b, f b x = g b x) → xs.foldlM f init = xs.foldlM g init := by
    intro α β f g xs
    induction xs with
    | nil =>
      intro _ _
      rfl
    | cons x xs ih =>
      intro init h
      simp only [List.foldlM_cons, h x (.head _) init]
      cases g init x with
      | none => rfl
      | some next => exact ih next fun y hy => h y (.tail _ hy)
  exact go asm.relocs asm.bytes fun r hr _ => by simp [hbase, hsym r hr]

/-- Every kernel32 symbol resolved by `m.base.link.symbolAddr` matches its entry in
`spec.loaded.imports`. -/
private theorem rtStub_thunks {spec : PeLinkSpec} (m : PeLoadedLink spec) :
    ∀ impSym impAddr,
      (if Pe.kernel32Imports.any (·.symbol == impSym) then m.base.link.symbolAddr impSym
          else none) =
          some impAddr →
        spec.loaded.imports.find?
            (fun imp => BitVec.ofNat 64 imp.entry == BitVec.ofNat 64 impAddr) =
          some { symbol := impSym, entry := impAddr } := by
  intro impSym impAddr hImp
  split at hImp
  · rename_i hk32
    obtain ⟨kimp, hkmem, hkeq⟩ := List.any_eq_true.mp hk32
    have hb := m.base.imports_bounds
    have hlenImp := hb.len
    have hbounds := hb.entry
    dsimp only [PeLinkSpec.toImport, Pe.linkOptions] at hlenImp hbounds
    obtain ⟨i, hi, hik⟩ := List.mem_iff_getElem.mp hkmem
    have hiLoaded : i < spec.loaded.imports.length := by
      rw [hlenImp]
      exact hi
    have hsymI : spec.loaded.imports[i].symbol = impSym := by
      rw [(hbounds i hiLoaded hi).symbol, hik, beq_iff_eq.mp hkeq]
    have hentryI := m.base.import_symbolAddr (List.getElem_mem hiLoaded)
    rw [hsymI, hImp, Option.some.injEq] at hentryI
    exact
      m.base.find_import (imp := { symbol := impSym, entry := impAddr })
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

/-- Every precomputed runtime service stub in the Windows runtime list assembles from some
instruction sequence. -/
private theorem rtStubs_assembled :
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

/-- Every precomputed Windows runtime service stub is placed in `m.base.userCode` with its kernel32
thunks resolved in `spec.loaded.imports`. -/
public theorem windows_rtStub_placed {spec : PeLinkSpec} (m : PeLoadedLink spec) {sym : String}
    {num : Nat} (hsvc : windowsService sym = some num) :
    ∃ addr,
      m.base.link.symbolAddr sym = some addr ∧
        Nonempty
          (RuntimeStubPlaced spec.loaded m.base.userCode
            { code := m.base.userCode
              codeBase := addr
              symbolAddr := fun s =>
                if Pe.kernel32Imports.any (·.symbol == s) then m.base.link.symbolAddr s else none
              symbolStack := fun _ => 0 } num) := by
  have hUnfold := runtimeObject_eq.symm.trans m.rtObjOk
  have hStub : ∃ instrs asm, RuntimeStubAsmOut sym num instrs asm := by
    rcases windowsService_cases hsvc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact
        ⟨_, _, rfl, assemble_transfer_eq "ReadFile" (.inl rfl), List.mem_cons_self, by decide, rfl⟩
    · exact
        ⟨_, _, rfl, assemble_transfer_eq "WriteFile" (.inr rfl), .tail _ List.mem_cons_self, by
          decide, rfl⟩
    · exact ⟨_, _, rfl, assemble_exit_eq, .tail _ (.tail _ List.mem_cons_self), by decide, rfl⟩
  obtain ⟨instrs, asm, stub⟩ := hStub
  obtain ⟨fn, hfn⟩ :=
    Link.placeObject_fn_of X64.link_facts
      ⟨[("__mp_read", transferAsm "ReadFile"), ("__mp_write", transferAsm "WriteFile"),
          ("__mp_exit", exitAsm)],
        _, m.rtObj, hUnfold, rtStubs_assembled⟩
      stub.inList
  obtain ⟨addr, bytes, placed⟩ :=
    m.base.fn_placed_in
      { layout := X64.link.textLayout
        codeAlign := windowsTarget.codeAlign
        idx := 0
        obj := m.rtObj
        fn := fn
        atPos := rfl
        placed := hfn.placed
        relocs := fun r hr => by
          rw [hfn.asmEq] at hr ⊢
          exact X64.link_facts.relocs instrs asm stub.assembled r hr
        fnAlignPos := by decide
        fnAlignDvdPage := by decide
        codeAlignDvd := by decide }
  let rtPl : Placement :=
    { code := m.base.userCode
      codeBase := addr
      symbolAddr := fun s =>
        if Pe.kernel32Imports.any (·.symbol == s) then m.base.link.symbolAddr s else none
      symbolStack := fun _ => 0 }
  have hpat : Backend.patchedBytes rtPl asm = some bytes := by
    rw [patchedBytes_congr (p1 := rtPl) (p2 :=
        Placement.mk addr m.base.link.symbolAddr (fun _ => 0) m.base.userCode) rfl
        (fun r hr => by simp [rtPl, stub.relocK32 r hr]),
      ← hfn.asmEq]
    exact
      placed.patched (Placement.mk addr m.base.link.symbolAddr (fun _ => 0) m.base.userCode) rfl rfl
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

/-- Monadic bind of `Except` succeeds iff both steps succeed. -/
private theorem except_bind_eq_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {y : β} :
    (x >>= f) = .ok y ↔ ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | error e => simp [bind, Except.bind]
  | ok a => simp [bind, Except.bind]

/-- A `forIn` loop that throws whenever `fails item = true`, and succeeds, meets no such item. -/
private theorem forIn_check_ok {α : Type} {items : List α} {fails : α → Bool} {message : α → String}
    {done : PUnit.{1}}
    (ok :
      (forIn items PUnit.unit.{1} fun item _ =>
            if fails item = true then
              match (throw (message item) : Except String PUnit.{1}) with
              | Except.error err => Except.error err
              | Except.ok _ => pure (ForInStep.yield PUnit.unit.{1})
            else pure (ForInStep.yield PUnit.unit.{1}) :
          Except String PUnit.{1}) =
        .ok done) :
    ∀ item ∈ items, fails item = false := by
  cases items with
  | nil =>
    intro _ member
    cases member
  | cons first rest =>
    intro item member
    simp only [List.forIn_cons] at ok
    cases firstFails : fails first
    · simp only [firstFails, Bool.false_eq_true, ite_false, pure, Except.pure] at ok
      rcases List.mem_cons.mp member with rfl | inRest
      · exact firstFails
      · exact forIn_check_ok ok item inRest
    · simp [firstFails, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ok

/-- An exported global symbol defined inside an object file. This is a mix of data and proof-only
evidence. -/
private structure ExportedSymbol where
  /-- object defining the symbol -/
  obj : Obj.Object
  /-- exported symbol -/
  sym : Obj.Symbol
  /-- `sym` appears in `obj.symbols` -/
  mem : sym ∈ obj.symbols
  /-- `sym` is global -/
  global : sym.global = true
  /-- `sym` is defined in a section of `obj` -/
  defined : sym.def?.isSome = true

/-- No object in `rest` may export a symbol name already present in `exports` when `Linker.resolve`
succeeds. -/
private theorem resolve_no_dup_after {runs : List Linker.KindRun} (target : ExportedSymbol)
    {rest : List Obj.Object} {object : Nat} {exports : List Linker.Export}
    (ready :
      (∃ res, Linker.resolve runs object exports rest = .ok res) ∧
        (∃ pos : Nat, rest[pos]? = some target.obj) ∧ ∃ ex ∈ exports, ex.name = target.sym.name) :
    False := by
  obtain ⟨hResEx, hAtEx, hEarlier⟩ := ready
  obtain ⟨res, hRes⟩ := hResEx
  obtain ⟨pos, hAt⟩ := hAtEx
  induction rest generalizing object exports res pos with
  | nil => cases hAt
  | cons first rest'
    ih =>
    simp only [Linker.resolve, except_bind_eq_ok, pure, Except.pure, Except.ok.injEq] at hRes
    obtain ⟨addrs, hAddrs, hStep⟩ := hRes
    obtain ⟨⟨⟩, hChecked, hStep⟩ := hStep
    obtain ⟨later, hLater, _⟩ := hStep
    cases pos with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hAt
      subst hAt
      obtain ⟨idx, hIdx⟩ := List.getElem?_of_mem target.mem
      obtain ⟨addr, hAddr, _⟩ := Linker.mapM_ok_getElem? hAddrs hIdx
      have hMine :
        (⟨target.sym.name, addr⟩ : Linker.Export) ∈ Linker.exportsOf target.obj addrs := by
        refine
          List.mem_map.mpr
            ⟨(target.sym, addr), List.mem_filter.mpr ⟨?_, by simp [target.global, target.defined]⟩,
              rfl⟩
        exact
          List.mem_iff_getElem?.mpr
            ⟨idx, by
              rw [List.getElem?_zip_eq_some]
              exact ⟨hIdx, hAddr⟩⟩
      have hFalse := forIn_check_ok hChecked _ hMine
      simp only [Bool.or_eq_false_iff] at hFalse
      obtain ⟨ex, hexMem, hexName⟩ := hEarlier
      have hAny : exports.any (fun earlier => decide (earlier.name = target.sym.name)) = true :=
        List.any_eq_true.mpr ⟨ex, hexMem, by simp [hexName]⟩
      rw [hAny] at hFalse
      cases hFalse.1
    | succ pos' =>
      obtain ⟨ex, hexMem, hexName⟩ := hEarlier
      exact ih (res := later) (pos := pos') ⟨ex, List.mem_append_left _ hexMem, hexName⟩ hLater hAt

/-- Every Windows service symbol is exported by `runtimeObject`. -/
private theorem rtObj_exports_service {rtObj : Obj.Object} (hrt : runtimeObject = .ok rtObj)
    {sym : String} (hSvc : sym ∈ Link.serviceSymbols windowsLink.toolchain) :
    ∃ s ∈ rtObj.symbols, s.name = sym ∧ (s.global && s.def?.isSome) = true := by
  have hCheck :
    ["__mp_read", "__mp_write", "__mp_exit"].all
        (fun name =>
          match
            Backend.placeObject textLayout
              [("__mp_read", transferAsm "ReadFile"), ("__mp_write", transferAsm "WriteFile"),
                ("__mp_exit", exitAsm)]
              (Pe.kernel32Imports.map (·.symbol)) with
          | .ok obj => obj.symbols.any fun s => decide (s.name = name) && s.global && s.def?.isSome
          | .error _ => false) =
      true := by
    decide
  have hMem : sym ∈ ["__mp_read", "__mp_write", "__mp_exit"] := by
    obtain ⟨_, hNum⟩ := windowsService_mem_iff.mp hSvc
    rcases windowsService_cases hNum with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
  have hObj := List.all_eq_true.mp hCheck sym hMem
  rw [← runtimeObject_eq, hrt] at hObj
  obtain ⟨s, hsMem, hsPred⟩ := List.any_eq_true.mp hObj
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hsPred
  exact ⟨s, hsMem, hsPred.1.1, Bool.and_eq_true_iff.mpr ⟨hsPred.1.2, hsPred.2⟩⟩

/-- No function placed in a user object of a `PeLoadedLink` names a Windows runtime service symbol,
because `m.rtObj` exports all three service symbols ahead of `spec.objects` and `Linker.resolve`
refuses duplicate exports. -/
public theorem PeLoadedLink.user_not_service {spec : PeLinkSpec} (m : PeLoadedLink spec)
    {position : Nat} {obj : Obj.Object} {fn : PlacedFn}
    (ready : spec.objects[position]? = some obj ∧ FnPlaced textLayout obj fn) :
    fn.name ∉ Link.serviceSymbols windowsLink.toolchain := by
  intro hSvc
  obtain ⟨rtSym, hrtMem, hrtInfo⟩ := rtObj_exports_service m.rtObjOk hSvc
  obtain ⟨hrtGlob, hrtDef⟩ := Bool.and_eq_true_iff.mp hrtInfo.2
  have hRes := m.base.link.resolved
  rw [m.base.objectsEq] at hRes
  dsimp only [PeLinkSpec.toImport, Pe.linkOptions] at hRes
  simp only [List.cons_append, List.nil_append, Linker.resolve, except_bind_eq_ok, pure,
    Except.pure, Except.ok.injEq] at hRes
  obtain ⟨_, _, hRes⟩ := hRes
  obtain ⟨⟨⟩, _, hRes⟩ := hRes
  obtain ⟨_, hRes, _⟩ := hRes
  obtain ⟨rtAddrs, hrtAddrs, hRes⟩ := hRes
  obtain ⟨⟨⟩, _, hRes⟩ := hRes
  obtain ⟨_, hRes2, _⟩ := hRes
  obtain ⟨rtIdx, hrtIdx⟩ := List.getElem?_of_mem hrtMem
  obtain ⟨rtAddr, hrtAddr, _⟩ := Linker.mapM_ok_getElem? hrtAddrs hrtIdx
  have hExMem : (⟨rtSym.name, rtAddr⟩ : Linker.Export) ∈ Linker.exportsOf m.rtObj rtAddrs := by
    refine
      List.mem_map.mpr ⟨(rtSym, rtAddr), List.mem_filter.mpr ⟨?_, by simp [hrtGlob, hrtDef]⟩, rfl⟩
    exact
      List.mem_iff_getElem?.mpr
        ⟨rtIdx, by
          rw [List.getElem?_zip_eq_some]
          exact ⟨hrtIdx, hrtAddr⟩⟩
  exact
    resolve_no_dup_after ⟨obj, _, ready.2.symbol, rfl, rfl⟩
      ⟨⟨_, hRes2⟩, ⟨position, ready.1⟩,
        ⟨⟨rtSym.name, rtAddr⟩, List.mem_append_right _ hExMem, hrtInfo.1⟩⟩

end Millipede.X64
