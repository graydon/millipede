module

public import Millipede.Target.X64.WindowsTarget
public import Millipede.Object.LinkProofs
public import Millipede.Object.PeLoadProofs
import Millipede.Link.Placed

/-!
# PE linked executables, `windowsLink` facts, and runtime stub placement

Defines `windowsLink : Link.LinkTarget`, proves `windowsLink_toolchain_eq`,
`windowsLink_target_eq`, `windowsLink_facts`, `windowsLink_cfacts`, and `pe_loadStack`, verifies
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

/-- Loader stack-placement guarantee for `windowsLink` from `Pe.load_stackPlaced`. -/
public theorem pe_loadStack : Link.ReactorCode.LoadStackProp windowsLink := fun _ _ _ hload =>
  Pe.load_stackPlaced hload

/-! ## Fast verification of the precomputed runtime object -/

/-- Precomputed assembled output of `transferInstrs tf` for `"ReadFile"` or `"WriteFile"`. -/
@[expose]
public def transferAsm (tf : String) : AsmOut :=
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
@[expose]
public def exitAsm : AsmOut :=
  { bytes := [85, 72, 137, 229, 72, 131, 236, 32, 72, 137, 249, 232, 0, 0, 0, 0, 235, 254]
    relocs := [{ offset := 12, symbol := "ExitProcess", kind := .pc32, addend := -4 }]
    labels := [{ label := 0, offset := 16 }]
    offsets := [0, 1, 4, 8, 11, 16, 16, 18] }

/-- Pure list-based emission of assembler items, equivalent to the `forIn` loop in
`assembleUnchecked`. -/
@[expose]
public def emitList (labels : List LabelOffset) :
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
public theorem assemble_transfer_eq (tf : String) (htf : tf = "ReadFile" ∨ tf = "WriteFile") :
    assemble (transferInstrs tf) = .ok (transferAsm tf) := by
  rcases htf with rfl | rfl <;> exact assemble_eq_of_fast (by decide)

/-- Assembling `exitInstrs` produces `exitAsm`. -/
public theorem assemble_exit_eq : assemble exitInstrs = .ok exitAsm :=
  assemble_eq_of_fast (by decide)

/-- `runtimeObject` equals `Backend.placeObject` applied to the three precomputed runtime stubs. -/
public theorem runtimeObject_eq :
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
public theorem runtimeObject_ok : ∃ rtObj, runtimeObject = .ok rtObj := by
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

/-- Data and proof witness relating a PE `ObjectFormat.pe runtimePrelude` link and `Pe.load` to
the underlying `Link.LoadedLink`. This mixes data and proofs. -/
public structure PeLoadedLink (objects : List Obj.Object) (opts : Linker.LinkOptions)
    (image : Obj.Image) (config : Loader.LoadConfig) (loaded : Loader.Loaded) where
  /-- 8-byte jump thunk descriptor for x86-64 PE imports -/
  thunk : Linker.Thunk
  /-- assembled Windows runtime object containing `__mp_read`, `__mp_write`, and `__mp_exit` -/
  rtObj : Obj.Object
  /-- underlying import-free base image linked before attaching PE import tables -/
  baseImage : Obj.Image
  /-- symbol resolution table for the linked objects -/
  resolution : Linker.Resolution
  /-- section layout runs for the linked objects -/
  runs : List Linker.KindRun
  /-- base address of the kernel32 thunk table in `.text` -/
  code : Nat
  /-- base address of the kernel32 IAT slot table in `.data` -/
  slots : Nat
  /-- underlying `Link.LoadedLink` for the base image -/
  link : Link.LoadedLink
  /-- `runtimeObject` produces `rtObj` -/
  rtObjOk : runtimeObject = .ok rtObj
  /-- `link.resolution` equals `resolution` -/
  resolutionEq : link.resolution = resolution
  /-- `link.opts` equals `Pe.linkOptions [rtObj] opts` -/
  optsEq : link.opts = Pe.linkOptions [rtObj] opts
  /-- `link.objects` starts with the kernel32 import object and `rtObj` followed by `objects` -/
  objectsEq :
    link.objects = Linker.importObject .x86_64 thunk Pe.kernel32Imports :: rtObj :: objects
  /-- `link.image` equals `baseImage` -/
  imageEq : link.image = baseImage
  /-- `link.config` equals `config` -/
  configEq : link.config = config
  /-- `Linker.LinkedImports` witness connecting `image` to `baseImage` -/
  linkedImports :
    Linker.LinkedImports objects (Pe.linkOptions [rtObj] opts) image thunk baseImage resolution runs
      code slots
  /-- `loaded` equals `Loader.Loaded.ofImage config image` -/
  loadedIs : loaded = Loader.Loaded.ofImage config image
  /-- executable regions of `loaded` match those of `link.loaded` -/
  execRegionsEq : loaded.executableRegions = link.loaded.executableRegions
  /-- memory regions of `loaded` match those of `link.loaded` -/
  memRegionsEq : loaded.memory.regions = link.loaded.memory.regions
  /-- loaded entry point equals `link.bias + baseImage.entry` -/
  entryEq : loaded.entry = link.bias + baseImage.entry
  /-- each x86-64 import thunk is 8 bytes long -/
  thunkLen : thunk.bytes.length = 8
  /-- `loaded.stdHandles` holds three distinct handle values -/
  stdHandlesOk : loaded.stdHandles.length = 3 ∧ loaded.stdHandles.Nodup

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

/-- Unpacked witnesses from `Linker.linkImports_ok` when PE imports are present. This mixes data
and proofs. -/
private structure LinkedImportsData (objects : List Obj.Object) (opts : Linker.LinkOptions)
    (image : Obj.Image) where
  /-- import thunk descriptor -/
  thunk : Linker.Thunk
  /-- base image before import metadata -/
  baseImage : Obj.Image
  /-- symbol resolution table -/
  resolution : Linker.Resolution
  /-- section layout runs -/
  runs : List Linker.KindRun
  /-- thunk block base address -/
  code : Nat
  /-- import slot table base address -/
  slots : Nat
  /-- `Linker.LinkedImports` proof witness -/
  ok : Linker.LinkedImports objects opts image thunk baseImage resolution runs code slots

/-- `LinkedImportsData`, `Pe.imageFits`, and `Pe.load` facts assemble into `PeLoadedLink`. -/
private theorem peLoadedLink_build {spec : PeLinkSpec} {rtObj : Obj.Object}
    (hrtObj : runtimeObject = .ok rtObj)
    (li : LinkedImportsData spec.objects (Pe.linkOptions [rtObj] spec.opts) spec.image)
    (hfits : Pe.imageFits spec.image = true)
    (hload : Pe.load spec.config (Pe.executableBytes spec.image) = .ok spec.loaded) :
    Nonempty (PeLoadedLink spec.objects spec.opts spec.image spec.config spec.loaded) := by
  have hloaded := Pe.load_executableBytes hfits spec.loaded hload
  obtain ⟨hdisj, hsized⟩ := Pe.load_mappings hload
  have hbiasAligned := (Pe.load_bias_aligned hload).1
  obtain ⟨_, _, himgFits⟩ := Pe.imageFits_fits hfits
  obtain ⟨_, baseSpec⟩ := Linker.link_spec ⟨_, _, _, li.ok.baseOk⟩
  have himpFalse : spec.image.imports.isEmpty = false := by
    have := himgFits.some
    cases h : spec.image.imports <;> simp_all
  have hbaseEmpty : li.baseImage.imports.isEmpty = true := by
    rw [baseSpec.noImports]
    rfl
  have hthunk : li.thunk.bytes.length = 8 := by
    have hth := li.ok.thunkIs
    simp [Pe.linkOptions, Linker.thunkOf] at hth
    rw [← hth]
    decide
  let baseObjs := Linker.importObject .x86_64 li.thunk Pe.kernel32Imports :: rtObj :: spec.objects
  have hobjs :
    Linker.importObject (Pe.linkOptions [rtObj] spec.opts).machine li.thunk
            (Pe.linkOptions [rtObj] spec.opts).imports ::
          (Pe.linkOptions [rtObj] spec.opts).prelude ++
        spec.objects =
      baseObjs := by
    simp [baseObjs, Pe.linkOptions]
  let baseLoaded := Loader.Loaded.ofImage spec.config li.baseImage
  have hreg :
    spec.loaded.mappings = baseLoaded.mappings ∧
      spec.loaded.executableRegions = baseLoaded.executableRegions ∧
      spec.loaded.memory.regions = baseLoaded.memory.regions := by
    refine ⟨?_, ?_, ?_⟩ <;>
      ( rw [hloaded]
        dsimp only [baseLoaded, Loader.Loaded.ofImage]
        rw [li.ok.segments, li.ok.entry, li.ok.positionIndependent, hbaseEmpty, himpFalse]
        simp only [Bool.false_eq_true, ↓reduceIte, Loader.Loaded.ofSegments,
          Loader.Loaded.executableRegions])
  let hbaseLink : Link.LoadedLink :=
    { objects := baseObjs, opts := Pe.linkOptions [rtObj] spec.opts, image := li.baseImage
      resolution := li.resolution, config := spec.config, loaded := baseLoaded
      linked := by simpa [hobjs] using li.ok.baseOk
      resolved := by
        have h := li.ok.resolved
        rw [li.ok.runsIs] at h
        simpa [hobjs] using h
      state := by simp [baseLoaded, Loader.Loaded.ofImage, hbaseEmpty]
      disjoint := by simpa [hreg.1] using hdisj
      sized := fun mp hmp => hsized mp (by simpa [hreg.1] using hmp)
      biasAligned := fun _ => by
        change spec.config.loadBias % 4096 = 0
        omega }
  exact
    ⟨⟨li.thunk, rtObj, li.baseImage, li.resolution, li.runs, li.code, li.slots, hbaseLink, hrtObj,
        rfl, rfl, rfl, rfl, rfl, li.ok, hloaded, hreg.2.1, hreg.2.2, by
        rw [hloaded]
        simp [Loader.Loaded.ofImage, himpFalse, li.ok.entry, Link.LoadedLink.bias, hbaseLink,
          li.ok.positionIndependent]
        rfl, hthunk, Pe.load_stdHandles hload⟩⟩

/-- Linking and loading with `ObjectFormat.pe` constructs `PeLoadedLink`. -/
public theorem peLoadedLink_of {spec : PeLinkSpec}
    (hlink : (ObjectFormat.pe runtimePrelude).link spec.objects spec.opts = .ok spec.image)
    (hload :
      (ObjectFormat.pe runtimePrelude).load spec.config
          ((ObjectFormat.pe runtimePrelude).writeExecutable spec.image) =
        .ok spec.loaded) :
    Nonempty (PeLoadedLink spec.objects spec.opts spec.image spec.config spec.loaded) := by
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
  rcases Linker.linkImports_ok hlinkImp with ⟨hnoImp, -⟩ | ⟨_, h⟩
  · simp [Pe.linkOptions, Pe.kernel32Imports] at hnoImp
  · obtain ⟨thunk, baseImage, h⟩ := h
    obtain ⟨resolution, runs, h⟩ := h
    obtain ⟨code, slots, ok⟩ := h
    exact
      peLoadedLink_build hrtObj ⟨thunk, baseImage, resolution, runs, code, slots, ok⟩ hfits hload

namespace PeLoadedLink

variable {objects : List Obj.Object} {opts : Linker.LinkOptions} {image : Obj.Image}
  {config : Loader.LoadConfig} {loaded : Loader.Loaded}
  (m : PeLoadedLink objects opts image config loaded)

/-- All code pieces above the 4 kernel32 thunks at `m.link.bias + m.code + 32`. -/
@[expose]
public def userCode : List CodePiece :=
  m.link.textCode.filter fun p => decide (m.link.bias + m.code + 32 ≤ p.base)

/-- The PE image carries exactly 4 imports, so its import list is nonempty. -/
private theorem imports_four (m : PeLoadedLink objects opts image config loaded) :
    image.imports.length = 4 ∧ image.imports.isEmpty = false := by
  have hlen : image.imports.length = 4 := by
    rw [m.linkedImports.importsLength]
    rfl
  exact ⟨hlen, by cases h : image.imports <;> simp_all⟩

/-- Distinct entries of a `Loader.disjointRegions` list do not overlap. -/
private theorem disjointRegions_getElem :
    ∀ {rs : List Region},
      Loader.disjointRegions rs = true →
        ∀ {i j : Nat} (hi : i < rs.length) (hj : j < rs.length),
          i ≠ j → Loader.regionsOverlap rs[i] rs[j] = false
  | [], _, _, _, hi, _, _ => by simp at hi
  | r :: rs, h, i, j, hi, hj, hne => by
    have hOrig := h
    simp only [Loader.disjointRegions, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
    rcases Nat.lt_trichotomy i j with hij | rfl | hij
    · cases i with
      | zero =>
        cases j with
        | zero => omega
        | succ j' =>
          have hj' : j' < rs.length := by simpa using hj
          exact h.1 rs[j'] (List.getElem_mem hj')
      | succ i' =>
        cases j with
        | zero => omega
        | succ j' =>
          exact disjointRegions_getElem h.2 (by simpa using hi) (by simpa using hj) (by omega)
    · exact absurd rfl hne
    · have hsymm : ∀ a b : Region, Loader.regionsOverlap a b = Loader.regionsOverlap b a := by
        intro a b
        simp only [Loader.regionsOverlap]
        by_cases ha : a.size = 0 <;> by_cases hb : b.size = 0 <;> simp [ha, hb] <;>
          by_cases h1 : a.base < b.base + b.size <;>
          by_cases h2 : b.base < a.base + a.size <;>
          simp [h1, h2]
      rw [hsymm]
      exact disjointRegions_getElem hOrig hj hi hne.symm

/-- The image load bias equals `m.link.bias`. -/
private theorem bias_eq (m : PeLoadedLink objects opts image config loaded) :
    (if image.positionIndependent then config.loadBias else 0) = m.link.bias := by
  unfold Link.LoadedLink.bias
  rw [m.imageEq, m.configEq, ← m.linkedImports.positionIndependent]

/-- `loaded.imports` maps each `image.imports` entry by shifting its thunk address by `m.link.bias`. -/
private theorem impList_eq (m : PeLoadedLink objects opts image config loaded) :
    loaded.imports =
      image.imports.map fun imp => { symbol := imp.symbol, entry := m.link.bias + imp.thunk } := by
  simpa [Loader.Loaded.ofImage, m.imports_four.2, m.bias_eq] using
    congrArg Loader.Loaded.imports m.loadedIs

/-- Every element of `Linker.placeRun pos refs` comes from `refs`. -/
private theorem mem_placeRun_ref :
    ∀ {pos : Nat} {refs : List Linker.SectionRef} {placed : Linker.Placed},
      placed ∈ Linker.placeRun pos refs → placed.ref ∈ refs
  | _, [], _, h => by cases h
  | _, _ :: _, _, h => by
    rcases List.mem_cons.mp h with rfl | h'
    · exact .head _
    · exact .tail _ (mem_placeRun_ref h')

/-- Any section reference with object index 0 in `sectionRefs (obj0 :: rest)` comes from
`obj0.sections`. -/
private theorem mem_sectionRefs_zero {obj0 : Obj.Object} {rest : List Obj.Object}
    {ref : Linker.SectionRef} (hmem : ref ∈ Linker.sectionRefs (obj0 :: rest))
    (h0 : ref.object = 0) : obj0.sections[ref.index]? = some ref.sec := by
  have hge :
    ∀ {α : Type} {l : List α} {k : Nat} {x : α} {i : Nat}, (x, i) ∈ l.zipIdx k → k ≤ i := by
    intro α l
    induction l with
    | nil =>
      intro _ _ _ h
      cases h
    | cons _ _ ih =>
      intro k x i h
      rcases List.mem_cons.mp h with h1 | h2
      · cases h1
        omega
      · have := ih h2
        omega
  simp only [Linker.sectionRefs, List.zipIdx_cons, List.flatMap_cons, List.mem_append, List.mem_map,
    List.mem_flatMap] at hmem
  rcases hmem with ⟨⟨s, i⟩, hsi, rfl⟩ | ⟨⟨o, oi⟩, ho, ⟨s, i⟩, _, rfl⟩
  · exact List.mem_zipIdx_iff_getElem?.mp hsi
  · have := hge ho
    dsimp only at h0
    omega

/-- Evidence locating an import object's 32-byte `.text` or `.data` section inside a segment of
`m.link.image`. This is proof-only evidence. -/
private structure ImportSegOut (secIdx addr : Nat) (seg : Obj.Segment) : Prop where
  /-- `seg` belongs to `m.link.image.segments` -/
  segMem : seg ∈ m.link.image.segments
  /-- `seg` has kind `.text` for section 0 and `.data` for section 1 -/
  kindEq : seg.kind = (if secIdx = 0 then .text else .data)
  /-- `addr` lies at or above `seg.vaddr` -/
  vaddrLe : seg.vaddr ≤ addr
  /-- the 32-byte import section ends within `seg.bytes` -/
  endLe : addr + 32 ≤ seg.vaddr + seg.bytes.length

/-- Section 0 or section 1 of object 0 lies inside a matching segment of `m.link.image`. -/
private theorem importSec_in_seg (m : PeLoadedLink objects opts image config loaded)
    {secIdx addr : Nat} (hsec : Linker.sectionAddress m.runs 0 secIdx = some addr)
    (hidx : secIdx = 0 ∨ secIdx = 1) : ∃ seg, m.ImportSegOut secIdx addr seg := by
  simp only [Linker.sectionAddress, Option.map_eq_some_iff] at hsec
  obtain ⟨placed, hfind, haddr⟩ := hsec
  have hmem := List.mem_of_find?_eq_some hfind
  have hpred := List.find?_some hfind
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
  obtain ⟨run, hrunMem, hplacedMem⟩ := List.mem_flatMap.mp hmem
  rw [m.linkedImports.runsIs] at hrunMem
  have hrunPlaced := Linker.layoutRuns_placed run hrunMem
  rw [hrunPlaced] at hplacedMem
  have hrefMem := (List.mem_filter.mp (mem_placeRun_ref hplacedMem)).1
  have hsecAt := mem_sectionRefs_zero hrefMem hpred.1
  rw [hpred.2] at hsecAt
  have hkindPlaced : placed.ref.sec.kind = run.kind :=
    of_decide_eq_true (List.mem_filter.mp (mem_placeRun_ref hplacedMem)).2
  have hsecEq :
    placed.ref.sec.kind = (if secIdx = 0 then .text else .data) ∧
      placed.ref.sec.bytes.length = 32 := by
    rcases hidx with rfl | rfl <;>
      simp only [Linker.importObject, Pe.linkOptions, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.some.injEq] at hsecAt <;>
      rw [← hsecAt] <;>
      simp [m.thunkLen, Bytes.zeros, show Pe.kernel32Imports.length = 4 from rfl]
  obtain ⟨secData, secOut⟩ :=
    Linker.link_section_spec ⟨_, _, _, m.linkedImports.baseOk⟩ hrunMem
      (by
        rw [← hkindPlaced, hsecEq.1]
        rcases hidx with rfl | rfl <;> simp)
      (by
        rw [hrunPlaced]
        exact hplacedMem)
  obtain ⟨fixes, hfixes, hbytesEq⟩ := Linker.linkedSection_ok secOut.sectionLinked.linked
  have hbl : secData.bytes.length = placed.ref.sec.bytes.length := by
    rw [hbytesEq]
    exact Linker.patchAll_length (Linker.sectionFixes_fit secOut.sectionLinked.fits hfixes)
  have hhi := secOut.endLe
  rw [hbl, hsecEq.2, haddr] at hhi
  exact
    ⟨secData.segment, by
      rw [m.imageEq]
      exact secOut.segMem, by rw [secOut.kindEq, ← hkindPlaced, hsecEq.1], by
      rw [← haddr]
      exact secOut.vaddrLe, hhi⟩

/-- Bounds and exact addresses of the four loaded kernel32 thunks. -/
public theorem imports_bounds (m : PeLoadedLink objects opts image config loaded) :
    loaded.imports.length = 4 ∧
      (∀ (i : Nat) (hi4 : i < 4) (hi : i < loaded.imports.length),
        loaded.imports[i].symbol = Pe.kernel32Imports[i].symbol ∧
          loaded.imports[i].entry = m.link.bias + m.code + 8 * i ∧
          m.link.bias + m.code ≤ loaded.imports[i].entry ∧
          loaded.imports[i].entry + 8 ≤ m.link.bias + m.code + 32) ∧
      m.link.bias + m.code + 32 ≤ 2 ^ 47 := by
  have himpLen := m.imports_four.1
  refine ⟨by rw [m.impList_eq, List.length_map, himpLen], fun i hi4 hi => ?_, ?_⟩
  · have hie :=
      m.linkedImports.importEach i (by omega)
        (by
          rw [← m.linkedImports.importsLength]
          omega)
    simp only [Pe.linkOptions] at hie
    have hsym : image.imports[i].symbol = Pe.kernel32Imports[i].symbol := by grind
    have hent : image.imports[i].thunk = m.code + i * m.thunk.bytes.length := by grind
    simp only [m.impList_eq, List.getElem_map, hsym, hent, m.thunkLen, true_and]
    exact ⟨by omega, by omega, by omega⟩
  · obtain ⟨seg, segOut⟩ := m.importSec_in_seg m.linkedImports.codeAt (.inl rfl)
    have hmap := (m.link.segment_mapped segOut.segMem).2
    have hlo := segOut.vaddrLe
    have hhi := segOut.endLe
    omega

/-- Finding a loaded PE import by its 64-bit entry address uniquely returns `imp`. -/
public theorem find_import (m : PeLoadedLink objects opts image config loaded)
    {imp : Loader.LoadedImport} (hmem : imp ∈ loaded.imports) :
    loaded.imports.find? (fun x => BitVec.ofNat 64 x.entry == BitVec.ofNat 64 imp.entry) =
      some imp := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
  obtain ⟨_, hbounds, _⟩ := m.imports_bounds
  rw [List.find?_eq_some_iff_getElem]
  refine ⟨by simp, i, hi, rfl, fun j hj => ?_⟩
  have hiB := hbounds i (by omega) hi
  have hjB := hbounds j (by omega) (by omega)
  simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
  intro heq
  have hnat := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : loaded.imports[i].entry < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : loaded.imports[j].entry < 2 ^ 64)] at hnat
  omega

/-- Each loaded PE import thunk fits inside the 32-byte import thunk range. -/
public theorem import_entry_le (m : PeLoadedLink objects opts image config loaded) {i : Nat}
    (hi : i < loaded.imports.length) : loaded.imports[i].entry + 8 ≤ m.link.bias + m.code + 32 := by
  obtain ⟨hlen, hbounds, _⟩ := m.imports_bounds
  have hb := hbounds i (by omega) hi
  grind

/-- No `.text` segment address lies inside any PE import IAT slot in `.data`. -/
private theorem text_not_in_slot {seg : Obj.Segment} (hseg : seg ∈ m.link.image.segments)
    (hk : seg.kind = .text) {addr : Nat} (hlo : m.link.bias + seg.vaddr ≤ addr)
    (hhi : addr < m.link.bias + seg.vaddr + seg.bytes.length) :
    (image.imports.any fun imp => Loader.inSlot m.link.bias imp addr) = false := by
  obtain ⟨dataSeg, dataOut⟩ := m.importSec_in_seg m.linkedImports.slotsAt (.inr rfl)
  obtain ⟨i, hi, hsegEq⟩ := List.mem_iff_getElem.mp hseg
  obtain ⟨j, hj, hdataEq⟩ := List.mem_iff_getElem.mp dataOut.segMem
  have hne : i ≠ j := fun h => by
    subst h
    have heq := hsegEq.symm.trans hdataEq
    rw [heq, dataOut.kindEq] at hk
    cases hk
  have hdisj := m.link.disjoint
  rw [m.link.loaded_eq] at hdisj
  have hnoOv :=
    disjointRegions_getElem hdisj (i := i) (j := j)
      (by
        simp [Loader.Loaded.ofSegments]
        omega)
      (by
        simp [Loader.Loaded.ofSegments]
        omega)
      hne
  simp only [Loader.Loaded.ofSegments, List.map_append, List.map_map] at hnoOv
  rw [List.getElem_append_left
      (by
        simp
        omega),
    List.getElem_append_left
      (by
        simp
        omega),
    List.getElem_map, List.getElem_map, Function.comp_apply, Function.comp_apply, hsegEq,
    hdataEq] at hnoOv
  have hsegSz := (m.link.segment_mapped hseg).2.1
  have hdataSz := (m.link.segment_mapped dataOut.segMem).2.1
  have himpLen := m.imports_four.1
  rw [Bool.eq_false_iff]
  intro hany
  obtain ⟨_, himp, hin⟩ := List.any_eq_true.mp hany
  obtain ⟨k, hk4, rfl⟩ := List.mem_iff_getElem.mp himp
  have hslot : image.imports[k].slot = m.slots + 8 * k := by
    have hie :=
      m.linkedImports.importEach k (by omega)
        (by
          rw [← m.linkedImports.importsLength]
          exact hk4)
    grind
  simp only [Loader.inSlot, Bool.and_eq_true, decide_eq_true_eq, hslot] at hin
  have hslotLo := dataOut.vaddrLe
  have hslotHi := dataOut.endLe
  have hov :
    Loader.regionsOverlap (Loader.imageMapping m.link.bias seg).region
        (Loader.imageMapping m.link.bias dataSeg).region =
      true := by
    unfold Loader.regionsOverlap Loader.imageMapping
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
  simp [hov] at hnoOv

/-- Text bytes in `loaded.memory` agree with `m.link.loaded.memory` because import slots live in
`.data`. -/
private theorem text_bytes_eq {seg : Obj.Segment} (hseg : seg ∈ m.link.image.segments)
    (hk : seg.kind = .text) {addr : Nat} (hlo : m.link.bias + seg.vaddr ≤ addr)
    (hhi : addr < m.link.bias + seg.vaddr + seg.bytes.length) :
    loaded.memory.bytes addr = m.link.loaded.memory.bytes addr := by
  have himpFalse := m.imports_four.2
  have hnotSlot := m.text_not_in_slot hseg hk hlo hhi
  rw [congrFun (congrArg (fun x => x.memory.bytes) m.loadedIs) addr, m.link.loaded_eq]
  simp only [Loader.Loaded.ofImage, himpFalse, Bool.false_eq_true, ↓reduceIte, m.bias_eq,
    Loader.slotBytes, hnotSlot, Loader.Loaded.ofSegments, m.imageEq, m.configEq,
    ← m.linkedImports.segments]

/-- Any range starting at or above `m.link.bias + m.code + 32` is disjoint from `loaded.imports`. -/
private theorem importFree_above {base count : Nat} (habove : m.link.bias + m.code + 32 ≤ base) :
    windowsImportFree loaded.imports base count = true := by
  rw [windowsImportFree, List.all_eq_true]
  intro imp himp
  obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp himp
  obtain ⟨_, hbounds, hlt47⟩ := m.imports_bounds
  have hbIdx := hbounds idx (by omega) hidx
  simp [Backend.inRange]
  omega

/-- Every piece of `m.userCode` is placed and executable under `windowsTarget` on `(env,
loaded)`. -/
public theorem userCode_in {env : MachEnv}
    (hexec :
      ∀ addr count,
        X64.executable env addr count =
          (List.range count).all fun i =>
            loaded.executableRegions.any fun x => x.contains (addr + i)) :
    windowsTarget.CodeIn (env, loaded) loaded.memory m.userCode := by
  have hbaseIn : X64.link.CodeIn env m.link.loaded.memory m.link.textCode :=
    m.link.textCode_in
      (fun addr count => by
        change X64.executable env addr count = _
        simpa [m.execRegionsEq] using hexec addr count)
      (by cases m.link.opts.machine <;> decide)
  intro piece hp
  simp only [userCode, List.mem_filter, decide_eq_true_eq] at hp
  obtain ⟨htc, habove⟩ := hp
  have hpBase := hbaseIn piece htc
  simp only [Link.LoadedLink.textCode, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_range, beq_iff_eq] at htc
  obtain ⟨seg, hseg, hlow⟩ := htc
  obtain ⟨low, lowLt, hcount⟩ := hlow
  obtain ⟨count, countLt, pieceEq⟩ := hcount
  subst pieceEq
  have hlen : (List.take count (List.drop low seg.bytes)).length = count := by
    simp
    omega
  have hb := hpBase.bytesAt
  have hf := hpBase.fetchable
  have hr := hpBase.readOnly
  have hnw := hpBase.noWrap
  dsimp only at hb hf hr hnw habove
  rw [hlen] at hb hf hr
  have hread :
    loaded.memory.readBytes (m.link.bias + seg.vaddr + low) count =
      m.link.loaded.memory.readBytes (m.link.bias + seg.vaddr + low) count :=
    List.map_congr_left fun i hi =>
      m.text_bytes_eq hseg.1 hseg.2 (by omega)
        (by
          have hlt := List.mem_range.mp hi
          omega)
  refine
    ⟨by
      dsimp only
      rw [hlen, hread]
      exact hb, ?_, fun i hi => by
      dsimp only at hi ⊢
      simp only [Memory.writable, m.memRegionsEq]
      rw [hlen] at hi
      exact hr i hi, hnw⟩
  dsimp only
  rw [hlen]
  change
    X64.executable env (m.link.bias + seg.vaddr + low) count &&
      windowsImportFree loaded.imports (m.link.bias + seg.vaddr + low) count = true
  rw [Bool.and_eq_true, m.importFree_above habove]
  exact ⟨by simpa [X64.link, X64.target] using hf, rfl⟩

/-- Every piece of `m.userCode` has `base < 2 ^ 64`. -/
public theorem userCode_lt_2p64 {piece : CodePiece} (hmem : piece ∈ m.userCode) :
    piece.base < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.le_add_right _ _)
    (m.userCode_in (X64.link_facts.loadEnv_executable default loaded) piece hmem).noWrap

/-- Placement properties of a function `fn` in `m.userCode` above the kernel32 thunks. This is
proof-only evidence. -/
public structure PeFnPlaced (fn : PlacedFn) (addr : Nat) (bytes : List UInt8) : Prop where
  /-- `fn.name` resolves to `addr` in `m.link.symbolAddr` -/
  symbolAddr : m.link.symbolAddr fn.name = some addr
  /-- `addr` meets `windowsTarget.codeAlign` -/
  aligned : windowsTarget.codeAlign ∣ addr
  /-- `addr` sits at or above the 32-byte kernel32 thunk table -/
  aboveThunks : m.link.bias + m.code + 32 ≤ addr
  /-- every loaded PE import thunk sits strictly below `addr` -/
  aboveImports : ∀ imp ∈ loaded.imports, imp.entry < addr
  /-- patching `fn.asm` at `addr` with `m.link.symbolAddr` produces `bytes` -/
  patched :
    ∀ placement : Placement,
      placement.codeBase = addr →
        placement.symbolAddr = m.link.symbolAddr →
        Backend.patchedBytes placement fn.asm = some bytes
  /-- the patched code piece belongs to `m.userCode` -/
  piece : { base := addr, bytes := bytes } ∈ m.userCode

/-- Placement of any function from the runtime prelude or a user object in `m.userCode`. -/
public theorem fn_placed_in {idx : Nat} {obj : Obj.Object} {fn : PlacedFn}
    (hobj : (m.rtObj :: objects)[idx]? = some obj) (hfn : FnPlaced X64.link.textLayout obj fn)
    (hrelocs :
      ∀ r : AsmReloc,
        r ∈ fn.asm.relocs →
          r.kind.isAbsolute = false ∧ r.offset + Linker.fieldWidth r.kind ≤ fn.asm.bytes.length) :
    ∃ addr bytes, m.PeFnPlaced fn addr bytes := by
  obtain ⟨addr, bytes, hfat⟩ :=
    m.link.fn_placed (layout := X64.link.textLayout)
      ⟨idx + 1, obj, fn, by
        rw [m.objectsEq]
        exact hobj, hfn, hrelocs, by decide, by decide⟩
  obtain ⟨secBytes, hsecs, _⟩ := hfn.text
  obtain ⟨symIdx, hsymIdx, hsymEq⟩ := List.mem_iff_getElem.mp hfn.symbol
  have hsymAbove :=
    m.linkedImports.textSymbolAbove hobj (List.getElem?_eq_some_iff.mpr ⟨hsymIdx, hsymEq⟩) rfl
      (by
        rw [hsecs]
        rfl : obj.sections[0]? = some ⟨".text", .text, X64.link.textLayout.fnAlign, secBytes⟩)
      rfl
  rw [← m.resolutionEq] at hsymAbove
  obtain ⟨ex, hexFind, hexAddr⟩ := hsymAbove.2 rfl
  have hexAddrSym : m.link.symbolAddr fn.name = some (m.link.bias + ex.addr) := by
    simp [Link.LoadedLink.symbolAddr, hexFind]
  have hfatSym := hfat.symbol
  rw [hexAddrSym] at hfatSym
  cases hfatSym
  have habove : m.link.bias + m.code + 32 ≤ m.link.bias + ex.addr := by
    have h1 := hsymAbove.1
    rw [← hexAddr, m.thunkLen,
      show (Pe.linkOptions [m.rtObj] opts).imports.length = 4 from rfl] at h1
    omega
  refine
    ⟨m.link.bias + ex.addr, bytes, hexAddrSym, Nat.dvd_trans (by decide : 1 ∣ 16) hfat.aligned,
      habove, fun imp himp => ?_, hfat.patched, by
      simp only [userCode, List.mem_filter, decide_eq_true_eq]
      exact ⟨hfat.piece, habove⟩⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp himp
  have hiB := m.import_entry_le hi
  omega

/-- Every user function is placed in `m.userCode` above all kernel32 thunks. -/
public theorem fn_placed_user {position : Nat} {obj : Obj.Object} {fn : PlacedFn}
    (hobj : objects[position]? = some obj) (hfn : FnPlaced X64.link.textLayout obj fn)
    (hrelocs :
      ∀ r : AsmReloc,
        r ∈ fn.asm.relocs →
          r.kind.isAbsolute = false ∧ r.offset + Linker.fieldWidth r.kind ≤ fn.asm.bytes.length) :
    ∃ addr bytes, m.PeFnPlaced fn addr bytes :=
  m.fn_placed_in (idx := position + 1) (by simpa [List.getElem?_cons_succ] using hobj) hfn hrelocs

/-- Each loaded PE import symbol resolves to `imp.entry` in `m.link.symbolAddr`. -/
public theorem import_symbolAddr {imp : Loader.LoadedImport} (hmem : imp ∈ loaded.imports) :
    m.link.symbolAddr imp.symbol = some imp.entry := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
  have hmemEq := congrArg (·[i]?) m.impList_eq
  have hiImp : i < image.imports.length := by
    have h4 := m.imports_four.1
    have hb := m.imports_bounds.1
    omega
  have hie :=
    m.linkedImports.importEach i hiImp
      (by
        rw [← m.linkedImports.importsLength]
        omega)
  have hex :
    ∃ ex,
      m.resolution.exports.find? (fun ex => decide (ex.name = image.imports[i].symbol)) = some ex ∧
        ex.addr = image.imports[i].thunk := by
    grind
  obtain ⟨ex, hexFind, hexAddr⟩ := hex
  simp only [List.getElem?_eq_some_iff.mpr ⟨hi, rfl⟩, List.getElem?_map,
    List.getElem?_eq_some_iff.mpr ⟨hiImp, rfl⟩, Option.map_some, Option.some.injEq] at hmemEq
  rw [hmemEq]
  simp only [Link.LoadedLink.symbolAddr, m.resolutionEq, hexFind, Option.map_some]
  exact congrArg (m.link.bias + ·) hexAddr |> congrArg some

/-- The entry symbol `opts.entry` resolves to `loaded.entry` in `m.link.symbolAddr`. -/
public theorem entry_symbolAddr : m.link.symbolAddr opts.entry = some loaded.entry := by
  obtain ⟨linkData, linkSpec⟩ := Linker.link_spec ⟨_, _, _, m.linkedImports.baseOk⟩
  have hres1 := m.link.resolved
  rw [m.objectsEq, m.optsEq] at hres1
  have hresOk' :
    Linker.resolve
        (Linker.imageLayout
          (Linker.importObject .x86_64 m.thunk Pe.kernel32Imports :: m.rtObj :: objects)
          (Pe.linkOptions [m.rtObj] opts))
        0 (Pe.linkOptions [m.rtObj] opts).cExports
        (Linker.importObject .x86_64 m.thunk Pe.kernel32Imports :: m.rtObj :: objects) =
      .ok linkData.resolution := by
    simpa [Pe.linkOptions] using linkSpec.resolved
  rw [hresOk'] at hres1
  have hresEq : linkData.resolution = m.link.resolution := Except.ok.inj hres1
  have hexFind := linkSpec.entryFound
  have hexEntry := linkSpec.imageEntry
  dsimp only at hexFind hexEntry
  rw [hresEq, show (Pe.linkOptions [m.rtObj] opts).entry = opts.entry from rfl] at hexFind
  rw [m.entryEq]
  simp [Link.LoadedLink.symbolAddr, hexFind, hexEntry]

/-- Under a PE link, `Build.cAddress` equals `m.link.symbolAddr`. -/
public theorem symbolAddr_eq_cAddress {built : Link.Build} (hobjs : built.objects = objects)
    (hopts : opts = { entry := "_start", cSymbols := built.cSymbols }) (himg : built.image = image)
    (sym : String) :
    Link.Build.cAddress windowsToolchain built config sym = m.link.symbolAddr sym := by
  unfold Link.Build.cAddress
  have hopts' : { entry := windowsToolchain.entrySymbol, cSymbols := built.cSymbols } = opts := by
    rw [hopts]
    rfl
  have hpre : runtimePrelude = [m.rtObj] := by
    unfold runtimePrelude
    rw [m.rtObjOk]
  have hresIn :
    (windowsToolchain.objectFormat.resolveInputs built.objects
        { entry := windowsToolchain.entrySymbol, cSymbols := built.cSymbols }) =
      (m.link.objects, m.link.opts) := by
    rw [hobjs, hopts']
    simp only [windowsToolchain, ObjectFormat.pe, Linker.linkImportInputs, hpre]
    have hth : Linker.thunkOf (Pe.linkOptions [m.rtObj] opts).machine = some m.thunk := by
      have hth' := m.linkedImports.thunkIs
      simpa [Pe.linkOptions] using hth'
    rw [show (Pe.linkOptions [m.rtObj] opts).imports.isEmpty = false from rfl, hth]
    simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some]
    rw [m.objectsEq, m.optsEq]
    simp only [Pe.linkOptions]
    rfl
  have hsym :
    Link.symbolAddress m.link.objects m.link.opts sym =
      Option.map (·.addr) (m.link.resolution.exports.find? fun ex => decide (ex.name = sym)) := by
    unfold Link.symbolAddress Link.symbolExports Link.exportAddress
    rw [m.link.resolved]
    simp only [Except.toOption, bind, Option.map_some, Option.bind_some,
      show (fun (ex : Linker.Export) => ex.name == sym) = (fun ex => decide (ex.name = sym)) from
          funext fun ex => by
            rw [Bool.eq_iff_iff]
            simp]
  have hbias :
    (if built.image.positionIndependent = true then config.loadBias else 0) = m.link.bias := by
    unfold Link.LoadedLink.bias
    rw [himg, m.imageEq, m.linkedImports.positionIndependent, m.configEq]
  rw [hresIn]
  dsimp only
  rw [hsym, hbias]
  unfold Link.LoadedLink.symbolAddr
  cases m.link.resolution.exports.find? fun ex => decide (ex.name = sym) <;> simp [Nat.add_comm]

end PeLoadedLink

/-! ## Runtime stub placement and service-call helpers -/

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

end Millipede.X64
