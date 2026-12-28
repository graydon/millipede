module

public import Millipede.Target.X64.WindowsTarget
public import Millipede.Object.LinkProofs
public import Millipede.Object.PeLoadProofs

/-!
# PE linked executables and runtime placement
-/

namespace Millipede.X64

open Millipede.Backend
open Millipede.Core

/-! ## PE linked executables and runtime placement -/

/-- The Windows `LinkTarget`, built from `windowsTarget` with `X64.windowsToolchain.bounds`. -/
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
      ∃ entry, cEntryAt env.1 addr = some entry ∧ CEntry.ofSig addr sym sig = .ok entry }

@[expose]
public def transferAsm (tf : String) : AsmOut :=
  {
    bytes :=
      [85, 72, 137, 229, 83, 65, 84, 72, 131, 236, 48, 72, 137, 243, 73, 137, 212, 72, 199, 193,
        246, 255, 255, 255, 72, 41, 249, 232, 0, 0, 0, 0, 72, 137, 193, 72, 137, 218, 77, 137, 224,
        76, 141, 76, 36, 40, 184, 0, 0, 0, 0, 72, 137, 68, 36, 32, 232, 0, 0, 0, 0, 139, 68, 36, 40,
        185, 0, 0, 0, 0, 72, 137, 12, 36, 72, 137, 76, 36, 8, 72, 137, 76, 36, 16, 72, 137, 76, 36,
        24, 72, 131, 196, 48, 65, 92, 91, 93, 195],
    relocs :=
      [{ offset := 28, symbol := "GetStdHandle", kind := .pc32, addend := -4 },
        { offset := 57, symbol := tf, kind := .pc32, addend := -4 }],
    labels := [],
    offsets :=
      [0, 1, 4, 5, 7, 11, 14, 17, 24, 27, 32, 35, 38, 41, 46, 51, 56, 61, 65, 70, 74, 79, 84, 89,
        93, 95, 96, 97, 98] }

@[expose]
public def exitAsm : AsmOut :=
  { bytes := [85, 72, 137, 229, 72, 131, 236, 32, 72, 137, 249, 232, 0, 0, 0, 0, 235, 254],
    relocs := [{ offset := 12, symbol := "ExitProcess", kind := .pc32, addend := -4 }],
    labels := [{ label := 0, offset := 16 }], offsets := [0, 1, 4, 8, 11, 16, 16, 18] }

@[expose]
public def emitList (labels : List LabelOffset) :
    List (AsmItem × Nat) → Except String (List UInt8 × List AsmReloc)
  | [] => .ok ([], [])
  | (item, offset) :: rest => do
    let emitted ← emitItem labels item offset
    let (bs, rs) ← emitList labels rest
    return (emitted.bytes ++ bs, emitted.relocs ++ rs)

private theorem assembleLoop_eq (labels : List LabelOffset) :
    ∀ (pairs : List (AsmItem × Nat)) (bs : Array UInt8) (rs : Array AsmReloc) (bsOut : List UInt8)
      (rsOut : List AsmReloc),
      emitList labels pairs = .ok (bsOut, rsOut) →
        ∃ b r,
          (forIn pairs (bs, rs) fun x s =>
                  @Except.map.match_1 String Emitted
                    (fun _ => Except String (ForInStep (Array UInt8 × Array AsmReloc)))
                    (emitItem labels x.fst x.snd) (fun err => Except.error err)
                    (fun v =>
                      Except.ok
                        (ForInStep.yield (s.fst ++ v.bytes.toArray, s.snd ++ v.relocs.toArray))) :
                Except String (Array UInt8 × Array AsmReloc)) =
              .ok (b, r) ∧
            b.toList = bs.toList ++ bsOut ∧ r.toList = rs.toList ++ rsOut
  | [], bs, rs, bsOut, rsOut, h => by
    simp only [emitList, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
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
        simp only [hl, Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        obtain ⟨b, r, hfor, hb, hr⟩ :=
          assembleLoop_eq labels rest (bs ++ em.bytes.toArray) (rs ++ em.relocs.toArray) p.1 p.2 hl
        exact
          ⟨b, r, by
            simp only [List.forIn_cons, he]; exact hfor, by simp [hb, List.append_assoc], by
            simp [hr, List.append_assoc]⟩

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

private theorem assemble_eq_of_fast {instrs : List Instr} {out : AsmOut}
    (h : checkAssembleFast instrs out = true) : assemble instrs = .ok out := by
  unfold checkAssembleFast at h
  cases hm : instrs.mapM AsmItem.ofInstr with
  | error _ => simp [hm] at h
  | ok items0 =>
    simp only [hm, Bool.and_eq_true] at h; rcases h with ⟨hdist, hrest⟩
    cases he :
      emitList
        (labelOffsets
          (growJumps
            ((items0.filter fun
                  | .jump .. => true
                  | _ => false).length +
              1)
            items0))
        ((growJumps
              ((items0.filter fun
                    | .jump .. => true
                    | _ => false).length +
                1)
              items0).zip
          (itemOffsets
            (growJumps
              ((items0.filter fun
                    | .jump .. => true
                    | _ => false).length +
                1)
              items0)
            0)) with
    | error _ => simp [he] at hrest
    | ok p =>
      simp only [he, Bool.and_eq_true, decide_eq_true_eq] at hrest
      obtain ⟨⟨h1, h2, h3, h4⟩, hholds⟩ := hrest
      obtain ⟨b, r, hfor, hb, hr⟩ := assembleLoop_eq _ _ #[] #[] p.1 p.2 he
      have hb' : b.toList = p.1 := by simpa using hb
      have hr' : r.toList = p.2 := by simpa using hr
      have hsz : b.size = p.1.length := by rw [← Array.length_toList, hb']
      have hun : assembleUnchecked instrs = .ok out := by
        unfold assembleUnchecked
        simp only [bind, Except.bind, pure, Except.pure, hm]
        rw [List.filter_congr (q := fun
            | .jump .. => true
            | _ => false) (fun x _ => by cases x <;> rfl)]
        simp only [hdist, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [hfor]; dsimp only; cases out; simp only [Except.ok.injEq, AsmOut.mk.injEq]
        exact
          ⟨hb'.trans h1, hr'.trans h2, h3, by
            rw [hsz, h1]; exact h4⟩
      unfold assemble; rw [hun]; dsimp only; rw [hholds]; rfl

public theorem assemble_transfer_eq (tf : String) (htf : tf = "ReadFile" ∨ tf = "WriteFile") :
    assemble (transferInstrs tf) = .ok (transferAsm tf) := by
  rcases htf with rfl | rfl <;> exact assemble_eq_of_fast (by decide)

public theorem assemble_exit_eq : assemble exitInstrs = .ok exitAsm :=
  assemble_eq_of_fast (by decide)

public theorem runtimeObject_ok : ∃ rtObj, runtimeObject = .ok rtObj := by
  have hplace :
    (Backend.placeObject textLayout
          [("__mp_read", transferAsm "ReadFile"), ("__mp_write", transferAsm "WriteFile"),
            ("__mp_exit", exitAsm)]
          (Pe.kernel32Imports.map (·.symbol))).isOk =
      true := by
    decide
  cases hp :
    Backend.placeObject textLayout
      [("__mp_read", transferAsm "ReadFile"), ("__mp_write", transferAsm "WriteFile"),
        ("__mp_exit", exitAsm)]
      (Pe.kernel32Imports.map (·.symbol)) with
  | error e =>
    rw [hp] at hplace; cases hplace
  | ok obj =>
    refine ⟨obj, ?_⟩
    unfold runtimeObject runtimeFns
    dsimp only [bind, Except.bind, pure, Except.pure]
    rw [List.mapM_cons]; dsimp only; rw [assemble_transfer_eq "ReadFile" (.inl rfl)]; dsimp only
    rw [List.mapM_cons]; dsimp only; rw [assemble_transfer_eq "WriteFile" (.inr rfl)]; dsimp only
    rw [List.mapM_cons]; dsimp only; rw [assemble_exit_eq]; dsimp only; rw [List.mapM_nil]
    exact hp

/-- Proof-only evidence relating a PE `ObjectFormat.pe runtimePrelude` link and `Pe.load`
to the underlying `Link.LoadedLink`. -/
public structure PeLoadedLink (objects : List Obj.Object) (opts : Linker.LinkOptions)
    (image : Obj.Image) (config : Loader.LoadConfig) (loaded : Loader.Loaded) where
  thunk : Linker.Thunk
  rtObj : Obj.Object
  baseImage : Obj.Image
  resolution : Linker.Resolution
  runs : List Linker.KindRun
  code : Nat
  slots : Nat
  link : Link.LoadedLink
  rtObjOk : runtimeObject = .ok rtObj
  resolutionEq : link.resolution = resolution
  optsEq : link.opts = Pe.linkOptions [rtObj] opts
  codeSeg : Obj.Segment
  dataSeg : Obj.Segment
  restSegs : List Obj.Segment
  codeKind : codeSeg.kind = .text
  dataKind : dataSeg.kind = .data
  objectsEq :
    link.objects = Linker.importObject .x86_64 thunk Pe.kernel32Imports :: rtObj :: objects
  imageEq : link.image = baseImage
  configEq : link.config = config
  linkedImports :
    Linker.LinkedImports objects (Pe.linkOptions [rtObj] opts) image thunk baseImage resolution runs
      code slots
  loadedIs : loaded = Loader.Loaded.ofImage config image
  stackPlaced : Loader.StackPlaced 8 config loaded
  imageFits : Pe.ImageFits image codeSeg dataSeg
  segmentsEq : image.segments = codeSeg :: restSegs
  mappingsEq : loaded.mappings = link.loaded.mappings
  execRegionsEq : loaded.executableRegions = link.loaded.executableRegions
  memRegionsEq : loaded.memory.regions = link.loaded.memory.regions
  entryEq : loaded.entry = link.bias + baseImage.entry
  spEq : loaded.stackPointer = config.stackTop
  thunkLen : thunk.bytes.length = 8
  codeEqVaddr : code = codeSeg.vaddr
  stdHandlesOk : loaded.stdHandles.length = 3 ∧ loaded.stdHandles.Nodup

/-- Construct `PeLoadedLink` from `ObjectFormat.pe` linking and loading. -/
public theorem peLoadedLink_of {objects : List Obj.Object} {opts : Linker.LinkOptions}
    {image : Obj.Image} {config : Loader.LoadConfig} {loaded : Loader.Loaded}
    (hlink : (ObjectFormat.pe runtimePrelude).link objects opts = .ok image)
    (hload :
      (ObjectFormat.pe runtimePrelude).load config
          ((ObjectFormat.pe runtimePrelude).writeExecutable image) =
        .ok loaded) :
    Nonempty (PeLoadedLink objects opts image config loaded) := by
  obtain ⟨rtObj, hrtObj⟩ := runtimeObject_ok
  have hpreEq : runtimePrelude = [rtObj] := by
    dsimp [runtimePrelude]; rw [hrtObj]
  simp only [ObjectFormat.pe, bind, Except.bind, Pure.pure, Except.pure, hpreEq] at hlink hload
  split at hlink; · cases hlink
  rename_i imgRes hlinkImp; split at hlink; · cases hlink
  cases hlink; rename_i hfitsNeg
  have hfits : Pe.imageFits image = true := by simpa using hfitsNeg
  rcases Linker.linkImports_ok hlinkImp with ⟨hnoImp, -⟩ |
    ⟨_, thunk, baseImage, resolution, runs, code, slots, hli⟩
  · simp [Pe.linkOptions, Pe.kernel32Imports] at hnoImp
  obtain ⟨codeSeg, dataSeg, himgFits⟩ := Pe.imageFits_fits hfits
  obtain ⟨restSegs, hsegs⟩ := himgFits.first
  have hcodeKind : codeSeg.kind = .text := by
    simp only [Pe.imageFits, hsegs, Bool.and_eq_true, beq_iff_eq] at hfits
    exact hfits.1.1.1.1.1.1.1.2
  have hdataKind : dataSeg.kind = .data := by simpa using List.find?_some himgFits.found
  have hloaded := Pe.load_executableBytes hfits loaded hload
  obtain ⟨hdisj, hsized⟩ := Pe.load_mappings hload
  have hbiasAligned := Pe.load_bias_aligned hload
  have hthunk : thunk = { bytes := [255, 37, 0, 0, 0, 0, 204, 204], field := 2, addend := -4 } := by
    have := hli.thunkIs; simp [Pe.linkOptions, Linker.thunkOf] at this; exact this.symm
  have himpLen : image.imports.length = 4 := by
    rw [hli.importsLength]; rfl
  have hcodeEq : code = codeSeg.vaddr := by
    have h0 :=
      (hli.importEach 0 (by omega)
          (by
            rw [← hli.importsLength]; exact himpLen ▸ by omega)).2.2.1
    have h1 :=
      (himgFits.imports 0
          (by
            rw [himpLen]; decide)).1;
    omega
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hbaseNoImp⟩ := Linker.link_ok ⟨_, _, _, hli.baseOk⟩
  let baseObjs := Linker.importObject .x86_64 thunk Pe.kernel32Imports :: rtObj :: objects
  have hobjs :
    Linker.importObject (Pe.linkOptions [rtObj] opts).machine thunk
            (Pe.linkOptions [rtObj] opts).imports ::
          (Pe.linkOptions [rtObj] opts).prelude ++
        objects =
      baseObjs := by
    simp [baseObjs, Pe.linkOptions]
  let baseLoaded := Loader.Loaded.ofImage config baseImage
  have himpFalse : image.imports.isEmpty = false := by
    have := himgFits.some; cases h : image.imports <;> simp_all
  have hbaseEmpty : baseImage.imports.isEmpty = true := by
    rw [hbaseNoImp]; rfl
  have hloadedEq :
    loaded.mappings = baseLoaded.mappings ∧
      loaded.executableRegions = baseLoaded.executableRegions ∧
      loaded.memory.regions = baseLoaded.memory.regions := by
    rw [hloaded]; dsimp only [baseLoaded, Loader.Loaded.ofImage]
    rw [hli.segments, hli.entry, hli.positionIndependent, hbaseEmpty, himpFalse]
    simp only [ite_eq_right Bool.false_ne_true, Loader.Loaded.ofSegments]; exact ⟨rfl, rfl, rfl⟩
  let hbaseLink : Link.LoadedLink :=
    { objects := baseObjs, opts := Pe.linkOptions [rtObj] opts, image := baseImage,
      resolution := resolution, config := config, loaded := baseLoaded,
      linked := hobjs ▸ hli.baseOk,
      resolved := by
        have h := hli.resolved; rw [hli.runsIs] at h; simpa [hobjs] using h,
      state := by simp [baseLoaded, Loader.Loaded.ofImage, hbaseEmpty],
      disjoint := hloadedEq.1 ▸ hdisj, sized := fun mp hmp => hsized mp (hloadedEq.1 ▸ hmp),
      biasAligned := fun _ => by
        have h1 := hbiasAligned.1; change config.loadBias % 4096 = 0; omega }
  have hbiasEq : (if image.positionIndependent then config.loadBias else 0) = hbaseLink.bias := by
    unfold Link.LoadedLink.bias; dsimp only [hbaseLink]; rw [hli.positionIndependent]
  exact
    ⟨⟨thunk, rtObj, baseImage, resolution, runs, code, slots, hbaseLink, hrtObj, rfl, rfl, codeSeg,
        dataSeg, restSegs, hcodeKind, hdataKind, rfl, rfl, rfl, hli, hloaded,
        Pe.load_stackPlaced hload, himgFits, hsegs, hloadedEq.1, hloadedEq.2.1, hloadedEq.2.2, by
        rw [hloaded]; simp [Loader.Loaded.ofImage, himpFalse, hli.entry, hbiasEq]; rfl, by
        rw [hloaded]; simp [Loader.Loaded.ofImage, Loader.Loaded.ofSegments, himpFalse], by
        subst hthunk; decide, hcodeEq, Pe.load_stdHandles hload⟩⟩

namespace PeLoadedLink

variable {objects : List Obj.Object} {opts : Linker.LinkOptions} {image : Obj.Image}
  {config : Loader.LoadConfig} {loaded : Loader.Loaded}
  (m : PeLoadedLink objects opts image config loaded)

/-- All code pieces above the 4 kernel32 thunks (`m.link.bias + m.code + 32`). -/
@[expose]
public def userCode : List CodePiece :=
  m.link.textCode.filter fun p => decide (m.link.bias + m.code + 32 ≤ p.base)

private theorem imports_four (m : PeLoadedLink objects opts image config loaded) :
    image.imports.length = 4 ∧ image.imports.isEmpty = false := by
  have hlen : image.imports.length = 4 := by
    rw [m.linkedImports.importsLength]; rfl
  exact ⟨hlen, by cases h : image.imports <;> simp_all⟩

private theorem regionsOverlap_symm (a b : Region) :
    Loader.regionsOverlap a b = Loader.regionsOverlap b a := by
  simp only [Loader.regionsOverlap]
  by_cases ha : a.size = 0 <;> by_cases hb : b.size = 0 <;> simp [ha, hb] <;>
    by_cases h1 : a.base < b.base + b.size <;>
    by_cases h2 : b.base < a.base + a.size <;>
    simp [h1, h2]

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
    · rw [regionsOverlap_symm]
      exact disjointRegions_getElem hOrig hj hi hne.symm

private theorem impList_eq (m : PeLoadedLink objects opts image config loaded) :
    loaded.imports =
      image.imports.map fun imp => { symbol := imp.symbol, entry := m.link.bias + imp.thunk } := by
  have hpi : (if image.positionIndependent then config.loadBias else 0) = m.link.bias := by
    unfold Link.LoadedLink.bias
    rw [m.imageEq, m.configEq, ← m.linkedImports.positionIndependent]
  simpa [Loader.Loaded.ofImage, m.imports_four.2, hpi] using
    congrArg Loader.Loaded.imports m.loadedIs

private theorem mem_placeRun_ref :
    ∀ {pos : Nat} {refs : List Linker.SectionRef} {placed : Linker.Placed},
      placed ∈ Linker.placeRun pos refs → placed.ref ∈ refs
  | _, [], _, h => by cases h
  | _, r :: rs, p, h => by
    rcases List.mem_cons.mp h with rfl | h'
    · exact .head _
    · exact .tail _ (mem_placeRun_ref h')

private theorem mem_zipIdx_ge {α : Type} :
    ∀ {l : List α} {k : Nat} {x : α} {i : Nat}, (x, i) ∈ l.zipIdx k → k ≤ i
  | [], _, _, _, h => by cases h
  | _ :: _, _, _, _, h => by
    rcases List.mem_cons.mp h with h1 | h2
    · cases h1; omega
    · have := mem_zipIdx_ge h2; omega

private theorem mem_sectionRefs_zero {obj0 : Obj.Object} {rest : List Obj.Object}
    {ref : Linker.SectionRef} (hmem : ref ∈ Linker.sectionRefs (obj0 :: rest))
    (h0 : ref.object = 0) : obj0.sections[ref.index]? = some ref.sec := by
  simp only [Linker.sectionRefs, List.zipIdx_cons, List.flatMap_cons, List.mem_append, List.mem_map,
    List.mem_flatMap] at hmem
  rcases hmem with ⟨⟨s, i⟩, hsi, rfl⟩ | ⟨⟨o, oi⟩, ho, ⟨s, i⟩, _, rfl⟩
  · exact List.mem_zipIdx_iff_getElem?.mp hsi
  · have := mem_zipIdx_ge ho
    dsimp only at h0
    omega

private theorem importSec_in_seg (m : PeLoadedLink objects opts image config loaded)
    {secIdx addr : Nat} (hsec : Linker.sectionAddress m.runs 0 secIdx = some addr)
    (hidx : secIdx = 0 ∨ secIdx = 1) :
    ∃ seg ∈ m.link.image.segments,
      seg.kind = (if secIdx = 0 then .text else .data) ∧
        seg.vaddr ≤ addr ∧ addr + 32 ≤ seg.vaddr + seg.bytes.length := by
  simp only [Linker.sectionAddress, Option.map_eq_some_iff] at hsec
  obtain ⟨placed, hfind, haddr⟩ := hsec
  have hmem := List.mem_of_find?_eq_some hfind
  have hpred := List.find?_some hfind
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
  obtain ⟨run, hrunMem, hplacedMem⟩ := List.mem_flatMap.mp hmem
  rw [m.linkedImports.runsIs] at hrunMem
  have hrunPlaced := Linker.layoutRuns_placed run hrunMem
  have hplacedMem' := hrunPlaced ▸ hplacedMem
  have hrefMem := (List.mem_filter.mp (mem_placeRun_ref hplacedMem')).1
  have hsecAt := mem_sectionRefs_zero hrefMem hpred.1
  rw [hpred.2] at hsecAt
  have hkindPlaced : placed.ref.sec.kind = run.kind :=
    of_decide_eq_true (List.mem_filter.mp (mem_placeRun_ref hplacedMem')).2
  have hsecEq :
    placed.ref.sec.kind = (if secIdx = 0 then .text else .data) ∧
      placed.ref.sec.bytes.length = 32 := by
    rcases hidx with rfl | rfl <;>
      simp only [Linker.importObject, Pe.linkOptions, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.some.injEq] at hsecAt <;>
      rw [← hsecAt] <;>
      simp [m.thunkLen, Bytes.zeros, show Pe.kernel32Imports.length = 4 from rfl]
  obtain ⟨_, -, seg, hsegMem, hkind, hle, bytes, hlinked, hhi, -⟩ :=
    Linker.link_section ⟨_, _, _, m.linkedImports.baseOk⟩ hrunMem
      (by
        rw [← hkindPlaced, hsecEq.1]; rcases hidx with rfl | rfl <;> simp)
      hplacedMem
  obtain ⟨fixes, hfixes, rfl⟩ := Linker.linkedSection_ok hlinked.linked
  have hbl : (Linker.patchAll placed.ref.sec.bytes fixes).length = placed.ref.sec.bytes.length :=
    Linker.patchAll_length (Linker.sectionFixes_fit hlinked.fits hfixes)
  exact
    ⟨seg, m.imageEq ▸ m.linkedImports.segments ▸ hsegMem, by rw [hkind, ← hkindPlaced, hsecEq.1],
      haddr ▸ hle, by
      rw [hbl, hsecEq.2] at hhi; rw [← haddr]; exact hhi⟩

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
          rw [← m.linkedImports.importsLength]; omega)
    simp only [m.impList_eq, List.getElem_map, hie.2.1, hie.2.2.1, m.thunkLen]
    exact ⟨rfl, by omega, by omega, by omega⟩
  · obtain ⟨seg, hseg, -, hlo, hhi⟩ := m.importSec_in_seg m.linkedImports.codeAt (.inl rfl)
    have hmap := (m.link.segment_mapped hseg).2; omega

/-- Finding a loaded PE import by its 64-bit entry address uniquely returns `imp`. -/
public theorem find_import (m : PeLoadedLink objects opts image config loaded)
    {imp : Loader.LoadedImport} (hmem : imp ∈ loaded.imports) :
    loaded.imports.find? (fun x => BitVec.ofNat 64 x.entry == BitVec.ofNat 64 imp.entry) =
      some imp := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
  obtain ⟨_, hbounds, _⟩ := m.imports_bounds
  rw [List.find?_eq_some_iff_getElem]
  refine ⟨by simp, i, hi, rfl, fun j hj => ?_⟩
  have := hbounds i (by omega) hi
  have := hbounds j (by omega) (by omega)
  simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
  intro heq
  have := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : loaded.imports[i].entry < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : loaded.imports[j].entry < 2 ^ 64)] at this
  omega

/-- Text bytes in `loaded.memory` agree with `m.link.loaded.memory` (import slots live in
  `.data`). -/
private theorem text_bytes_eq {seg : Obj.Segment} (hseg : seg ∈ m.link.image.segments)
    (hk : seg.kind = .text) {addr : Nat} (hlo : m.link.bias + seg.vaddr ≤ addr)
    (hhi : addr < m.link.bias + seg.vaddr + seg.bytes.length) :
    loaded.memory.bytes addr = m.link.loaded.memory.bytes addr := by
  obtain ⟨dataSeg', hdataMem, hdataKind, hslotLo, hslotHi⟩ :=
    m.importSec_in_seg m.linkedImports.slotsAt (.inr rfl)
  change dataSeg'.kind = .data at hdataKind
  obtain ⟨i, hi, hsegEq⟩ := List.mem_iff_getElem.mp hseg
  obtain ⟨j, hj, hdataEq⟩ := List.mem_iff_getElem.mp hdataMem
  have hne : i ≠ j := fun h => by
    subst h; have heq := hsegEq.symm.trans hdataEq; rw [heq, hdataKind] at hk; cases hk
  have hdisj := m.link.disjoint; rw [m.link.loaded_eq] at hdisj
  have hnoOv :=
    disjointRegions_getElem hdisj (i := i) (j := j)
      (by
        simp [Loader.Loaded.ofSegments]; omega)
      (by
        simp [Loader.Loaded.ofSegments]; omega)
      hne
  simp only [Loader.Loaded.ofSegments, List.map_append, List.map_map] at hnoOv
  rw [List.getElem_append_left
      (by
        simp; omega),
    List.getElem_append_left
      (by
        simp; omega),
    List.getElem_map, List.getElem_map, Function.comp_apply, Function.comp_apply, hsegEq,
    hdataEq] at hnoOv
  have hsegSz := (m.link.segment_mapped hseg).2.1
  have hdataSz := (m.link.segment_mapped hdataMem).2.1
  have ⟨himpLen, himpFalse⟩ := m.imports_four
  have hnotSlot : (image.imports.any fun imp => Loader.inSlot m.link.bias imp addr) = false := by
    rw [Bool.eq_false_iff]; intro hany
    obtain ⟨_, himp, hin⟩ := List.any_eq_true.mp hany
    obtain ⟨k, hk4, rfl⟩ := List.mem_iff_getElem.mp himp
    have hslot :=
      (m.linkedImports.importEach k (by omega)
          (by
            rw [← m.linkedImports.importsLength]; exact hk4)).2.2.2.1
    simp only [Loader.inSlot, Bool.and_eq_true, decide_eq_true_eq, hslot] at hin
    have hov :
      Loader.regionsOverlap (Loader.imageMapping m.link.bias seg).region
          (Loader.imageMapping m.link.bias dataSeg').region =
        true := by
      unfold Loader.regionsOverlap Loader.imageMapping
      simp only [Bool.and_eq_true, decide_eq_true_eq];
      exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
    simp [hov] at hnoOv
  have hpi : (if image.positionIndependent then config.loadBias else 0) = m.link.bias := by
    unfold Link.LoadedLink.bias
    rw [m.imageEq, m.configEq, ← m.linkedImports.positionIndependent]
  rw [congrFun (congrArg (fun x => x.memory.bytes) m.loadedIs) addr, m.link.loaded_eq]
  simp only [Loader.Loaded.ofImage, himpFalse, Bool.false_eq_true, ↓reduceIte, hpi,
    Loader.slotBytes, hnotSlot, Loader.Loaded.ofSegments, m.imageEq, m.configEq,
    ← m.linkedImports.segments]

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
  obtain ⟨seg, ⟨hseg, hk⟩, low, hlow, count, hcount, rfl⟩ := htc
  have hlen : (List.take count (List.drop low seg.bytes)).length = count := by
    simp; omega
  obtain ⟨hb, hf, hr, hnw⟩ := hpBase
  dsimp only at hb hf hr hnw
  rw [hlen] at hb hf hr
  have hread :
    loaded.memory.readBytes (m.link.bias + seg.vaddr + low) count =
      m.link.loaded.memory.readBytes (m.link.bias + seg.vaddr + low) count :=
    List.map_congr_left fun i hi =>
      m.text_bytes_eq hseg hk (by omega)
        (by
          have := List.mem_range.mp hi; omega)
  have hfree : windowsImportFree loaded.imports (m.link.bias + seg.vaddr + low) count = true := by
    rw [windowsImportFree, List.all_eq_true]
    intro imp himp
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp himp
    obtain ⟨_, hbounds, hlt47⟩ := m.imports_bounds
    have hb := hbounds idx (by omega) hidx
    dsimp only at habove; simp [Backend.inRange]; omega
  refine
    ⟨by
      dsimp only; rw [hlen, hread]; exact hb, ?_, fun i hi => by
      dsimp only at hi ⊢; simp only [Memory.writable, m.memRegionsEq]; exact hr i (hlen ▸ hi), hnw⟩
  dsimp only; rw [hlen]
  change
    X64.executable env (m.link.bias + seg.vaddr + low) count &&
      windowsImportFree loaded.imports (m.link.bias + seg.vaddr + low) count = true
  rw [Bool.and_eq_true, hfree]
  exact ⟨by simpa [X64.link, X64.target] using hf, rfl⟩

/-- Every piece of `m.userCode` has `base < 2 ^ 64`. -/
public theorem userCode_lt_2p64 {piece : CodePiece} (hmem : piece ∈ m.userCode) :
    piece.base < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.le_add_right _ _)
    (m.userCode_in (X64.link_facts.loadEnv_executable default loaded) piece hmem).noWrap

/-- Every piece of `m.userCode` lies strictly below `2 ^ 64`. -/
public theorem fn_placed_user {position : Nat} {obj : Obj.Object} {fn : PlacedFn}
    (hobj : objects[position]? = some obj) (hfn : FnPlaced X64.link.textLayout obj fn)
    (hrelocs :
      ∀ r : AsmReloc,
        r ∈ fn.asm.relocs →
          r.kind.isAbsolute = false ∧ r.offset + Linker.fieldWidth r.kind ≤ fn.asm.bytes.length) :
    ∃ addr bytes,
      m.link.symbolAddr fn.name = some addr ∧
        windowsTarget.codeAlign ∣ addr ∧
        m.link.bias + m.code + 32 ≤ addr ∧
        (∀ imp ∈ loaded.imports, imp.entry < addr) ∧
        (∀ placement : Placement,
          placement.codeBase = addr →
            placement.symbolAddr = m.link.symbolAddr →
            Backend.patchedBytes placement fn.asm = some bytes) ∧
        { base := addr, bytes := bytes } ∈ m.userCode := by
  obtain ⟨addr, bytes, hfat⟩ :=
    m.link.fn_placed (layout := X64.link.textLayout)
      (by
        rw [m.objectsEq]; exact hobj : m.link.objects[position + 2]? = some obj)
      hfn hrelocs (by decide) (by decide)
  obtain ⟨secBytes, hsecs, _, _⟩ := hfn.text
  obtain ⟨symIdx, hsymIdx, hsymEq⟩ := List.mem_iff_getElem.mp hfn.symbol
  have hsymAbove :=
    m.linkedImports.textSymbolAbove
      (by simpa [List.getElem?_cons_succ] using hobj :
        (m.rtObj :: objects)[position + 1]? = some obj)
      (List.getElem?_eq_some_iff.mpr ⟨hsymIdx, hsymEq⟩) rfl
      (by
        rw [hsecs]; rfl :
        obj.sections[0]? = some ⟨".text", .text, X64.link.textLayout.fnAlign, secBytes⟩)
      rfl
  rw [← m.resolutionEq] at hsymAbove; obtain ⟨ex, hexFind, hexAddr⟩ := hsymAbove.2 rfl
  have hexAddrSym : m.link.symbolAddr fn.name = some (m.link.bias + ex.addr) := by
    simp [Link.LoadedLink.symbolAddr, hexFind]
  have hfatSym := hfat.symbol; rw [hexAddrSym] at hfatSym; cases hfatSym
  have habove : m.link.bias + m.code + 32 ≤ m.link.bias + ex.addr := by
    have h1 := hsymAbove.1
    rw [← hexAddr, m.thunkLen,
      show (Pe.linkOptions [m.rtObj] opts).imports.length = 4 from rfl] at h1
    omega
  refine
    ⟨m.link.bias + ex.addr, bytes, hexAddrSym, Nat.dvd_trans (by decide : 1 ∣ 16) hfat.aligned,
      habove, fun imp himp => ?_, hfat.patched, by
      simp only [userCode, List.mem_filter, decide_eq_true_eq]; exact ⟨hfat.piece, habove⟩⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp himp; obtain ⟨_, hbounds, _⟩ := m.imports_bounds
  have := (hbounds i (by omega) hi).2.2.2; omega

/-- Each loaded PE import symbol resolves to `imp.entry` in `m.link.symbolAddr`. -/
public theorem import_symbolAddr {imp : Loader.LoadedImport} (hmem : imp ∈ loaded.imports) :
    m.link.symbolAddr imp.symbol = some imp.entry := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
  have hmemEq := congrArg (·[i]?) m.impList_eq
  have hiImp : i < image.imports.length := by
    have := m.imports_four.1; have := m.imports_bounds.1; omega
  obtain ⟨ex, hexFind, hexAddr, _⟩ :=
    (m.linkedImports.importEach i hiImp
        (by
          rw [← m.linkedImports.importsLength]; omega)).2.2.2.2.2
  simp only [List.getElem?_eq_some_iff.mpr ⟨hi, rfl⟩, List.getElem?_map,
    List.getElem?_eq_some_iff.mpr ⟨hiImp, rfl⟩, Option.map_some, Option.some.injEq] at hmemEq
  rw [hmemEq]; simp only [Link.LoadedLink.symbolAddr, m.resolutionEq, hexFind, Option.map_some]
  exact congrArg (m.link.bias + ·) hexAddr |> congrArg some

/-- The entry symbol `opts.entry` resolves to `loaded.entry` in `m.link.symbolAddr`. -/
public theorem entry_symbolAddr : m.link.symbolAddr opts.entry = some loaded.entry := by
  obtain ⟨_, res, hresOk, _, -, ex, hexFind, -, hexEntry, -, _⟩ :=
    Linker.link_ok ⟨_, _, _, m.linkedImports.baseOk⟩
  have hres1 := m.link.resolved; rw [m.objectsEq, m.optsEq] at hres1
  have hresEq :
    Linker.resolve
        (Linker.imageLayout
          (Linker.importObject .x86_64 m.thunk Pe.kernel32Imports :: m.rtObj :: objects)
          (Pe.linkOptions [m.rtObj] opts))
        0 (Pe.linkOptions [m.rtObj] opts).cExports
        (Linker.importObject .x86_64 m.thunk Pe.kernel32Imports :: m.rtObj :: objects) =
      Linker.resolve
        (Linker.imageLayout
          (Linker.importObject (Pe.linkOptions [m.rtObj] opts).machine m.thunk
                (Pe.linkOptions [m.rtObj] opts).imports ::
              (Pe.linkOptions [m.rtObj] opts).prelude ++
            objects)
          (Pe.linkOptions [m.rtObj] opts))
        0 (Pe.linkOptions [m.rtObj] opts).cExports
        (Linker.importObject (Pe.linkOptions [m.rtObj] opts).machine m.thunk
              (Pe.linkOptions [m.rtObj] opts).imports ::
            (Pe.linkOptions [m.rtObj] opts).prelude ++
          objects) := by
    have hm : (Pe.linkOptions [m.rtObj] opts).machine = .x86_64 := rfl
    have hi : (Pe.linkOptions [m.rtObj] opts).imports = Pe.kernel32Imports := rfl
    have hp : (Pe.linkOptions [m.rtObj] opts).prelude = [m.rtObj] := rfl
    rw [hm, hi, hp]; rfl
  rw [hresEq, hresOk] at hres1; cases hres1; dsimp only at hexFind hexEntry
  rw [show (Pe.linkOptions [m.rtObj] opts).entry = opts.entry from rfl] at hexFind; rw [m.entryEq]
  simp [Link.LoadedLink.symbolAddr, hexFind, hexEntry]

/-- Under a PE link, `Build.cAddress` equals `m.link.symbolAddr`. -/
public theorem symbolAddr_eq_cAddress {built : Link.Build} (hobjs : built.objects = objects)
    (hopts : opts = { entry := "_start", cSymbols := built.cSymbols }) (himg : built.image = image)
    (sym : String) :
    Link.Build.cAddress windowsToolchain built config sym = m.link.symbolAddr sym := by
  unfold Link.Build.cAddress
  have hopts' : { entry := windowsToolchain.entrySymbol, cSymbols := built.cSymbols } = opts := by
    rw [hopts]; rfl
  have hpre : runtimePrelude = [m.rtObj] := by
    unfold runtimePrelude; rw [m.rtObjOk]
  have hresIn :
    (windowsToolchain.objectFormat.resolveInputs built.objects
        { entry := windowsToolchain.entrySymbol, cSymbols := built.cSymbols }) =
      (m.link.objects, m.link.opts) := by
    rw [hobjs, hopts']
    simp only [windowsToolchain, ObjectFormat.pe, Linker.linkImportInputs, hpre]
    have hth : Linker.thunkOf (Pe.linkOptions [m.rtObj] opts).machine = some m.thunk := by
      have := m.linkedImports.thunkIs; simpa [Pe.linkOptions] using this
    rw [show (Pe.linkOptions [m.rtObj] opts).imports.isEmpty = false from rfl, hth]
    simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some]
    rw [m.objectsEq, m.optsEq]; simp only [Pe.linkOptions]; rfl
  have hsym :
    Link.symbolAddress m.link.objects m.link.opts sym =
      Option.map (·.addr) (m.link.resolution.exports.find? fun ex => decide (ex.name = sym)) := by
    unfold Link.symbolAddress Link.symbolExports Link.exportAddress; rw [m.link.resolved]
    simp only [Except.toOption, bind, Option.map_some, Option.bind_some,
      show (fun (ex : Linker.Export) => ex.name == sym) = (fun ex => decide (ex.name = sym)) from
          funext fun ex => by
            rw [Bool.eq_iff_iff]; simp]
  have hbias :
    (if built.image.positionIndependent = true then config.loadBias else 0) = m.link.bias := by
    unfold Link.LoadedLink.bias
    rw [himg, m.imageEq, m.linkedImports.positionIndependent, m.configEq]
  rw [hresIn]; dsimp only; rw [hsym, hbias]; unfold Link.LoadedLink.symbolAddr
  cases m.link.resolution.exports.find? fun ex => decide (ex.name = sym) <;> simp [Nat.add_comm]

end PeLoadedLink

end Millipede.X64
