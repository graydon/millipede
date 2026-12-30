module

public import Millipede.Link.Placed
import Millipede.Object.ElfLoadProofs

/-!
# Shared `linkImports` to `LoadedImage` bridge

Targets that link dynamic import thunks via `Linker.linkImports`—including Mach-O (`arm64-macos`)
and PE (`x86_64-windows`)—share the same layout invariant: object 0 holds the `.text` thunk table
and `.data` import slot table, followed by any format prelude objects and the user objects.

`ImportLoadedLink.ofLinkImports` builds a format-agnostic `ImportLoadedLink` from a successful
`Linker.linkImports` call and loader mapping guarantees. Its methods (`userCode_in`, `fn_placed_in`,
`fn_placed_user`, `imports_bounds`, `find_import`, `import_symbolAddr`, `entry_symbolAddr`, and
`symbolAddr_eq_cAddress`) supply the shared `LoadedImage` obligations for both Mach-O and PE.
-/

namespace Millipede.Link

open Millipede.Obj Millipede.Linker Millipede.Loader
open Millipede.Backend (CodePiece FnPlaced PlacedFn Placement)

/-- No loaded dynamic import entry lies inside `[addr, addr + count)`. -/
@[expose]
public def importFree (imports : List LoadedImport) (addr count : Nat) : Bool :=
  imports.all fun imp => !Backend.inRange addr count (BitVec.ofNat 64 imp.entry).toNat

/-- Inputs identifying a linked and loaded executable produced via `Linker.linkImports`. This is
data. -/
public structure ImportLinkInput where
  /-- user object files passed to the object format's linker -/
  objects : List Obj.Object
  /-- original linker options passed to the object format -/
  opts : LinkOptions
  /-- expanded linker options passed to `Linker.linkImports` (including imports and prelude) -/
  formatOpts : LinkOptions
  /-- linked executable image -/
  image : Image
  /-- loader configuration -/
  config : LoadConfig
  /-- loaded process image -/
  loaded : Loaded

/-- Proof-only obligations needed by `ImportLoadedLink.ofLinkImports` to construct an
`ImportLoadedLink`. -/
public structure ImportLinkBuildReady (inp : ImportLinkInput) : Prop where
  /-- `Linker.linkImports` succeeded on `inp.objects` and `inp.formatOpts` -/
  linked : linkImports inp.objects inp.formatOpts = .ok inp.image
  /-- `inp.formatOpts.imports` is non-empty -/
  importsNonEmpty : inp.formatOpts.imports.isEmpty = false
  /-- `inp.formatOpts.entry` matches `inp.opts.entry` -/
  entryEq : inp.formatOpts.entry = inp.opts.entry
  /-- `inp.formatOpts.machine` is a 64-bit machine -/
  width64 : inp.formatOpts.machine.width = .w64
  /-- `inp.loaded` equals `Loaded.ofImage inp.config inp.image` -/
  loadedIs : inp.loaded = Loaded.ofImage inp.config inp.image
  /-- loaded mappings are pairwise disjoint -/
  disjoint : disjointRegions (inp.loaded.mappings.map Mapping.region) = true
  /-- every loaded mapping fits inside its region and ends at or below `2 ^ 47` -/
  sized :
    ∀ mp ∈ inp.loaded.mappings,
      mp.bytes.length ≤ mp.region.size ∧ mp.region.base + mp.region.size ≤ 2 ^ 47
  /-- the load bias of a position-independent image is 4 KiB aligned -/
  biasAligned : inp.image.positionIndependent = true → inp.config.loadBias % Elf.pageSize = 0

/-- Format-agnostic link and loader state for an executable linked via `Linker.linkImports` with a
non-empty dynamic import table. This is a mix: the first seven fields are data, and the rest are
proof-only evidence. -/
public structure ImportLoadedLink (inp : ImportLinkInput) where
  /-- machine import thunk template used by `Linker.linkImports` -/
  thunk : Thunk
  /-- underlying import-free base image linked before attaching import descriptors -/
  baseImage : Image
  /-- symbol resolution table produced by the base linker -/
  resolution : Resolution
  /-- section layout runs computed by the base linker -/
  runs : List KindRun
  /-- virtual base address of the import thunk table in `.text` -/
  code : Nat
  /-- virtual base address of the import slot table in `.data` -/
  slots : Nat
  /-- underlying `LoadedLink` for `baseImage` -/
  link : LoadedLink
  /-- `inp.formatOpts.imports` is non-empty -/
  importsNonEmpty : inp.formatOpts.imports.isEmpty = false
  /-- `inp.formatOpts.entry` matches `inp.opts.entry` -/
  entryEq : inp.formatOpts.entry = inp.opts.entry
  /-- `inp.formatOpts.machine` is 64-bit -/
  width64 : inp.formatOpts.machine.width = .w64
  /-- `link.resolution` equals `resolution` -/
  resolutionEq : link.resolution = resolution
  /-- `link.opts` equals `inp.formatOpts` -/
  optsEq : link.opts = inp.formatOpts
  /-- `link.objects` prepends the synthetic import object and `inp.formatOpts.prelude` -/
  objectsEq :
    link.objects =
      importObject inp.formatOpts.machine thunk inp.formatOpts.imports :: inp.formatOpts.prelude ++
        inp.objects
  /-- `link.image` equals `baseImage` -/
  imageEq : link.image = baseImage
  /-- `link.config` equals `inp.config` -/
  configEq : link.config = inp.config
  /-- `Linker.LinkedImports` evidence connecting `baseImage` and `inp.image` -/
  linkedImports :
    LinkedImports inp.objects inp.formatOpts inp.image thunk baseImage resolution runs code slots
  /-- `inp.loaded` equals `Loaded.ofImage inp.config inp.image` -/
  loadedIs : inp.loaded = Loaded.ofImage inp.config inp.image
  /-- executable regions of `inp.loaded` match those of `link.loaded` -/
  execRegionsEq : inp.loaded.executableRegions = link.loaded.executableRegions
  /-- memory regions of `inp.loaded` match those of `link.loaded` -/
  memRegionsEq : inp.loaded.memory.regions = link.loaded.memory.regions
  /-- loaded entry point equals `link.bias + baseImage.entry` -/
  entryEqLoaded : inp.loaded.entry = link.bias + baseImage.entry

/-- Constructs `ImportLoadedLink` from `ImportLinkBuildReady`. -/
public theorem ImportLoadedLink.ofLinkImports {inp : ImportLinkInput}
    (ready : ImportLinkBuildReady inp) : Nonempty (ImportLoadedLink inp) := by
  rcases linkImports_ok ready.linked with ⟨hnoImp, -⟩ | ⟨_, hRest⟩
  · have hne := ready.importsNonEmpty
    simp [hnoImp] at hne
  · obtain ⟨thunk, baseImage, hRest⟩ := hRest
    obtain ⟨resolution, runs, hRest⟩ := hRest
    obtain ⟨code, slots, hli⟩ := hRest
    obtain ⟨_, baseSpec⟩ := link_spec ⟨_, _, _, hli.baseOk⟩
    have himpFalse : inp.image.imports.isEmpty = false := by
      have hlen := hli.importsLength
      have hne := ready.importsNonEmpty
      cases h1 : inp.image.imports <;> cases h2 : inp.formatOpts.imports <;> simp_all
    have hbaseEmpty : baseImage.imports.isEmpty = true := by
      rw [baseSpec.noImports]
      rfl
    let baseLoaded := Loaded.ofImage inp.config baseImage
    have hreg :
      inp.loaded.mappings = baseLoaded.mappings ∧
        inp.loaded.executableRegions = baseLoaded.executableRegions ∧
        inp.loaded.memory.regions = baseLoaded.memory.regions := by
      dsimp only [baseLoaded]
      rw [ready.loadedIs]
      dsimp only [Loaded.ofImage]
      rw [hli.segments, hli.entry, hli.positionIndependent, hbaseEmpty, himpFalse]
      simp only [ite_eq_right Bool.false_ne_true, Loaded.ofSegments]
      exact ⟨rfl, rfl, rfl⟩
    let baseLink : LoadedLink :=
      { objects :=
          importObject inp.formatOpts.machine thunk inp.formatOpts.imports ::
              inp.formatOpts.prelude ++
            inp.objects
        opts := inp.formatOpts
        image := baseImage
        resolution := resolution
        config := inp.config
        loaded := baseLoaded
        linked := hli.baseOk
        resolved := by
          have h := hli.resolved
          rw [hli.runsIs] at h
          exact h
        state := by simp [baseLoaded, Loaded.ofImage, hbaseEmpty]
        disjoint := by simpa [hreg.1] using ready.disjoint
        sized := fun mp hmp => by
          have h := ready.sized mp (by simpa [hreg.1] using hmp)
          rw [ready.width64]
          exact h
        biasAligned := fun hpi => ready.biasAligned (by rwa [hli.positionIndependent]) }
    exact
      ⟨{ thunk, baseImage, resolution, runs, code, slots, link := baseLink,
         importsNonEmpty := ready.importsNonEmpty, entryEq := ready.entryEq,
         width64 := ready.width64, resolutionEq := rfl, optsEq := rfl, objectsEq := rfl,
         imageEq := rfl, configEq := rfl, linkedImports := hli, loadedIs := ready.loadedIs,
         execRegionsEq := hreg.2.1, memRegionsEq := hreg.2.2,
         entryEqLoaded := by
           rw [ready.loadedIs]
           simp [Loaded.ofImage, himpFalse, hli.entry, LoadedLink.bias, baseLink,
             hli.positionIndependent]
           rfl }⟩

namespace ImportLoadedLink

variable {inp : ImportLinkInput} (m : ImportLoadedLink inp)

/-- Total byte size of the `.text` import thunk block. -/
@[expose]
public def thunkAreaSize : Nat :=
  inp.formatOpts.imports.length * m.thunk.bytes.length

/-- All executable code pieces lying at or above the end of the dynamic import thunks. -/
@[expose]
public def userCode : List CodePiece :=
  m.link.textCode.filter fun p => decide (m.link.bias + m.code + m.thunkAreaSize ≤ p.base)

/-- The image load bias equals `m.link.bias`. -/
private theorem bias_eq :
    (if inp.image.positionIndependent then inp.config.loadBias else 0) = m.link.bias := by
  unfold LoadedLink.bias
  rw [m.imageEq, m.configEq, ← m.linkedImports.positionIndependent]

/-- `inp.image.imports` is non-empty. -/
private theorem image_imports_nonEmpty (m : ImportLoadedLink inp) :
    inp.image.imports.isEmpty = false := by
  have hlen := m.linkedImports.importsLength
  have hne := m.importsNonEmpty
  cases h1 : inp.image.imports <;> cases h2 : inp.formatOpts.imports <;> simp_all

/-- `inp.loaded.imports` maps each image import by shifting its thunk address by `m.link.bias`. -/
private theorem impList_eq :
    inp.loaded.imports =
      inp.image.imports.map fun imp =>
        { symbol := imp.symbol, entry := m.link.bias + imp.thunk } := by
  simpa [Loaded.ofImage, m.image_imports_nonEmpty, m.bias_eq] using
    congrArg Loaded.imports m.loadedIs

/-- Distinct entries of a `disjointRegions` list do not overlap. -/
private theorem disjointRegions_getElem :
    ∀ {rs : List Region},
      disjointRegions rs = true →
        ∀ {i j : Nat} (hi : i < rs.length) (hj : j < rs.length),
          i ≠ j → regionsOverlap rs[i] rs[j] = false
  | [], _, _, _, hi, _, _ => by simp at hi
  | r :: rs, h, i, j, hi, hj, hne => by
    have hOrig := h
    simp only [disjointRegions, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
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
    · have hsymm : ∀ a b : Region, regionsOverlap a b = regionsOverlap b a := by
        intro a b
        simp only [regionsOverlap]
        by_cases ha : a.size = 0 <;> by_cases hb : b.size = 0 <;> simp [ha, hb] <;>
          by_cases h1 : a.base < b.base + b.size <;>
          by_cases h2 : b.base < a.base + a.size <;>
          simp [h1, h2]
      rw [hsymm]
      exact disjointRegions_getElem hOrig hj hi hne.symm

/-- Every element of `placeRun pos refs` comes from `refs`. -/
private theorem mem_placeRun_ref :
    ∀ {pos : Nat} {refs : List SectionRef} {placed : Linker.Placed},
      placed ∈ placeRun pos refs → placed.ref ∈ refs
  | _, [], _, h => by cases h
  | _, _ :: _, _, h => by
    rcases List.mem_cons.mp h with rfl | h'
    · exact .head _
    · exact .tail _ (mem_placeRun_ref h')

/-- Any section reference with object index 0 in `sectionRefs (obj0 :: rest)` comes from
`obj0.sections`. -/
private theorem mem_sectionRefs_zero {obj0 : Obj.Object} {rest : List Obj.Object} {ref : SectionRef}
    (hmem : ref ∈ sectionRefs (obj0 :: rest)) (h0 : ref.object = 0) :
    obj0.sections[ref.index]? = some ref.sec := by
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
  simp only [sectionRefs, List.zipIdx_cons, List.flatMap_cons, List.mem_append, List.mem_map,
    List.mem_flatMap] at hmem
  rcases hmem with ⟨⟨s, i⟩, hsi, rfl⟩ | ⟨⟨o, oi⟩, ho, ⟨s, i⟩, _, rfl⟩
  · exact List.mem_zipIdx_iff_getElem?.mp hsi
  · have := hge ho
    dsimp only at h0
    omega

/-- Evidence locating object 0's import thunk (`.text`) or slot (`.data`) section inside a segment
of `m.link.image`. This is proof-only evidence. -/
private structure ImportSegOut (secIdx addr : Nat) (seg : Segment) : Prop where
  /-- `seg` belongs to `m.link.image.segments` -/
  segMem : seg ∈ m.link.image.segments
  /-- `seg` has kind `.text` for section 0 and `.data` for section 1 -/
  kindEq : seg.kind = (if secIdx = 0 then .text else .data)
  /-- `addr` lies at or above `seg.vaddr` -/
  vaddrLe : seg.vaddr ≤ addr
  /-- the import section ends within `seg.bytes` -/
  endLe :
    addr + (if secIdx = 0 then m.thunkAreaSize else 8 * inp.formatOpts.imports.length) ≤
      seg.vaddr + seg.bytes.length

/-- Section 0 (thunks) or section 1 (slots) of object 0 lies inside a matching segment of
`m.link.image`. -/
private theorem importSec_in_seg (m : ImportLoadedLink inp) {secIdx addr : Nat}
    (hsec : sectionAddress m.runs 0 secIdx = some addr) (hidx : secIdx = 0 ∨ secIdx = 1) :
    ∃ seg, m.ImportSegOut secIdx addr seg := by
  simp only [sectionAddress, Option.map_eq_some_iff] at hsec
  obtain ⟨placed, hfind, haddr⟩ := hsec
  have hmem := List.mem_of_find?_eq_some hfind
  have hpred := List.find?_some hfind
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
  obtain ⟨run, hrunMem, hplacedMem⟩ := List.mem_flatMap.mp hmem
  rw [m.linkedImports.runsIs] at hrunMem
  have hrunPlaced := layoutRuns_placed run hrunMem
  rw [hrunPlaced] at hplacedMem
  have hrefMem := (List.mem_filter.mp (mem_placeRun_ref hplacedMem)).1
  have hsecAt := mem_sectionRefs_zero hrefMem hpred.1
  rw [hpred.2] at hsecAt
  have hkindPlaced : placed.ref.sec.kind = run.kind :=
    of_decide_eq_true (List.mem_filter.mp (mem_placeRun_ref hplacedMem)).2
  have hsecEq :
    placed.ref.sec.kind = (if secIdx = 0 then .text else .data) ∧
      placed.ref.sec.bytes.length =
        (if secIdx = 0 then m.thunkAreaSize else 8 * inp.formatOpts.imports.length) := by
    rcases hidx with rfl | rfl <;>
      simp only [importObject, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq] at hsecAt <;>
      rw [← hsecAt] <;>
      simp [thunkAreaSize, Bytes.zeros]
  obtain ⟨secData, secOut⟩ :=
    link_section_spec ⟨_, _, _, m.linkedImports.baseOk⟩ hrunMem
      (by
        rw [← hkindPlaced, hsecEq.1]
        rcases hidx with rfl | rfl <;> simp)
      (by
        rw [hrunPlaced]
        exact hplacedMem)
  obtain ⟨fixes, hfixes, hbytesEq⟩ := linkedSection_ok secOut.sectionLinked.linked
  have hbl : secData.bytes.length = placed.ref.sec.bytes.length := by
    rw [hbytesEq]
    exact patchAll_length (sectionFixes_fit secOut.sectionLinked.fits hfixes)
  have hhi := secOut.endLe
  rw [hbl, hsecEq.2, haddr] at hhi
  exact
    ⟨secData.segment, by
      rw [m.imageEq]
      exact secOut.segMem, by rw [secOut.kindEq, ← hkindPlaced, hsecEq.1], by
      rw [← haddr]
      exact secOut.vaddrLe, hhi⟩

/-- Proof-only bounds and exact biased address for the `i`-th loaded dynamic import thunk. -/
public structure ImportEntryBounds (i : Nat) (hi : i < inp.loaded.imports.length)
    (hiO : i < inp.formatOpts.imports.length) : Prop where
  /-- loaded import symbol matches the format import option at index `i` -/
  symbol : inp.loaded.imports[i].symbol = inp.formatOpts.imports[i].symbol
  /-- loaded thunk entry equals `bias + code + i * thunkLen` -/
  entry : inp.loaded.imports[i].entry = m.link.bias + m.code + i * m.thunk.bytes.length
  /-- loaded thunk entry lies at or above the start of the thunk area -/
  entryGe : m.link.bias + m.code ≤ inp.loaded.imports[i].entry
  /-- loaded thunk ends within the thunk area -/
  entryEndLe :
    inp.loaded.imports[i].entry + m.thunk.bytes.length ≤ m.link.bias + m.code + m.thunkAreaSize

/-- Proof-only bounds for the loaded dynamic import table as a whole. -/
public structure ImportTableBounds : Prop where
  /-- number of loaded imports matches `inp.formatOpts.imports` -/
  len : inp.loaded.imports.length = inp.formatOpts.imports.length
  /-- per-entry symbol and address bounds for every index -/
  entry :
    ∀ (i : Nat) (hi : i < inp.loaded.imports.length) (hiO : i < inp.formatOpts.imports.length),
      m.ImportEntryBounds i hi hiO
  /-- the entire thunk area ends at or below `2 ^ 47` -/
  areaBound : m.link.bias + m.code + m.thunkAreaSize ≤ 2 ^ 47

/-- Bounds and exact biased addresses of every loaded dynamic import thunk. -/
public theorem imports_bounds (m : ImportLoadedLink inp) : m.ImportTableBounds where
  len := by rw [m.impList_eq, List.length_map, m.linkedImports.importsLength]
  entry i hi hiO := by
    have himpLen := m.linkedImports.importsLength
    have hiImg : i < inp.image.imports.length := by omega
    have hie := m.linkedImports.importEach i hiImg hiO
    have hmul :
      (i + 1) * m.thunk.bytes.length ≤ inp.formatOpts.imports.length * m.thunk.bytes.length :=
      Nat.mul_le_mul_right _ hiO
    have hmul' : i * m.thunk.bytes.length + m.thunk.bytes.length ≤ m.thunkAreaSize := by
      simpa [thunkAreaSize, Nat.add_mul] using hmul
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [m.impList_eq, List.getElem_map, hie.2.1]
    · simp only [m.impList_eq, List.getElem_map, hie.2.2.1]
      omega
    · simp only [m.impList_eq, List.getElem_map, hie.2.2.1]
      omega
    · simp only [m.impList_eq, List.getElem_map, hie.2.2.1]
      omega
  areaBound := by
    obtain ⟨seg, segOut⟩ := m.importSec_in_seg m.linkedImports.codeAt (.inl rfl)
    have hmap := (m.link.segment_mapped segOut.segMem).2
    have hlo := segOut.vaddrLe
    have hhi := segOut.endLe
    simp only [↓reduceIte] at hhi
    omega

/-- Each loaded dynamic import thunk fits inside the thunk area `[bias + code, bias + code +
thunkAreaSize)`. -/
private theorem import_entry_le (m : ImportLoadedLink inp) {i : Nat}
    (hi : i < inp.loaded.imports.length) :
    inp.loaded.imports[i].entry + m.thunk.bytes.length ≤
      m.link.bias + m.code + m.thunkAreaSize := by
  have hb := m.imports_bounds
  have hlen := hb.len
  exact (hb.entry i hi (by omega)).entryEndLe

/-- Every loaded dynamic import thunk entry fits in 64 bits. -/
public theorem import_entry_lt_64 (m : ImportLoadedLink inp) {imp : LoadedImport}
    (hmem : imp ∈ inp.loaded.imports) : imp.entry < 2 ^ 64 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
  have hbound47 := m.imports_bounds.areaBound
  have hle := m.import_entry_le hi
  omega

/-- Finding a loaded dynamic import by its 64-bit entry address uniquely returns `imp`. -/
public theorem find_import (m : ImportLoadedLink inp) {imp : LoadedImport}
    (hmem : imp ∈ inp.loaded.imports) :
    inp.loaded.imports.find? (fun x => BitVec.ofNat 64 x.entry == BitVec.ofNat 64 imp.entry) =
      some imp := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
  have hb := m.imports_bounds
  have hlen := hb.len
  have hpos := m.linkedImports.thunkPos
  rw [List.find?_eq_some_iff_getElem]
  refine ⟨by simp, i, hi, rfl, fun j hj => ?_⟩
  have hiB := (hb.entry i hi (by omega)).entry
  have hjB := (hb.entry j (by omega) (by omega)).entry
  have hiLt := m.import_entry_lt_64 (List.getElem_mem hi)
  have hjLt := m.import_entry_lt_64 (List.getElem_mem (by omega : j < inp.loaded.imports.length))
  simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
  intro heq
  have hnat := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hiLt, Nat.mod_eq_of_lt hjLt] at hnat
  rw [hiB, hjB] at hnat
  have hmul : j * m.thunk.bytes.length = i * m.thunk.bytes.length := by omega
  have hji : j = i := Nat.eq_of_mul_eq_mul_right hpos hmul
  omega

/-- No `.text` segment address lies inside any dynamic import slot in `.data`. -/
private theorem text_not_in_slot {seg : Segment} (hseg : seg ∈ m.link.image.segments)
    (hk : seg.kind = .text) {addr : Nat} (hlo : m.link.bias + seg.vaddr ≤ addr)
    (hhi : addr < m.link.bias + seg.vaddr + seg.bytes.length) :
    (inp.image.imports.any fun imp => inSlot m.link.bias imp addr) = false := by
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
        simp [Loaded.ofSegments]
        omega)
      (by
        simp [Loaded.ofSegments]
        omega)
      hne
  simp only [Loaded.ofSegments, List.map_append, List.map_map] at hnoOv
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
  have himpLen := m.linkedImports.importsLength
  rw [Bool.eq_false_iff]
  intro hany
  obtain ⟨_, himp, hin⟩ := List.any_eq_true.mp hany
  obtain ⟨k, hkImg, rfl⟩ := List.mem_iff_getElem.mp himp
  have hslot : inp.image.imports[k].slot = m.slots + 8 * k :=
    (m.linkedImports.importEach k hkImg (by omega)).2.2.2.1
  simp only [inSlot, Bool.and_eq_true, decide_eq_true_eq, hslot] at hin
  have hslotLo := dataOut.vaddrLe
  have hslotHi := dataOut.endLe
  simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at hslotHi
  have hov :
    regionsOverlap (imageMapping m.link.bias seg).region (imageMapping m.link.bias dataSeg).region =
      true := by
    unfold regionsOverlap imageMapping
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
  simp [hov] at hnoOv

/-- Text bytes in `inp.loaded.memory` agree with `m.link.loaded.memory` because import slots live
in `.data`. -/
private theorem text_bytes_eq {seg : Segment} (hseg : seg ∈ m.link.image.segments)
    (hk : seg.kind = .text) {addr : Nat} (hlo : m.link.bias + seg.vaddr ≤ addr)
    (hhi : addr < m.link.bias + seg.vaddr + seg.bytes.length) :
    inp.loaded.memory.bytes addr = m.link.loaded.memory.bytes addr := by
  have himpFalse := m.image_imports_nonEmpty
  have hnotSlot := m.text_not_in_slot hseg hk hlo hhi
  rw [congrFun (congrArg (fun x => x.memory.bytes) m.loadedIs) addr, m.link.loaded_eq]
  simp only [Loaded.ofImage, himpFalse, Bool.false_eq_true, ↓reduceIte, m.bias_eq, slotBytes,
    hnotSlot, Loaded.ofSegments, m.imageEq, m.configEq, ← m.linkedImports.segments]

/-- Any range starting at or above `m.link.bias + m.code + m.thunkAreaSize` is disjoint from
`inp.loaded.imports`. -/
private theorem importFree_above {base count : Nat}
    (habove : m.link.bias + m.code + m.thunkAreaSize ≤ base) :
    importFree inp.loaded.imports base count = true := by
  rw [importFree, List.all_eq_true]
  intro imp himp
  obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp himp
  have hle := m.import_entry_le hidx
  have hlt := m.import_entry_lt_64 himp
  have hpos := m.linkedImports.thunkPos
  simp [Backend.inRange, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  omega

/-- No byte of a `.text` segment of `m.link.image` is writable in `inp.loaded.memory`. -/
private theorem text_not_writable {seg : Segment}
    (hseg : seg ∈ m.link.image.segments ∧ seg.kind = .text) {addr : Nat}
    (hcontains : (imageMapping m.link.bias seg).region.contains addr = true) :
    inp.loaded.memory.writable addr 1 = false := by
  have hdisj := m.link.disjoint
  have hwrEq : inp.loaded.memory.writable addr 1 = m.link.loaded.memory.writable addr 1 := by
    simp only [Memory.writable, m.memRegionsEq]
  rw [hwrEq]
  rw [m.link.loaded_eq] at hdisj ⊢
  cases hwr :
    (Loaded.ofSegments m.link.config (m.link.image.segments.map (imageMapping m.link.bias))
          (m.link.bias + m.link.image.entry)).memory.writable
      addr 1
  · rfl
  · simp only [Memory.writable, Loaded.ofSegments, List.all_eq_true, List.mem_range,
      List.any_eq_true, Bool.and_eq_true] at hwr
    obtain ⟨region, regionMem, hReg⟩ := hwr 0 (by omega)
    have same :=
      regions_eq hdisj regionMem
        (List.mem_map_of_mem (List.mem_append_left _ (List.mem_map_of_mem hseg.1))) hReg.2
        (by simpa using hcontains)
    simp [same, imageMapping, hseg.2] at hReg

/-- Every piece of `m.userCode` is placed and executable under any 64-bit target `L` whose
`L.executable` predicate agrees with `defaultExecAt && importFree`. -/
public theorem userCode_in {L : LinkTarget} (h64 : L.wordBits = 64) {env : L.Env}
    (hexec :
      ∀ addr count,
        L.executable env addr count =
          (defaultExecAt inp.loaded addr count && importFree inp.loaded.imports addr count)) :
    L.CodeIn env inp.loaded.memory m.userCode := by
  intro piece hp
  simp only [userCode, List.mem_filter, decide_eq_true_eq] at hp
  obtain ⟨htc, habove⟩ := hp
  simp only [LoadedLink.textCode, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
    beq_iff_eq] at htc
  obtain ⟨seg, hseg, hlow⟩ := htc
  obtain ⟨low, lowLt, hcount⟩ := hlow
  obtain ⟨count, countLt, pieceEq⟩ := hcount
  subst pieceEq
  obtain ⟨mapped, covers, hsegRest⟩ := m.link.segment_mapped hseg.1
  obtain ⟨below47, hreadBase⟩ := hsegRest
  have inside : low + count ≤ seg.bytes.length := by omega
  have hlen : (List.take count (List.drop low seg.bytes)).length = count := by
    simp
    omega
  have hcontains :
    ∀ i < count,
      (imageMapping m.link.bias seg).region.contains (m.link.bias + seg.vaddr + low + i) = true :=
    fun i lt => by
    simp only [imageMapping, Region.contains, Bool.and_eq_true]
    exact ⟨decide_eq_true (by omega), decide_eq_true (by omega)⟩
  have hread :
    inp.loaded.memory.readBytes (m.link.bias + seg.vaddr + low) count =
      m.link.loaded.memory.readBytes (m.link.bias + seg.vaddr + low) count :=
    List.map_congr_left fun i hi =>
      m.text_bytes_eq hseg.1 hseg.2 (by omega)
        (by
          have hlt := List.mem_range.mp hi
          omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only
    rw [hlen, hread, hreadBase inside]
  · dsimp only
    rw [hlen, hexec, m.importFree_above habove, Bool.and_true]
    rw [defaultExecAt, m.execRegionsEq]
    simp only [Loaded.executableRegions, List.all_eq_true, List.mem_range, List.any_eq_true,
      List.mem_map, List.mem_filter]
    exact fun i lt => ⟨_, ⟨_, ⟨mapped, by simp [imageMapping, hseg.2]⟩, rfl⟩, hcontains i lt⟩
  · intro i hi
    dsimp only at hi ⊢
    rw [hlen] at hi
    exact m.text_not_writable hseg (hcontains i hi)
  · dsimp only
    rw [hlen, h64]
    omega

/-- Every piece of `m.userCode` has `base + bytes.length < 2 ^ 64` (and hence `base < 2 ^ 64`). -/
public theorem userCode_lt_2p64 {piece : CodePiece} (hmem : piece ∈ m.userCode) :
    piece.base < 2 ^ 64 := by
  simp only [userCode, List.mem_filter, LoadedLink.textCode, List.mem_flatMap, List.mem_map,
    List.mem_range, beq_iff_eq] at hmem
  obtain ⟨hTc, _⟩ := hmem
  obtain ⟨seg, hseg, hLow⟩ := hTc
  obtain ⟨low, hlow, hCount⟩ := hLow
  obtain ⟨count, hcount, hEq⟩ := hCount
  obtain ⟨_, covers, hsegRest⟩ := m.link.segment_mapped hseg.1
  have below47 := hsegRest.1
  rw [← hEq]
  dsimp only
  omega

/-- Placement evidence for a function from `inp.formatOpts.prelude ++ inp.objects` in `m.userCode`
above the dynamic import thunks. This is proof-only evidence. -/
public structure ImportFnPlaced (codeAlign : Nat) (fn : PlacedFn) (addr : Nat)
    (bytes : List UInt8) : Prop where
  /-- `fn.name` resolves to `addr` in `m.link.symbolAddr` -/
  symbolAddr : m.link.symbolAddr fn.name = some addr
  /-- `addr` is aligned to `codeAlign` -/
  aligned : codeAlign ∣ addr
  /-- `addr` sits at or above the end of the dynamic import thunks -/
  aboveThunks : m.link.bias + m.code + m.thunkAreaSize ≤ addr
  /-- every loaded dynamic import entry lies strictly below `addr` -/
  aboveImports : ∀ imp ∈ inp.loaded.imports, imp.entry < addr
  /-- patching `fn.asm` at `addr` with `m.link.symbolAddr` produces `bytes` -/
  patched :
    ∀ placement : Placement,
      placement.codeBase = addr →
        placement.symbolAddr = m.link.symbolAddr →
        Backend.patchedBytes placement fn.asm = some bytes
  /-- the patched code piece belongs to `m.userCode` -/
  piece : { base := addr, bytes := bytes } ∈ m.userCode

/-- Request parameters and preconditions for placing one function from an input or prelude object
into `m.userCode`. This is a mix: the first five fields are data, and the rest are proof-only
evidence. -/
public structure ImportFnReq (inp : ImportLinkInput) where
  /-- text layout used to emit `obj` -/
  layout : Backend.TextLayout
  /-- required machine code alignment dividing `layout.fnAlign` -/
  codeAlign : Nat
  /-- index of `obj` in `inp.formatOpts.prelude ++ inp.objects` -/
  idx : Nat
  /-- object file containing `fn` -/
  obj : Obj.Object
  /-- placed function inside `obj` -/
  fn : PlacedFn
  /-- `obj` sits at `idx` in `inp.formatOpts.prelude ++ inp.objects` -/
  atPos : (inp.formatOpts.prelude ++ inp.objects)[idx]? = some obj
  /-- `fn` is placed in `obj` under `layout` -/
  placed : FnPlaced layout obj fn
  /-- every relocation of `fn.asm` is PC-relative and fits inside `fn.asm.bytes` -/
  relocs :
    ∀ r ∈ fn.asm.relocs,
      r.kind.isAbsolute = false ∧ r.offset + fieldWidth r.kind ≤ fn.asm.bytes.length
  /-- function alignment is positive -/
  fnAlignPos : 0 < layout.fnAlign
  /-- function alignment divides the page size -/
  fnAlignDvdPage : layout.fnAlign ∣ Elf.pageSize
  /-- `codeAlign` divides `layout.fnAlign` -/
  codeAlignDvd : codeAlign ∣ layout.fnAlign

/-- Places any function from `inp.formatOpts.prelude ++ inp.objects` into `m.userCode` strictly
above all dynamic import thunks. -/
public theorem fn_placed_in (req : ImportFnReq inp) :
    ∃ addr bytes, m.ImportFnPlaced req.codeAlign req.fn addr bytes := by
  obtain ⟨addr, bytes, hfat⟩ :=
    m.link.fn_placed (layout := req.layout)
      ⟨req.idx + 1, req.obj, req.fn, by
        rw [m.objectsEq]
        exact req.atPos, req.placed, req.relocs, req.fnAlignPos, req.fnAlignDvdPage⟩
  obtain ⟨secBytes, hsecs, _⟩ := req.placed.text
  obtain ⟨symIdx, hsymIdx, hsymEq⟩ := List.mem_iff_getElem.mp req.placed.symbol
  have hsymAbove :=
    m.linkedImports.textSymbolAbove req.atPos (List.getElem?_eq_some_iff.mpr ⟨hsymIdx, hsymEq⟩) rfl
      (by
        rw [hsecs]
        rfl : req.obj.sections[0]? = some ⟨".text", .text, req.layout.fnAlign, secBytes⟩)
      rfl
  rw [← m.resolutionEq] at hsymAbove
  obtain ⟨ex, hexFind, hexAddr⟩ := hsymAbove.2 rfl
  have hexAddrSym : m.link.symbolAddr req.fn.name = some (m.link.bias + ex.addr) := by
    simp [LoadedLink.symbolAddr, hexFind]
  have hfatSym := hfat.symbol
  rw [hexAddrSym] at hfatSym
  cases hfatSym
  have habove : m.link.bias + m.code + m.thunkAreaSize ≤ m.link.bias + ex.addr := by
    have h1 := hsymAbove.1
    rw [← hexAddr] at h1
    unfold thunkAreaSize
    omega
  refine
    ⟨m.link.bias + ex.addr, bytes, hexAddrSym, Nat.dvd_trans req.codeAlignDvd hfat.aligned, habove,
      fun imp himp => ?_, hfat.patched, by
      simp only [userCode, List.mem_filter, decide_eq_true_eq]
      exact ⟨hfat.piece, habove⟩⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp himp
  have hiB := m.import_entry_le hi
  have hpos := m.linkedImports.thunkPos
  omega

/-- Places any function from a user object at `inp.objects[position]?` into `m.userCode` strictly
above all dynamic import thunks. -/
public theorem fn_placed_user {L : LinkTarget} (proved : L.Facts) {position : Nat}
    {obj : Obj.Object} {fn : PlacedFn}
    (ready :
      inp.objects[position]? = some obj ∧
        FnPlaced L.textLayout obj fn ∧
        ∀ r ∈ fn.asm.relocs,
          r.kind.isAbsolute = false ∧ r.offset + fieldWidth r.kind ≤ fn.asm.bytes.length) :
    ∃ addr bytes, m.ImportFnPlaced L.codeAlign fn addr bytes :=
  m.fn_placed_in
    { layout := L.textLayout
      codeAlign := L.codeAlign
      idx := inp.formatOpts.prelude.length + position
      obj := obj
      fn := fn
      atPos := by
        rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
        exact ready.1
      placed := ready.2.1
      relocs := ready.2.2
      fnAlignPos := proved.fnAlign_pos
      fnAlignDvdPage := proved.fnAlign_dvd_page
      codeAlignDvd := proved.codeAlign_dvd }

/-- Each loaded dynamic import symbol resolves to `imp.entry` in `m.link.symbolAddr`. -/
public theorem import_symbolAddr {imp : LoadedImport} (hmem : imp ∈ inp.loaded.imports) :
    m.link.symbolAddr imp.symbol = some imp.entry := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
  have hmemEq := congrArg (·[i]?) m.impList_eq
  have hiImg : i < inp.image.imports.length := by
    have h1 := m.linkedImports.importsLength
    have h2 := m.imports_bounds.len
    omega
  have hiOpts : i < inp.formatOpts.imports.length := by
    rw [← m.linkedImports.importsLength]
    exact hiImg
  have hie := m.linkedImports.importEach i hiImg hiOpts
  obtain ⟨ex, hexFind, hexRest⟩ := hie.2.2.2.2.2
  have hexAddr := hexRest.1
  simp only [List.getElem?_eq_some_iff.mpr ⟨hi, rfl⟩, List.getElem?_map,
    List.getElem?_eq_some_iff.mpr ⟨hiImg, rfl⟩, Option.map_some, Option.some.injEq] at hmemEq
  rw [hmemEq]
  simp only [LoadedLink.symbolAddr, m.resolutionEq, hexFind, Option.map_some]
  exact congrArg (m.link.bias + ·) hexAddr |> congrArg some

/-- The entry symbol `inp.opts.entry` resolves to `inp.loaded.entry` in `m.link.symbolAddr`. -/
public theorem entry_symbolAddr : m.link.symbolAddr inp.opts.entry = some inp.loaded.entry := by
  obtain ⟨linkData, linkSpec⟩ := link_spec ⟨_, _, _, m.linkedImports.baseOk⟩
  have hres1 := m.link.resolved
  rw [m.objectsEq, m.optsEq] at hres1
  rw [linkSpec.resolved] at hres1
  have hresEq : linkData.resolution = m.link.resolution := Except.ok.inj hres1
  have hexFind := linkSpec.entryFound
  have hexEntry := linkSpec.imageEntry
  dsimp only at hexFind hexEntry
  rw [hresEq, m.entryEq] at hexFind
  rw [m.entryEqLoaded]
  simp [LoadedLink.symbolAddr, hexFind, hexEntry]

/-- Under a `linkImports` format whose `resolveInputs` agrees with `(m.link.objects, m.link.opts)`,
`Build.cAddress` equals `m.link.symbolAddr`. -/
public theorem symbolAddr_eq_cAddress {toolchain : Toolchain} {built : Build}
    (hRes :
      toolchain.objectFormat.resolveInputs built.objects
          { entry := toolchain.entrySymbol, cSymbols := built.cSymbols } =
        (m.link.objects, m.link.opts))
    (hImg : built.image = inp.image) (sym : String) :
    Build.cAddress toolchain built inp.config sym = m.link.symbolAddr sym := by
  unfold Build.cAddress
  have hsym :
    symbolAddress m.link.objects m.link.opts sym =
      Option.map (·.addr) (m.link.resolution.exports.find? fun ex => decide (ex.name = sym)) := by
    unfold symbolAddress symbolExports exportAddress
    rw [m.link.resolved]
    simp only [Except.toOption, bind, Option.map_some, Option.bind_some,
      show (fun (ex : Export) => ex.name == sym) = (fun ex => decide (ex.name = sym)) from
          funext fun ex => by
            rw [Bool.eq_iff_iff]
            simp]
  rw [hRes]
  dsimp only
  rw [hsym, hImg, m.bias_eq]
  unfold LoadedLink.symbolAddr
  cases m.link.resolution.exports.find? fun ex => decide (ex.name = sym) <;> simp [Nat.add_comm]

end ImportLoadedLink

end Millipede.Link
