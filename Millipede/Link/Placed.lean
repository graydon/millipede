module

public import Millipede.Link.UnitBuilt
public import Millipede.Link.ReactorCode
public import Millipede.Backend.EmitProofs
import Millipede.Object.ElfLoadProofs
import Millipede.Object.ElfReadProofs

/-!
# Where the link and the loader place code

`LoadedLink.fn_placed` proves that the link and the loader place each function an object holds,
as `Backend.FnPlaced` says, at its symbol's address: the loaded memory holds the function's bytes
there, patched as `Backend.patchedBytes` patches them where the program places its symbols. The
proof follows the bytes: `link_section` finds the function's section in a segment,
`window_patchAll` cuts the function's bytes out of the patched section, the relocations of the
function give the same fields as `patchedBytes` writes, and `placeBytes_at` reads the segment's
bytes from memory.

`textCode` is the code of a loaded image: every part of each segment of code, at its address. The
loader maps those segments executable and nothing writable over them, so `textCode_in` places
every piece as `CodeIn` says.

`programBuilt` gives what `ProgramBuilt` lists for every run of a linked program of a Linux
target: each module's functions placed by `fn_placed` in the unit's object, the declarations of
the units as the symbols' signatures, stacks and costs, and the reactor at the entry.
-/

namespace Millipede.Link

open Millipede.Obj Millipede.Linker Millipede.Loader
open Millipede.Backend (CodePiece FnPlaced PlacedFn Placement placeObject)

/-! ## The objects of a target's code -/

/-- Proof-only evidence that a placed function in `obj` matches `name` and `asm`. -/
public structure PlacedFnMatches (layout : Backend.TextLayout) (obj : Obj.Object) (name : String)
    (asm : Backend.AsmOut) (fn : PlacedFn) : Prop where
  /-- the placed function has name `name` -/
  nameEq : fn.name = name
  /-- the placed function has assembly `asm` and is placed in `obj` -/
  rest : fn.asm = asm ∧ FnPlaced layout obj fn

/-- An object of assembled functions holds each of them as `FnPlaced` says, when the target's
assembled code has relocations that fit it. -/
public theorem placeObject_fn_of {L : LinkTarget} (proved : L.Facts) :
    ∀ {assembled : List (String × Backend.AsmOut)} {externs : List String} {obj : Obj.Object},
      placeObject L.textLayout assembled externs = .ok obj →
        (∀ item ∈ assembled, ∃ instrs, L.assemble instrs = .ok item.2) →
        ∀ {name : String} {asm : Backend.AsmOut},
          (name, asm) ∈ assembled →
            ∃ fn : PlacedFn, PlacedFnMatches L.textLayout obj name asm fn := by
  intro assembled externs obj ok assembledOk name asm member
  obtain ⟨fn, fnName, restFn⟩ :=
    Backend.placeObject_fn ok proved.fnAlign_pos
      (fun item itemMem reloc relocMem => by
        obtain ⟨instrs, assembled⟩ := assembledOk item itemMem
        exact (proved.relocs instrs _ assembled reloc relocMem).2)
      member
  exact ⟨fn, ⟨fnName, restFn⟩⟩

/-- Proof-only evidence that an emitted module object contains the selected, assembled, and placed
code of `f`. -/
public structure EmittedFnFacts (L : LinkTarget) (obj : Obj.Object) (f : Lin.Fn (Lin.Loc L.Reg))
    (instrs : List L.Instr) (asm : Backend.AsmOut) : Prop where
  /-- selection produces `instrs` -/
  selected : L.kit.select f = .ok instrs
  /-- assembly produces `asm` and the object places a matching `PlacedFn` -/
  rest :
    L.assemble instrs = .ok asm ∧ ∃ fn : PlacedFn, PlacedFnMatches L.textLayout obj f.name asm fn

/-- The object of a module holds each of its functions, selected and assembled, as `FnPlaced`
says. -/
public theorem emitModule_fn {L : LinkTarget} (proved : L.Facts) :
    ∀ {mod : Lin.Module (Lin.Loc L.Reg)} {obj : Obj.Object},
      L.toolchain.emit mod = .ok obj →
        ∀ {f : Lin.Fn (Lin.Loc L.Reg)},
          f ∈ mod.fns →
            ∃ (instrs : List L.Instr) (asm : Backend.AsmOut),
              EmittedFnFacts L obj f instrs asm := by
  intro mod obj emitted f member
  simp only [Backend.emitModule, Bytes.bind_eq_ok, Bytes.ite_eq_ok, Bytes.throw_eq_ok, false_and,
    exists_false, and_false, false_or] at emitted
  obtain ⟨assembled, assembledOk, rest⟩ := emitted
  obtain ⟨-, placed⟩ := rest
  have each {g item}
    (ok :
      (do
          let asm ←
            (do
                L.assemble (← L.kit.select g))
          pure (g.name, asm) : Except String (String × Backend.AsmOut)) =
        .ok item) :
    ∃ instrs, L.kit.select g = .ok instrs ∧ L.assemble instrs = .ok item.2 ∧ item.1 = g.name := by
    simp only [Bytes.bind_eq_ok, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨asm, inner, rfl⟩ := ok
    obtain ⟨instrs, selected, assembled⟩ := inner
    exact ⟨instrs, selected, assembled, rfl⟩
  obtain ⟨item, itemMem, itemOk⟩ := mapM_ok_mem assembledOk f member
  obtain ⟨instrs, selected, restItem⟩ := each itemOk
  obtain ⟨assembled, named⟩ := restItem
  obtain ⟨fn, hmatch⟩ :=
    placeObject_fn_of proved placed
      (fun other otherMem =>
        let ⟨_, _, gOk⟩ := mapM_ok_result assembledOk other otherMem
        let ⟨instrs, _, assembled, _⟩ := each gOk
        ⟨instrs, assembled⟩)
      (by simpa using itemMem)
  exact
    ⟨instrs, item.2,
      ⟨selected, assembled, fn, ⟨hmatch.nameEq.trans named, hmatch.rest.1, hmatch.rest.2⟩⟩⟩

/-- The field of a relative relocation written for an image moved by the load bias is the field
written for the unmoved image, because it depends on the difference of two addresses. -/
theorem relocField_shift {kind : Obj.RelocKind} (relative : kind.isAbsolute = false) :
    ∀ {bias target place : Nat} {addend : Int} {piMoved pi : Bool} {field : List UInt8},
      relocField { kind, target, place, addend } pi = .ok field →
        relocField { kind, target := bias + target, place := bias + place, addend } piMoved =
          .ok field := by
  intro bias target place addend piMoved pi field written
  have same :
    ((bias + target : Nat) : Int) + addend - ((bias + place : Nat) : Int) =
      (target : Int) + addend - place := by
    push_cast
    omega
  cases kind with
  | abs32
  | abs64 => exact Bool.noConfusion relative
  | _ =>
    simp only [relocField] at written ⊢
    rw [same]
    split at written
    · simp_all
    · cases written

/-- A fold that patches bytes one item at a time gives the bytes patched by the fixes the items
give, moved by `shift`, when the fold's patch of each item is that of its fix moved. -/
theorem foldlM_patchAll {α β : Type} {step : List UInt8 → α → Option (List UInt8)}
    {source : α → Except String β} {fixOf : β → Except String Fix} {shift : Fix → Option Fix} :
    ∀ {items : List α} {middles : List β} {fixes : List Fix} (bytes : List UInt8),
      (∀ item ∈ items,
          ∀ middle fix,
            source item = .ok middle →
              fixOf middle = .ok fix →
              ∃ moved,
                shift fix = some moved ∧
                  ∀ bytes, step bytes item = some (patch bytes moved.offset moved.field)) →
        items.mapM source = .ok middles →
        middles.mapM fixOf = .ok fixes →
        items.foldlM step bytes = some (patchAll bytes (fixes.filterMap shift))
  | [], _, _, _, _, sourced, fixed => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at sourced
    subst sourced
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at fixed
    subst fixed
    rfl
  | item :: _, _, _, _, each, sourced, fixed => by
    simp only [List.mapM_cons, Bytes.bind_eq_ok, pure, Except.pure, Except.ok.injEq] at sourced
    obtain ⟨middle, middleOk, restSourced⟩ := sourced
    obtain ⟨_, restOk, rfl⟩ := restSourced
    simp only [List.mapM_cons, Bytes.bind_eq_ok, pure, Except.pure, Except.ok.injEq] at fixed
    obtain ⟨fix, fixOk, restFixed⟩ := fixed
    obtain ⟨_, fixRestOk, rfl⟩ := restFixed
    obtain ⟨moved, shifted, patched⟩ := each item List.mem_cons_self middle fix middleOk fixOk
    simp only [List.foldlM_cons, patched, List.filterMap_cons, shifted, patchAll]
    exact
      foldlM_patchAll _ (fun other member => each other (List.mem_cons_of_mem _ member)) restOk
        fixRestOk

/-! ## The code of a loaded image -/

/-- A link of objects into an image and the state the loader starts the image in, with the
resolution of the objects' symbols and what the loader checked of its mappings. This is a mix:
the first six fields are data, the rest proofs. -/
public structure LoadedLink where
  /-- the linked objects, in order -/
  objects : List Obj.Object
  /-- what the linker was asked to produce -/
  opts : LinkOptions
  /-- the image the linker gave -/
  image : Image
  /-- the addresses of the objects' symbols -/
  resolution : Resolution
  /-- how the loader starts the image -/
  config : LoadConfig
  /-- the state the loader gives -/
  loaded : Loaded
  /-- `link` gave the image -/
  linked : link objects opts = .ok image
  /-- the link resolves the symbols so -/
  resolved : resolve (imageLayout objects opts) 0 opts.cExports objects = .ok resolution
  /-- the loader starts the image in the state of the image -/
  state : loaded = Loaded.ofImage config image
  /-- no two mappings overlap -/
  disjoint : disjointRegions (loaded.mappings.map Mapping.region) = true
  /-- each mapping covers its bytes and ends below `2^32` or at or below `2^47` -/
  sized :
    ∀ mapping ∈ loaded.mappings,
      mapping.bytes.length ≤ mapping.region.size ∧
        mapping.region.base + mapping.region.size ≤
          (match opts.machine.width with
          | .w32 => 2 ^ 32 - 1
          | .w64 => 2 ^ 47)
  /-- the load bias of a position independent image is a multiple of the page size -/
  biasAligned : image.positionIndependent = true → config.loadBias % Elf.pageSize = 0

namespace LoadedLink

variable (l : LoadedLink)

/-- The address the loader adds to every address of the image. -/
@[expose]
public def bias : Nat :=
  if l.image.positionIndependent then l.config.loadBias else 0

/-- The bias is a multiple of the page size, because it is zero or the configuration's. -/
theorem bias_aligned : l.bias % Elf.pageSize = 0 := by
  unfold bias
  split
  · exact l.biasAligned ‹_›
  · rfl

/-- The address of a symbol in the loaded image: its export's, moved by the bias. -/
@[expose]
public def symbolAddr (sym : String) : Option Nat :=
  (l.resolution.exports.find? fun ex => decide (ex.name = sym)).map (l.bias + ·.addr)

/-- The code of a loaded image: every part of each segment of code, at its address. -/
@[expose]
public def textCode : List CodePiece :=
  (l.image.segments.filter (·.kind == .text)).flatMap fun seg =>
    (List.range (seg.bytes.length + 1)).flatMap fun low =>
      (List.range (seg.bytes.length + 1 - low)).map fun count =>
        ⟨l.bias + seg.vaddr + low, (seg.bytes.drop low).take count⟩

variable {l}

/-- A part of a segment of code is a piece of the image's code. -/
theorem mem_textCode {seg : Segment} (segMem : seg ∈ l.image.segments) (text : seg.kind = .text)
    {low count : Nat} (inside : low + count ≤ seg.bytes.length) :
    ⟨l.bias + seg.vaddr + low, (seg.bytes.drop low).take count⟩ ∈ l.textCode := by
  simp only [textCode, List.mem_flatMap, List.mem_filter, List.mem_range, List.mem_map]
  exact ⟨seg, ⟨segMem, by simp [text]⟩, low, by omega, count, by omega, rfl⟩

/-- The loader maps each segment of the image at the bias, over the background, and the stack. -/
public theorem loaded_eq :
    l.loaded =
      Loaded.ofSegments l.config (l.image.segments.map (imageMapping l.bias))
        (l.bias + l.image.entry) := by
  obtain ⟨-, _, rest⟩ := link_ok ⟨_, _, _, l.linked⟩
  obtain ⟨-, _, rest⟩ := rest
  obtain ⟨-, _, rest⟩ := rest
  obtain ⟨-, -, rest⟩ := rest
  have noImports := rest.2.2
  rw [l.state, Loaded.ofImage_of_imports noImports]
  rfl

/-- Where the loader maps a segment of the image: its mapping is one of the loaded state's, it
covers the segment's bytes and ends at or below `2^47`, and memory holds the segment's bytes. -/
public theorem segment_mapped {seg : Segment} (segMem : seg ∈ l.image.segments) :
    imageMapping l.bias seg ∈ l.loaded.mappings ∧
      seg.bytes.length ≤ seg.memSize ∧
      l.bias + seg.vaddr + seg.memSize ≤ 2 ^ 47 ∧
      ∀ {low count : Nat},
        low + count ≤ seg.bytes.length →
          l.loaded.memory.readBytes (l.bias + seg.vaddr + low) count =
            (seg.bytes.drop low).take count := by
  have mapped : imageMapping l.bias seg ∈ l.loaded.mappings := by
    rw [loaded_eq]
    exact List.mem_append_left _ (List.mem_map_of_mem segMem)
  obtain ⟨covers, below⟩ := l.sized _ mapped
  simp only [imageMapping] at covers below
  have below47 : l.bias + seg.vaddr + seg.memSize ≤ 2 ^ 47 := by split at below <;> omega
  refine ⟨mapped, covers, below47, fun {low count} inside => ?_⟩
  have disjoint := l.disjoint
  rw [loaded_eq] at disjoint ⊢
  apply List.ext_getElem
  · simp [Memory.readBytes]
    omega
  intro index _ lt
  simp only [List.length_take, List.length_drop] at lt
  simp only [Memory.readBytes, Loaded.ofSegments, List.getElem_map, List.getElem_range,
    List.getElem_take, List.getElem_drop]
  rw [placeBytes_at disjoint (List.mem_map_of_mem segMem)
      (by
        simp only [imageMapping, Region.contains, Bool.and_eq_true]
        exact ⟨decide_eq_true (by omega), decide_eq_true (by omega)⟩)]
  simp only [imageMapping, List.getD_eq_getElem?_getD]
  rw [show l.bias + seg.vaddr + low + index - (l.bias + seg.vaddr) = low + index by omega,
    List.getElem?_eq_getElem (by omega)]
  rfl

/-- **The loaded image holds its code as `CodeIn` says**: each piece is a part of a segment of
code, which memory holds at its address, the loader maps executable, and no mapping the machine
may write overlaps, because the mappings are disjoint. -/
public theorem textCode_in {L : LinkTarget} {env : L.Env}
    (executable :
      ∀ addr count,
        L.executable env addr count =
          (List.range count).all fun i => l.loaded.executableRegions.any (·.contains (addr + i)))
    (bound_lt :
      (match l.opts.machine.width with
        | .w32 => 2 ^ 32 - 1
        | .w64 => 2 ^ 47) <
        2 ^ L.wordBits) :
    L.CodeIn env l.loaded.memory l.textCode := by
  intro piece member
  simp only [textCode, List.mem_flatMap, List.mem_filter, List.mem_range, List.mem_map,
    beq_iff_eq] at member
  obtain ⟨seg, segInfo, restMem⟩ := member
  obtain ⟨segMem, text⟩ := segInfo
  obtain ⟨low, lowLt, restMem⟩ := restMem
  obtain ⟨count, countLt, rfl⟩ := restMem
  obtain ⟨mapped, covers, restSeg⟩ := segment_mapped segMem
  obtain ⟨_, reads⟩ := restSeg
  have below :
    l.bias + seg.vaddr + seg.memSize ≤
      (match l.opts.machine.width with
      | .w32 => 2 ^ 32 - 1
      | .w64 => 2 ^ 47) :=
    (l.sized _ mapped).2
  have inside : low + count ≤ seg.bytes.length := by omega
  have length : ((seg.bytes.drop low).take count).length = count := by
    simp
    omega
  have contains :
    ∀ i < count, (imageMapping l.bias seg).region.contains (l.bias + seg.vaddr + low + i) = true :=
    fun i lt => by
    simp only [imageMapping, Region.contains, Bool.and_eq_true]
    exact ⟨decide_eq_true (by omega), decide_eq_true (by omega)⟩
  have belowBits := Nat.lt_of_le_of_lt below bound_lt
  have hpiece :
    l.bias + seg.vaddr + low + ((seg.bytes.drop low).take count).length < 2 ^ L.wordBits := by
    rw [length]
    exact Nat.lt_of_le_of_lt (by omega) belowBits
  refine ⟨?_, ?_, ?_, hpiece⟩
  · rw [length]
    exact reads inside
  · rw [executable]
    simp only [Loaded.executableRegions, length, List.all_eq_true, List.mem_range, List.any_eq_true,
      List.mem_map, List.mem_filter]
    exact fun i lt => ⟨_, ⟨_, ⟨mapped, by simp [imageMapping, text]⟩, rfl⟩, contains i lt⟩
  · intro i lt
    rw [length] at lt
    have disjoint := l.disjoint
    rw [loaded_eq] at disjoint ⊢
    cases writes : Memory.writable _ _ 1
    · rfl
    · simp only [Memory.writable, Loaded.ofSegments, List.all_eq_true, List.mem_range,
        List.any_eq_true, Bool.and_eq_true] at writes
      obtain ⟨region, regionMem, restW⟩ := writes 0 (by omega)
      obtain ⟨writable, insideW⟩ := restW
      have same :=
        regions_eq disjoint regionMem
          (List.mem_map_of_mem (List.mem_append_left _ (List.mem_map_of_mem segMem))) insideW
          (by simpa using contains i lt)
      simp [same, imageMapping, text] at writable

/-- Where the loaded image has a function: its symbol's address, a multiple of the functions'
alignment, a piece of the image's code that holds the function's bytes patched as `patchedBytes`
patches them where the image places its symbols. This is proof-only evidence. -/
public structure FnAt (l : LoadedLink) (alignment : Nat) (fn : PlacedFn) (addr : Nat)
    (bytes : List UInt8) : Prop where
  /-- the function's symbol is at the address -/
  symbol : l.symbolAddr fn.name = some addr
  /-- the address is a multiple of the alignment -/
  aligned : alignment ∣ addr
  /-- the bytes are the function's patched for a placement at the address with the image's
  symbols -/
  patched :
    ∀ placement : Placement,
      placement.codeBase = addr →
        placement.symbolAddr = l.symbolAddr → Backend.patchedBytes placement fn.asm = some bytes
  /-- the bytes are a piece of the image's code -/
  piece : ⟨addr, bytes⟩ ∈ l.textCode

/-- Section, segment, and export placement witness for one `PlacedFn` in a `LoadedLink`. This is
a mix: the first six fields are data, the rest proofs. -/
private structure FnSectionWitness (l : LoadedLink) (layout : Backend.TextLayout) (position : Nat)
    (obj : Obj.Object) (fn : PlacedFn) where
  /-- the bytes of the `.text` section containing `fn` -/
  text : List UInt8
  /-- the export resolved for `fn.name` -/
  ex : Export
  /-- the placed section in the layout -/
  sec : Linker.Placed
  /-- the layout run containing `sec` -/
  run : KindRun
  /-- the image segment holding `sec` -/
  segment : Segment
  /-- the patched bytes of `sec` -/
  bytes : List UInt8
  /-- `fn` fits inside `text` -/
  fnFits : fn.offset + fn.asm.bytes.length ≤ text.length
  /-- the bytes of `fn` sit at `fn.offset` in `text` -/
  fnBytes : (text.drop fn.offset).take fn.asm.bytes.length = fn.asm.bytes
  /-- `ex` is found in `l.resolution.exports` -/
  exFound : (l.resolution.exports.find? fun e => decide (e.name = fn.name)) = some ex
  /-- `ex.addr` equals `sec.addr + fn.offset` -/
  exIs : ex.addr = sec.addr + fn.offset
  /-- `sec` belongs to object `position` -/
  secObj : sec.ref.object = position
  /-- `sec` is section 0 -/
  secIdx : sec.ref.index = 0
  /-- `sec.ref.sec` is the `.text` section with bytes `text` -/
  secIsText :
    sec.ref.sec = { name := ".text", kind := .text, align := layout.fnAlign, bytes := text }
  /-- `run` is a layout run -/
  runMem : run ∈ imageLayout l.objects l.opts
  /-- `sec` is in `run.placed` -/
  inRun : sec ∈ run.placed
  /-- `run` is a `.text` run -/
  isText : run.kind = .text
  /-- `segment` is in `l.image.segments` -/
  segMem : segment ∈ l.image.segments
  /-- `segment` has kind `run.kind` -/
  segKind : segment.kind = run.kind
  /-- `segment.vaddr` is at most `sec.addr` -/
  segBelow : segment.vaddr ≤ sec.addr
  /-- `bytes` is the linked section -/
  linked : SectionLinked ⟨l.opts, l.objects, l.resolution⟩ sec bytes
  /-- `sec` fits inside `segment` -/
  segFits : sec.addr + bytes.length ≤ segment.vaddr + segment.bytes.length
  /-- `segment` holds `bytes` at `sec.addr - segment.vaddr` -/
  slice : (segment.bytes.drop (sec.addr - segment.vaddr)).take bytes.length = bytes

/-- Locate the export, placed `.text` section, and image segment for a `PlacedFn`. -/
private theorem fn_section_witness {layout : Backend.TextLayout} {position : Nat} {obj : Obj.Object}
    {fn : PlacedFn} (found : l.objects[position]? = some obj) (placed : FnPlaced layout obj fn) :
    Nonempty (FnSectionWitness l layout position obj fn) := by
  obtain ⟨text, sections, restText⟩ := placed.text
  obtain ⟨fnFits, fnBytes⟩ := restText
  obtain ⟨index, symFound⟩ := List.getElem?_of_mem placed.symbol
  obtain ⟨ex, exFound, restEx⟩ := resolve_find l.resolved found symFound rfl
  obtain ⟨-, exAddr⟩ := restEx
  obtain ⟨base, baseIs, exIs⟩ := exAddr _ rfl
  simp only [Nat.zero_add, sectionAddress, Option.map_eq_some_iff] at baseIs
  obtain ⟨sec, secFound, rfl⟩ := baseIs
  have secIs := List.find?_some secFound
  simp only [Bool.and_eq_true, decide_eq_true_eq] at secIs
  obtain ⟨run, runMem, inRun⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some secFound)
  obtain ⟨checked, -⟩ := link_ok ⟨_, _, _, l.linked⟩
  obtain ⟨-, kindIs⟩ := layoutRuns_runPlaced checked run runMem
  have inPlaced :
    sec ∈
      placeRun run.start
        ((sectionRefs l.objects).filter fun ref => decide (ref.sec.kind = run.kind)) := by
    rw [← layoutRuns_placed run runMem]
    exact inRun
  obtain ⟨obj', objFound, secAt⟩ := mem_sectionRefs (List.mem_filter.mp (mem_placeRun inPlaced)).1
  rw [secIs.1, found] at objFound
  cases objFound
  rw [secIs.2, sections] at secAt
  simp only [List.getElem?_cons_zero, Option.some.injEq] at secAt
  have isText : run.kind = .text := by rw [← kindIs sec inRun, ← secAt]
  have linkedSec :=
    link_section ⟨_, _, _, l.linked⟩ runMem
      (by
        rw [isText]
        decide)
      inRun
  obtain ⟨resolution, resolved, restSec⟩ := linkedSec
  obtain ⟨segment, segMem, restSec⟩ := restSec
  obtain ⟨segKind, segBelow, restSec⟩ := restSec
  obtain ⟨bytes, linked, restSec⟩ := restSec
  obtain ⟨segFits, slice⟩ := restSec
  rw [l.resolved] at resolved
  cases resolved
  exact
    ⟨{ text, ex, sec, run, segment, bytes, fnFits, fnBytes, exFound, exIs, secObj := secIs.1,
       secIdx := secIs.2, secIsText := secAt.symm, runMem, inRun, isText, segMem, segKind, segBelow,
       linked, segFits, slice }⟩

/-- Proof-only result of slicing a patched `.text` section to a single function's window. -/
private structure FnWindowResult (l : LoadedLink) (layout : Backend.TextLayout) (position : Nat)
    (obj : Obj.Object) (fn : PlacedFn) (w : FnSectionWitness l layout position obj fn)
    (own : List Obj.Reloc) (fixesOwn : List Fix) : Prop where
  /-- `fnRelocs` succeeds for the function's relocations -/
  ownOk : Backend.fnRelocs obj.symbols fn = .ok own
  /-- `relocFix` succeeds for `own` -/
  ownFixesOk :
    own.mapM (relocFix (PatchContext.sectionPatch ⟨l.opts, l.objects, l.resolution⟩ w.sec)) =
      .ok fixesOwn
  /-- slicing the patched section gives `fn.asm.bytes` patched by the shifted `fixesOwn` -/
  window :
    (w.bytes.drop fn.offset).take fn.asm.bytes.length =
      patchAll fn.asm.bytes (fixesOwn.filterMap (Fix.shiftIn fn.offset fn.asm.bytes.length))

/-- Partitioning a section's fixes into those inside `fn`'s window and those outside it. -/
private theorem fn_fixes_outside {sec : Linker.Placed} {fn : PlacedFn}
    {before after : List Obj.Reloc} :
    ∀ {fixesBefore fixesAfter : List Fix},
      before.mapM (relocFix (PatchContext.sectionPatch ⟨l.opts, l.objects, l.resolution⟩ sec)) =
          .ok fixesBefore →
        after.mapM (relocFix (PatchContext.sectionPatch ⟨l.opts, l.objects, l.resolution⟩ sec)) =
          .ok fixesAfter →
        (∀ reloc ∈ before ++ after,
          reloc.offset + fieldWidth reloc.kind ≤ fn.offset ∨
            fn.offset + fn.asm.bytes.length ≤ reloc.offset) →
        ∀ fix ∈ fixesBefore ++ fixesAfter,
          (fix.offset + fix.field.length ≤ fn.offset ∨
              fn.offset + fn.asm.bytes.length ≤ fix.offset) ∧
            0 < fix.field.length := by
  intro fixesBefore fixesAfter beforeOk afterOk outside fix member
  obtain ⟨reloc, relocMem, fixed⟩ :
    ∃ reloc ∈ before ++ after,
      relocFix (PatchContext.sectionPatch ⟨l.opts, l.objects, l.resolution⟩ sec) reloc = .ok fix :=
    by
    rcases List.mem_append.mp member with h | h
    · obtain ⟨r, hm, hf⟩ := mapM_ok_result beforeOk fix h
      exact ⟨r, List.mem_append_left _ hm, hf⟩
    · obtain ⟨r, hm, hf⟩ := mapM_ok_result afterOk fix h
      exact ⟨r, List.mem_append_right _ hm, hf⟩
  have offsetIs : fix.offset = reloc.offset := (relocFix_ok fixed).1
  have widthIs : fix.field.length = fieldWidth reloc.kind := relocField_length (relocFix_ok fixed).2
  refine ⟨?_, ?_⟩
  · rw [offsetIs, widthIs]
    exact outside reloc relocMem
  · rw [widthIs]
    cases reloc.kind <;> decide

/-- Relocations of `fn` shift into its own window of the patched `.text` section, and all other
relocations of the section lie outside that window. -/
private theorem fn_window_patchAll {layout : Backend.TextLayout} {position : Nat} :
    ∀ {obj : Obj.Object} {fn : PlacedFn},
      l.objects[position]? = some obj →
        FnPlaced layout obj fn →
        ∀ (w : FnSectionWitness l layout position obj fn),
          (∀ reloc ∈ fn.asm.relocs,
              reloc.kind.isAbsolute = false ∧
                reloc.offset + fieldWidth reloc.kind ≤ fn.asm.bytes.length) →
            ∃ own fixesOwn, FnWindowResult l layout position obj fn w own fixesOwn := by
  intro obj fn found placed w relocsOk
  obtain ⟨fixes, fixesOk, bytesIs⟩ := linkedSection_ok w.linked.linked
  have fixesFit := sectionFixes_fit w.linked.fits fixesOk
  have job : (PatchContext.sectionPatch ⟨l.opts, l.objects, l.resolution⟩ w.sec).obj = obj := by
    simp [PatchContext.sectionPatch, w.secObj, found]
  simp only [sectionFixes, job] at fixesOk
  rw [List.filter_eq_self.mpr
      (fun reloc member => by
        simp [placed.inText reloc member, PatchContext.sectionPatch, w.secIdx])] at fixesOk
  obtain ⟨before, own, restRelocs⟩ := placed.relocs
  obtain ⟨after, relocsIs, restRelocs⟩ := restRelocs
  obtain ⟨ownOk, outside⟩ := restRelocs
  rw [relocsIs] at fixesOk
  obtain ⟨front, fixesAfter, restAfter⟩ := mapM_append_ok fixesOk
  obtain ⟨frontOk, afterOk, rfl⟩ := restAfter
  obtain ⟨fixesBefore, fixesOwn, restBefore⟩ := mapM_append_ok frontOk
  obtain ⟨beforeOk, ownFixesOk, rfl⟩ := restBefore
  have ownInside :
    ∀ fix ∈ fixesOwn,
      fn.offset ≤ fix.offset ∧ fix.offset + fix.field.length ≤ fn.offset + fn.asm.bytes.length := by
    intro fix member
    obtain ⟨reloc, relocMem, fixed⟩ := mapM_ok_result ownFixesOk fix member
    obtain ⟨r, rMem, restR⟩ := Backend.fnRelocs_mem ownOk reloc relocMem
    obtain ⟨-, _, kind⟩ := restR
    have offsetIs : fix.offset = reloc.offset := (relocFix_ok fixed).1
    have widthIs : fix.field.length = fieldWidth reloc.kind :=
      relocField_length (relocFix_ok fixed).2
    have hfit := (relocsOk r rMem).2
    rw [kind] at widthIs
    omega
  have othersOutside := fn_fixes_outside (l := l) beforeOk afterOk outside
  have outsideNone {list : List Fix} (sub : ∀ fix ∈ list, fix ∈ fixesBefore ++ fixesAfter) :
    list.filterMap (Fix.shiftIn fn.offset fn.asm.bytes.length) = [] :=
    List.filterMap_eq_nil_iff.mpr fun fix member => by
      obtain ⟨out, _⟩ := othersOutside fix (sub fix member)
      simp only [Fix.shiftIn]
      split <;>
        first
        | rfl
        | omega
  refine ⟨own, fixesOwn, ⟨ownOk, ownFixesOk, ?_⟩⟩
  rw [bytesIs,
    window_patchAll
      (fun fix member => by
        simpa [PatchContext.sectionPatch, w.secIsText] using fixesFit fix member)
      (fun fix member => by
        simp only [List.mem_append] at member
        rcases member with (h | h) | h
        · exact .inr (othersOutside fix (List.mem_append_left _ h)).1
        · exact .inl (ownInside fix h)
        · exact .inr (othersOutside fix (List.mem_append_right _ h)).1),
    w.secIsText, w.fnBytes]
  simp [outsideNone (fun _ => List.mem_append_left _),
    outsideNone (fun _ => List.mem_append_right _)]

/-- `Backend.patchedBytes` produces the same patched bytes as the linker's shifted fixes. -/
private theorem fn_patchedBytes {layout : Backend.TextLayout} {position : Nat} {obj : Obj.Object}
    {fn : PlacedFn} (found : l.objects[position]? = some obj) (placed : FnPlaced layout obj fn) :
    ∀ {w : FnSectionWitness l layout position obj fn} {own : List Obj.Reloc} {fixesOwn : List Fix},
      (∀ reloc ∈ fn.asm.relocs,
          reloc.kind.isAbsolute = false ∧
            reloc.offset + fieldWidth reloc.kind ≤ fn.asm.bytes.length) →
        Backend.fnRelocs obj.symbols fn = .ok own →
        own.mapM (relocFix (PatchContext.sectionPatch ⟨l.opts, l.objects, l.resolution⟩ w.sec)) =
          .ok fixesOwn →
        ∀ placement : Placement,
          placement.codeBase = l.bias + (w.sec.addr + fn.offset) →
            placement.symbolAddr = l.symbolAddr →
            Backend.patchedBytes placement fn.asm =
              some
                (patchAll fn.asm.bytes
                  (fixesOwn.filterMap (Fix.shiftIn fn.offset fn.asm.bytes.length))) := by
  intro w own fixesOwn relocsOk ownOk ownFixesOk placement codeBase symbols
  refine foldlM_patchAll _ ?_ ownOk ownFixesOk
  intro r rMem reloc fix sourced fixed
  split at sourced <;> try cases sourced
  rename_i symIdx symIs
  obtain ⟨symLt, named, -⟩ := List.findIdx?_eq_some_iff_getElem.mp symIs
  simp only [beq_iff_eq] at named
  obtain ⟨ex', ex'Found, restEx'⟩ :=
    resolve_find l.resolved found (List.getElem?_eq_getElem symLt)
      (placed.global _ (List.getElem_mem symLt))
  have ex'Addr := restEx'.1
  obtain ⟨offsetIs, written⟩ := relocFix_ok fixed
  obtain ⟨relative, fits⟩ := relocsOk r rMem
  simp only [SectionPatch.request, fieldRequest, PatchContext.sectionPatch, w.secObj,
    ex'Addr] at written
  have width := relocField_length written
  refine ⟨⟨r.offset, fix.field⟩, ?_, fun bytes => ?_⟩
  · simp only [Fix.shiftIn, offsetIs, width]
    rw [ite_eq_left (by omega)]
    simp
  · have target : placement.symbolAddr r.symbol = some (l.bias + ex'.addr) := by
      rw [symbols, symbolAddr, ← named, ex'Found]
      rfl
    have place :
      placement.codeBase + r.offset = l.bias + (w.sec.addr + (fn.offset + r.offset)) := by
      rw [codeBase]
      omega
    have moved := relocField_shift (bias := l.bias) (piMoved := true) relative written
    simp only [target, Option.bind_some, Option.bind_eq_bind, place, moved, Except.toOption]

/-- **The link and the loader place a function an object holds at its symbol's address**: memory
there holds a part of a segment of code, which is the function's bytes patched as `patchedBytes`
patches them where the loaded image places its symbols, and the address is a multiple of the
alignment of functions when that divides the page size. The function's section is placed in the
run of code, whose segment holds the section patched by its fixes. The function's own fixes are
those of its relocations moved to its offset, and the others lie outside it, so the function's
part of the patched section is its bytes patched by its own fixes, by `window_patchAll`. Each
field the linker writes is the one `patchedBytes` writes, because the bias moves the symbol and
the field's place alike. The address is the bias, a multiple of the page size, plus the section's
address, a multiple of its alignment by `placeRun_aligned`, plus the function's offset. -/
public theorem fn_placed {layout : Backend.TextLayout} :
    ∀ {position : Nat} {obj : Obj.Object} {fn : PlacedFn},
      l.objects[position]? = some obj →
        FnPlaced layout obj fn →
        (∀ reloc ∈ fn.asm.relocs,
          reloc.kind.isAbsolute = false ∧
            reloc.offset + fieldWidth reloc.kind ≤ fn.asm.bytes.length) →
        0 < layout.fnAlign →
        layout.fnAlign ∣ Elf.pageSize → ∃ addr bytes, FnAt l layout.fnAlign fn addr bytes := by
  intro position obj fn found placed relocsOk positive dividesPage
  obtain ⟨w⟩ := fn_section_witness found placed
  obtain ⟨own, fixesOwn, hwin⟩ := fn_window_patchAll found placed w relocsOk
  have patched := fn_patchedBytes found placed relocsOk hwin.ownOk hwin.ownFixesOk
  have bytesLength := linkedSection_length w.linked
  have length : w.bytes.length = w.text.length := by rw [bytesLength, w.secIsText]
  have hFits := w.fnFits
  have hSegFits := w.segFits
  have hSegBelow := w.segBelow
  have inside :
    w.sec.addr - w.segment.vaddr + fn.offset + fn.asm.bytes.length ≤ w.segment.bytes.length := by
    omega
  have piece := mem_textCode w.segMem (w.segKind.trans w.isText) inside
  have bytesAt :
    (w.segment.bytes.drop (w.sec.addr - w.segment.vaddr + fn.offset)).take fn.asm.bytes.length =
      (w.bytes.drop fn.offset).take fn.asm.bytes.length := by
    rw [← w.slice, List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega)]
  rw [bytesAt, hwin.window,
    show
      l.bias + w.segment.vaddr + (w.sec.addr - w.segment.vaddr + fn.offset) =
        l.bias + (w.sec.addr + fn.offset)
      by omega] at piece
  have inPlaced :
    w.sec ∈
      placeRun w.run.start
        ((sectionRefs l.objects).filter fun ref => decide (ref.sec.kind = w.run.kind)) := by
    rw [← layoutRuns_placed w.run w.runMem]
    exact w.inRun
  have sectionAligned : layout.fnAlign ∣ w.sec.addr := by
    have hAlign :=
      placeRun_aligned inPlaced
        (by
          rw [w.secIsText]
          exact positive)
    rwa [w.secIsText] at hAlign
  have symbolIs : l.symbolAddr fn.name = some (l.bias + (w.sec.addr + fn.offset)) := by
    simp only [symbolAddr, Option.map_eq_some_iff]
    exact ⟨w.ex, w.exFound, by rw [w.exIs]⟩
  refine ⟨_, _, symbolIs, ?_, patched, piece⟩
  exact
    Nat.dvd_add (Nat.dvd_trans dividesPage (Nat.dvd_of_mod_eq_zero l.bias_aligned))
      (Nat.dvd_add sectionAligned placed.aligned)

end LoadedLink

/-! ## What the link of a Linux target gives -/

/-- What the link of units for a Linux target gives: the declarations of `init` and `step`, with
the reactor's signature, the reactor's object, the image of the units' objects and the reactor's,
the stack of the code and the program's bounds. This is a mix: the first three fields are data, the
rest proofs. -/
public structure LinuxLinked (L : LinkTarget) (units : List CompiledUnit) (entry : ProgramEntry)
    (built : Build) where
  /-- the declaration of `init` -/
  init : Core.Decl
  /-- the declaration of `step` -/
  step : Core.Decl
  /-- the reactor's object -/
  stub : Obj.Object
  /-- `init` is declared so -/
  initFound : Core.Decl.find? (CompiledUnit.exports units) entry.init = some init
  /-- `step` is declared so -/
  stepFound : Core.Decl.find? (CompiledUnit.exports units) entry.step = some step
  /-- `init` has the reactor's signature -/
  initSig : init.sig = entry.reactorSig
  /-- `step` has the reactor's signature -/
  stepSig : step.sig = entry.reactorSig
  /-- `init` is not generic -/
  initPlain : init.generic = none
  /-- `step` is not generic -/
  stepPlain : step.generic = none
  /-- the reactor's object is built so -/
  stubOk : L.toolchain.entryStub ⟨entry.init, entry.step, entry.root.size L.width⟩ = .ok stub
  /-- the linked objects are the units' and the reactor's -/
  objects : built.objects = units.map (·.object) ++ [stub]
  /-- the linker gives the image from the units' objects and the reactor's, with the C functions
  given at their addresses -/
  linked :
    Linker.link (units.map (·.object) ++ [stub])
        ({ entry := "_start", machine := L.textLayout.machine, cSymbols := built.cSymbols } :
          LinkOptions) =
      .ok built.image
  /-- the image fits the fields of an executable -/
  fits : Elf.imageFits built.image = true
  /-- the executable is the image's -/
  executable : built.executable = Elf.executableBytes built.image
  /-- the code's stack is the reactor's frame and the larger stack of `init` and `step` -/
  codeStack : built.codeStack = L.stubStack (entry.root.size L.width) + max init.stack step.stack
  /-- a stack bound is the code's stack -/
  stackBound : ∀ bound, built.stackBound = some bound → bound = built.codeStack
  /-- a step bound is that of the reactor's instructions and the constant costs of `init` and
  `step`, rounded up, which bound their stacks -/
  stepBound :
    ∀ bound,
      built.stepBound = some bound →
        init.bounded = true ∧
          step.bounded = true ∧
          init.cost.terms = [] ∧
          step.cost.terms = [] ∧
          bound =
            Driver.powerOfTwoAbove
              (max ((L.stubSteps (entry.root.size L.width)).1 + init.cost.const)
                ((L.stubSteps (entry.root.size L.width)).2 + step.cost.const))

/-- Extract the declaration, signature, and non-generic check from `linkUnits`'s entry lookup. -/
private theorem linkUnits_entryDecl {units : List CompiledUnit} {entry : ProgramEntry}
    {sym : String} {decl : Core.Decl}
    (ok :
      (match Core.Decl.find? (CompiledUnit.exports units) sym with
        | none => Except.error (toString "link: no unit declares " ++ toString sym)
        | some decl =>
          if decl.sig = entry.reactorSig ∧ decl.generic = none then Except.ok decl
          else
            Except.error
              (toString "link: " ++ toString sym ++
                toString " is generic or does not have the signature (&mut root) → Unit")) =
        .ok decl) :
    Core.Decl.find? (CompiledUnit.exports units) sym = some decl ∧
      decl.sig = entry.reactorSig ∧ decl.generic = none := by
  split at ok
  · cases ok
  split at ok
  · cases ok
    exact ⟨‹_›, by assumption⟩
  · cases ok

/-- The link of units for a Linux target gives what `LinuxLinked` lists. -/
theorem linkUnits_linux {L : LinkTarget} {units : List CompiledUnit} {entry : ProgramEntry}
    {cSymbols : List (String × Nat)} {built : Build}
    (links : linkUnits L.toolchain units entry cSymbols = .ok built) :
    Nonempty (LinuxLinked L units entry built) := by
  simp only [linkUnits, Bytes.bind_eq_ok, Bytes.ite_eq_ok, Bytes.throw_eq_ok, false_and,
    exists_false, and_false, false_or] at links
  obtain ⟨_, _, rest⟩ := links
  obtain ⟨_, _, rest⟩ := rest
  obtain ⟨init, initOk, rest⟩ := rest
  obtain ⟨step, stepOk, rest⟩ := rest
  obtain ⟨_, stub, rest⟩ := rest
  obtain ⟨stubOk, image, rest⟩ := rest
  obtain ⟨imageOk, ended⟩ := rest
  obtain ⟨-, built'⟩ := ended.resolve_right not_false
  simp only [pure, Except.pure, Except.ok.injEq] at built'
  subst built'
  obtain ⟨initFound, initSig, initPlain⟩ := linkUnits_entryDecl initOk
  obtain ⟨stepFound, stepSig, stepPlain⟩ := linkUnits_entryDecl stepOk
  simp only [LinkTarget.toolchain, ObjectFormat.elf, Bytes.bind_eq_ok, Bytes.ite_eq_ok,
    Bytes.throw_eq_ok, false_and, exists_false, and_false, false_or, pure, Except.pure,
    Except.ok.injEq] at imageOk
  obtain ⟨image', linked, restImg⟩ := imageOk
  obtain ⟨fits, rfl⟩ := restImg
  have stubOk' :
    L.toolchain.entryStub ⟨entry.init, entry.step, entry.root.size L.width⟩ = .ok stub := by
    simpa only [LinkTarget.toolchain, Bytes.bind_eq_ok, Bytes.ite_eq_ok, Bytes.throw_eq_ok,
      false_and, exists_false, and_false, false_or] using stubOk
  refine
    ⟨⟨init, step, stub, initFound, stepFound, initSig, stepSig, initPlain, stepPlain, stubOk', rfl,
        linked, by simpa using fits, rfl, rfl, fun bound bounded => ?_, fun bound bounded => ?_⟩⟩
  · simp only [Bool.and_eq_true] at bounded
    split at bounded <;> cases bounded
    rfl
  · simp only [Bool.and_eq_true, List.isEmpty_iff] at bounded
    split at bounded
    · rename_i constant
      cases bounded
      exact ⟨constant.1.1, constant.1.2, constant.2.1, constant.2.2, rfl⟩
    · cases bounded

/-! ## What the link and the loader give a run -/

/-- What the build and the loader give one run of a program, given its compiles in link order: the
setting of the modules' theorems, whose machine is the run's and whose meanings are the source's,
each module placed as `UnitPlaced` says, and the reactor's code, its placement and the bounds of
`init` and `step`. This is a mix of data and proofs. -/
public structure ProgramBuilt (L : LinkTarget) (run : HeadlineRun) (steps : List CompileStep) where
  /-- the setting of the modules' theorems -/
  program : ProgramCode L
  /-- its machine is the run's -/
  env : program.env = run.env L
  /-- its meanings are the source's -/
  core : program.core = run.meaning run.oracle
  /-- each module is placed -/
  units : ∀ step ∈ steps, UnitPlaced program step
  /-- where the reactor's code sits and what its calls reach -/
  placement : Placement
  /-- the assembled reactor -/
  asm : Backend.AsmOut
  /-- its patched bytes -/
  bytes : List UInt8
  /-- the reactor assembles -/
  assembled : L.assemble (L.reactorInstrs (run.stub L.width)) = .ok asm
  /-- it is at an address the code's alignment divides -/
  aligned : placement.codeBase % L.codeAlign = 0
  /-- its calls are patched -/
  patched : L.patch placement asm = some bytes
  /-- its bytes are a piece of the program's code -/
  piece : ⟨placement.codeBase, bytes⟩ ∈ placement.code
  /-- its first instruction is the entry -/
  start :
    Backend.SelTarget.codeAddr placement asm 0 L.wordBits = BitVec.ofNat L.wordBits run.loaded.entry
  /-- the reactor's placement sees the program's code -/
  code : placement.code = program.code
  /-- the reactor's calls reach the program's symbols -/
  symbols : placement.symbolAddr = program.symbolAddr
  /-- the loaded memory holds the program's code -/
  codeIn : L.CodeIn (run.env L) run.loaded.memory program.code
  /-- each symbol is where the link puts it -/
  addrs : ∀ sym, program.symbolAddr sym = run.built.cAddress L.toolchain run.config sym
  /-- a symbol no unit declares, such as a C function's, may use the stack of its return
  address -/
  cStack : ∀ sym, sym ∉ declaredSymbols run.units → program.symbolStack sym = Driver.cStack
  /-- `init` and `step` are placed functions of the program with the reactor's signature, whose
  stacks fit, with the reactor's frame, the stack region and the stack bound -/
  entries :
    ∀ sym,
      sym = run.entry.init ∨ sym = run.entry.step →
        (∃ step ∈ steps, ∃ f ∈ step.module.fns, f.name = sym ∧ f.params.isEmpty = true) ∧
          (∃ addr, program.symbolAddr sym = some addr) ∧
          program.sigs sym = some run.entry.reactorSig ∧
          L.stubStack (run.rootBytes L.width) + program.symbolStack sym ≤ run.config.stackSize ∧
          ∀ bound,
            run.built.stackBound = some bound →
              L.stubStack (run.rootBytes L.width) + program.symbolStack sym ≤ bound
  /-- the reactor's instructions and those of `init` fit the step bound -/
  initSteps :
    ∀ bound,
      run.built.stepBound = some bound →
        ∃ cost,
          program.symbolCost run.entry.init = some cost ∧
            (L.stubSteps (run.rootBytes L.width)).1 + cost ≤ bound
  /-- the reactor's instructions and those of `step` fit the step bound -/
  stepSteps :
    ∀ bound,
      run.built.stepBound = some bound →
        ∃ cost,
          program.symbolCost run.entry.step = some cost ∧
            (L.stubSteps (run.rootBytes L.width)).2 + cost ≤ bound

/-! ## The program a run links -/

/-- The link and the load of a run, as the proof of `programBuilt` reads them: the loaded link of
the C units' objects, the units' and the reactor's, what the link of a Linux target gives, the
program's compiles, the distinct symbols of its units and the C units, which declare nothing. This
is a mix: the first two fields are data, the rest proofs. -/
public structure RunLink (L : LinkTarget) (run : HeadlineRun) (steps : List CompileStep) where
  /-- the link and the load -/
  link : LoadedLink
  /-- what the link of a Linux target gives -/
  linux : LinuxLinked L (run.cUnits ++ run.units) run.entry run.built
  /-- the linked objects are the C units', the units' and the reactor's -/
  objects : link.objects = (run.cUnits ++ run.units).map (·.object) ++ [linux.stub]
  /-- the link is asked for the reactor's entry on the target's machine -/
  opts :
    link.opts =
      { entry := "_start", machine := L.textLayout.machine, cSymbols := run.built.cSymbols }
  /-- the image is the build's -/
  image : link.image = run.built.image
  /-- the loader is configured as the run's -/
  config : link.config = run.config
  /-- the loaded state is the run's -/
  loaded : link.loaded = run.loaded
  /-- the program's compiles -/
  compiles : Steps L.toolchain run.units steps
  /-- no two units declare a symbol -/
  distinct : (declaredSymbols (run.cUnits ++ run.units)).Nodup
  /-- the C units declare nothing -/
  cDeclare : ∀ c ∈ run.cUnits, c.interface.exports = []
  /-- width bits match wordBits -/
  hbits : L.width.bits = L.wordBits
  /-- segment upper bound is strictly below `2^L.wordBits` -/
  bound_lt :
    (match L.textLayout.machine.width with
      | .w32 => 2 ^ 32 - 1
      | .w64 => 2 ^ 47) <
      2 ^ L.wordBits

namespace RunLink

variable {L : LinkTarget} {run : HeadlineRun} {steps : List CompileStep}

/-- The program a run links: its machine, the code of the loaded image, the addresses of the
exports, and the signatures, stacks and costs of the units' declarations, where a symbol no unit
declares, a C function, may use the stack of its return address. -/
@[expose]
public def program (link : RunLink L run steps) : ProgramCode L where
  hbits := link.hbits
  env := run.env L
  code := link.link.textCode
  symbolAddr := link.link.symbolAddr
  symbolStack sym :=
    ((Core.Decl.find? (CompiledUnit.exports run.units) sym).map (·.stack)).getD Driver.cStack
  symbolCost sym := (Core.Decl.find? (CompiledUnit.exports run.units) sym).bind Core.Decl.bound
  symbolSized sym := (Core.Decl.find? (CompiledUnit.exports run.units) sym).bind (·.sizeCost)
  sigs sym := (Core.Decl.find? (CompiledUnit.exports run.units) sym).map (·.sig)
  core := run.meaning run.oracle

/-- The C units declare nothing, so the declarations of the linked units are the units'. -/
theorem exports_eq (link : RunLink L run steps) :
    CompiledUnit.exports (run.cUnits ++ run.units) = CompiledUnit.exports run.units := by
  simp only [CompiledUnit.exports, List.flatMap_append]
  rw [List.flatMap_eq_nil_iff.mpr link.cDeclare, List.nil_append]

/-- A declaration of a unit is the one its symbol finds, because no two units declare a symbol. -/
theorem find_decl (link : RunLink L run steps) {decl : Core.Decl}
    (member : decl ∈ CompiledUnit.exports run.units) :
    Core.Decl.find? (CompiledUnit.exports run.units) decl.name = some decl := by
  have distinct := link.distinct
  rw [declaredSymbols, link.exports_eq] at distinct
  exact find?_key (key := Core.Decl.name) distinct member fun other => by simp

/-- The address of a symbol in the program is the one `Build.cAddress` reads from the build. -/
theorem symbolAddr_eq (link : RunLink L run steps) (sym : String) :
    link.program.symbolAddr sym = run.built.cAddress L.toolchain run.config sym := by
  have resolved := link.link.resolved
  rw [link.opts, link.objects, ← link.linux.objects] at resolved
  simp only [program, LoadedLink.symbolAddr, LoadedLink.bias, Build.cAddress, ObjectFormat.elf,
    symbolAddress, symbolExports, exportAddress, link.image, link.config]
  rw [show
      Linker.imageLayout run.built.objects
          { entry := L.toolchain.entrySymbol, cSymbols := run.built.cSymbols } =
        Linker.imageLayout run.built.objects
          { entry := "_start", machine := L.textLayout.machine, cSymbols := run.built.cSymbols }
      from rfl]
  have sameFind : (fun ex : Export => ex.name == sym) = fun ex => decide (ex.name = sym) := rfl
  cases found : List.find? (fun ex => decide (ex.name = sym)) link.link.resolution.exports <;>
    simp [LinkOptions.cExports] at resolved ⊢ <;>
    simp [resolved, Except.toOption, sameFind, found, Nat.add_comm]

variable {link : RunLink L run steps}

/-- The program's code is placed in the loaded memory, on the run's machine. -/
public theorem codeIn (link : RunLink L run steps) (linked : run.CLinked L) :
    L.CodeIn (run.env L) run.loaded.memory link.program.code := by
  have placed :=
    link.link.textCode_in (L := L) (env := run.env L)
      (by
        rw [link.loaded]
        exact linked.executable)
      (by
        rw [link.opts]
        exact link.bound_lt)
  rw [link.loaded] at placed
  exact placed

/-- Proof-only outcome of placing a function from a unit's object inside `link.program`. -/
private structure FnCodePlaced (link : RunLink L run steps) (fn : PlacedFn) (addr : Nat)
    (bytes : List UInt8) : Prop where
  /-- the symbol resolves to `addr` -/
  symbol : link.program.symbolAddr fn.name = some addr
  /-- `addr` is aligned to `L.codeAlign` -/
  aligned : L.codeAlign ∣ addr
  /-- `patchedBytes` yields `bytes` -/
  patched : Backend.patchedBytes (link.program.placementAt addr) fn.asm = some bytes
  /-- the piece is in `link.program.code` -/
  piece : ⟨addr, bytes⟩ ∈ link.program.code

/-- The code of every function of a unit's object, at its symbol's address. -/
private theorem fn_code (proved : L.Facts) {index : Nat} {step : CompileStep} :
    steps[index]? = some step →
      ∀ {fn : PlacedFn},
        FnPlaced L.textLayout step.unit.object fn →
          (∀ reloc ∈ fn.asm.relocs,
            reloc.kind.isAbsolute = false ∧
              reloc.offset + fieldWidth reloc.kind ≤ fn.asm.bytes.length) →
          ∃ addr bytes, FnCodePlaced link fn addr bytes := by
  intro found fn placed relocsOk
  have unitFound : (run.cUnits ++ run.units)[run.cUnits.length + index]? = some step.unit := by
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, link.compiles.units]
    simp [found]
  have objectFound : link.link.objects[run.cUnits.length + index]? = some step.unit.object := by
    rw [link.objects,
      List.getElem?_append_left (by simpa using (List.getElem?_eq_some_iff.mp unitFound).1),
      List.getElem?_map, unitFound]
    rfl
  obtain ⟨addr, bytes, here⟩ :=
    link.link.fn_placed objectFound placed relocsOk proved.fnAlign_pos proved.fnAlign_dvd_page
  exact
    ⟨addr, bytes,
      ⟨here.symbol, Nat.dvd_trans proved.codeAlign_dvd here.aligned, here.patched _ rfl rfl,
        here.piece⟩⟩

/-- **The link places each module as `UnitPlaced` says**: each function of its object at its
symbol's address by `fn_placed`, where no C entry sits, because the function's symbol is one the
unit declares, and each declaration of the unit and of the compile is the one its symbol finds, by
`find_decl`. -/
theorem unitPlaced (proved : L.Facts) (linked : run.CLinked L) {index : Nat} {step : CompileStep}
    (found : steps[index]? = some step) : UnitPlaced link.program step := by
  have after := link.compiles.compile index step found
  have stepUnit : step.unit ∈ run.units := by
    rw [link.compiles.units]
    exact List.mem_map_of_mem (List.mem_of_getElem? found)
  refine
    ⟨fun parts partsOk allocated member => ?_, fun decl member => ?_, by
      rw [show link.program.env = run.env L from rfl, linked.syscalls]⟩
  · obtain ⟨parts', stepFacts⟩ := after.compiles.facts
    have partsOk' := stepFacts.partsOk
    rw [partsOk] at partsOk'
    cases partsOk'
    obtain ⟨instrs, asm, hem⟩ := emitModule_fn proved stepFacts.facts.emitted member
    have selected := hem.selected
    have assembled := hem.rest.1
    obtain ⟨fn, hmatch⟩ := hem.rest.2
    have named := hmatch.nameEq
    have asmEq := hmatch.rest.1
    have placed := hmatch.rest.2
    subst asmEq
    rw [← stepFacts.object] at placed
    obtain ⟨addr, bytes, hcode⟩ := fn_code proved found placed (proved.relocs instrs _ assembled)
    -- the function's symbol is one its unit declares, so no C entry is at its address
    have defined : fn.name ∈ step.unit.object.definedGlobals :=
      List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨placed.symbol, by simp⟩, rfl⟩
    obtain ⟨decl, declMember, declName⟩ := Driver.checkDefines_mem stepFacts.defines _ defined
    have declared : fn.name ∈ declaredSymbols (run.cUnits ++ run.units) := by
      rw [declaredSymbols, link.exports_eq, ← declName]
      exact List.mem_map_of_mem (List.mem_flatMap.mpr ⟨step.unit, stepUnit, declMember⟩)
    have below : addr < 2 ^ L.wordBits :=
      Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (link.codeIn linked _ hcode.piece).noWrap
    have noC :=
      linked.apart _ declared addr
        (by
          rw [← link.symbolAddr_eq]
          exact hcode.symbol)
        below
    have symAt : link.program.symbolAddr allocated.name = some addr := by
      rw [← named]
      exact hcode.symbol
    exact
      ⟨addr, symAt, noC, instrs, fn.asm, bytes, selected, assembled,
        Nat.mod_eq_zero_of_dvd hcode.aligned,
        (proved.patch_eq instrs _ _ assembled).trans hcode.patched, hcode.piece⟩
  · have exported : decl ∈ CompiledUnit.exports run.units := by
      rcases List.mem_append.mp member with own | imported
      · exact List.mem_flatMap.mpr ⟨step.unit, stepUnit, own⟩
      · obtain ⟨unit, unitMem, declMem⟩ := List.mem_flatMap.mp (after.imports decl imported)
        rw [link.compiles.units]
        exact
          List.mem_flatMap.mpr
            ⟨unit, ((List.take_sublist index steps).map _).subset unitMem, declMem⟩
    simp [program, link.find_decl exported]

/-- A symbol a unit declares of a function that is not generic names a function of a compile's
module, which the program places. -/
theorem decl_placed (proved : L.Facts) (linked : run.CLinked L) {decl : Core.Decl}
    (member : decl ∈ CompiledUnit.exports run.units) (plain : decl.generic = none) :
    (∃ step ∈ steps, ∃ f ∈ step.module.fns, f.name = decl.name ∧ f.params.isEmpty = true) ∧
      ∃ addr, link.program.symbolAddr decl.name = some addr := by
  obtain ⟨unit, unitMem, declMem⟩ := List.mem_flatMap.mp member
  rw [link.compiles.units] at unitMem
  obtain ⟨step, stepMem, rfl⟩ := List.mem_map.mp unitMem
  obtain ⟨index, found⟩ := List.getElem?_of_mem stepMem
  obtain ⟨parts, stepFacts⟩ := (link.compiles.compile index step found).compiles.facts
  -- the declaration is the unit's at a position, of the module's function there
  obtain ⟨position, declAt⟩ := List.getElem?_of_mem declMem
  obtain ⟨f, fFound, concrete⟩ := stepFacts.generic position decl declAt plain
  have fName : f.name = decl.name := by
    have := congrArg (·[position]?) stepFacts.names
    simpa [declAt, fFound] using this.symm
  refine ⟨⟨step, stepMem, f, List.mem_of_getElem? fFound, fName, concrete⟩, ?_⟩
  -- the compile gives the function code, which the program places
  obtain ⟨compiled, _, restDecl⟩ := stepFacts.declared position f fFound concrete
  obtain ⟨_, compiledOk, -⟩ := restDecl
  have allocated := (Driver.compiledFn_facts compiledOk).allocated
  obtain ⟨addr, symbolIs, -⟩ :=
    (link.unitPlaced proved linked found).code parts stepFacts.partsOk compiled.allocated
      (List.mem_of_find?_eq_some allocated)
  have sameName := List.find?_some allocated
  simp only [decide_eq_true_eq] at sameName
  rw [sameName, fName] at symbolIs
  exact ⟨addr, symbolIs⟩

end RunLink

/-- Assemble a `RunLink` from the ELF linking and loading assumptions of a run. -/
private theorem runLink_of {L : LinkTarget} (proved : L.Facts) {run : HeadlineRun}
    (assumptions : run.Assumptions L.target) {steps : List CompileStep}
    (compiles : Steps L.toolchain run.units steps) : Nonempty (RunLink L run steps) := by
  obtain ⟨linux⟩ := linkUnits_linux assumptions.links
  have okLink := link_ok ⟨_, _, _, linux.linked⟩
  obtain ⟨-, resolution, restOk⟩ := okLink
  have resolved := restOk.1
  have loads := assumptions.loads
  rw [linux.executable] at loads
  have formatLinked :
    (ObjectFormat.elf L.textLayout.machine).link
        ((run.cUnits ++ run.units).map (·.object) ++ [linux.stub])
        { entry := "_start", cSymbols := run.built.cSymbols } =
      .ok run.built.image := by
    simp only [ObjectFormat.elf, bind, Except.bind]
    rw [show
        ({ ({ entry := "_start", cSymbols := run.built.cSymbols } : LinkOptions) with
              machine := L.textLayout.machine } :
            LinkOptions) =
          { entry := "_start", machine := L.textLayout.machine, cSymbols := run.built.cSymbols }
        from rfl,
      linux.linked]
    simp [linux.fits, pure, Except.pure]
  have state :=
    (ObjectFormat.elf_verified L.textLayout.machine).loadLinked _ _ _ formatLinked _ _ loads
  obtain ⟨disjoint, sized⟩ := Elf.load_mappings (machine := L.textLayout.machine) loads
  exact
    ⟨{  link :=
          { objects := _, opts := _, image := run.built.image, resolution, config := run.config,
            loaded := run.loaded, linked := linux.linked, resolved, state, disjoint, sized,
            biasAligned := Elf.load_bias_aligned loads }
        linux, objects := rfl, opts := rfl, image := rfl, config := rfl, loaded := rfl, compiles,
        distinct := (linkUnits_symbols assumptions.links).1, cDeclare := assumptions.cDeclare,
        hbits := L.width_bits proved.wordBits_eq, bound_lt := proved.mappingBound_lt }⟩

/-- Reactor stub placement witness inside a `RunLink`. This is a mix: the first three fields are
data, the rest proofs. -/
private structure StubPlacement {L : LinkTarget} {run : HeadlineRun} {steps : List CompileStep}
    (link : RunLink L run steps) where
  /-- where the reactor sits -/
  placement : Placement
  /-- the assembled reactor -/
  asm : Backend.AsmOut
  /-- its patched bytes -/
  bytes : List UInt8
  /-- the reactor assembles -/
  assembled : L.assemble (L.reactorInstrs (run.stub L.width)) = .ok asm
  /-- the address is aligned -/
  aligned : placement.codeBase % L.codeAlign = 0
  /-- the calls are patched -/
  patched : L.patch placement asm = some bytes
  /-- the bytes sit in the program's code -/
  piece : ⟨placement.codeBase, bytes⟩ ∈ placement.code
  /-- the first instruction is the entry -/
  start :
    Backend.SelTarget.codeAddr placement asm 0 L.wordBits = BitVec.ofNat L.wordBits run.loaded.entry
  /-- placement sees the program's code -/
  code : placement.code = link.program.code
  /-- placement sees the program's symbols -/
  symbols : placement.symbolAddr = link.program.symbolAddr

/-- Extract the placed reactor stub from a `RunLink`. -/
private theorem stubPlacement_of {L : LinkTarget} (proved : L.Facts) {run : HeadlineRun}
    {steps : List CompileStep} (link : RunLink L run steps) : Nonempty (StubPlacement link) := by
  have okLink := link_ok ⟨_, _, _, link.linux.linked⟩
  obtain ⟨-, resolution', restOk⟩ := okLink
  obtain ⟨resolved', _, restOk⟩ := restOk
  obtain ⟨-, start, restOk⟩ := restOk
  obtain ⟨startFound, -, restOk⟩ := restOk
  have entryIs := restOk.1
  have sameRes : resolution' = link.link.resolution := by
    have hres := link.link.resolved
    rw [link.opts, link.objects] at hres
    exact Except.ok.inj (resolved'.symm.trans hres)
  subst sameRes
  have stubOk := link.linux.stubOk
  simp only [Bytes.bind_eq_ok, Bytes.ite_eq_ok, Bytes.throw_eq_ok, false_and, exists_false,
    and_false, false_or] at stubOk
  obtain ⟨-, asm, restStub⟩ := stubOk
  obtain ⟨assembled, placedOk⟩ := restStub
  obtain ⟨fn, hmatch⟩ :=
    placeObject_fn_of proved placedOk (by simpa using ⟨_, assembled⟩) List.mem_cons_self
  have named := hmatch.nameEq
  have asmEq := hmatch.rest.1
  have placed := hmatch.rest.2
  subst asmEq
  have stubFound : link.link.objects[(run.cUnits ++ run.units).length]? = some link.linux.stub := by
    rw [link.objects]
    simp
  obtain ⟨addr, bytes, here⟩ :=
    link.link.fn_placed stubFound placed (proved.relocs _ _ assembled) proved.fnAlign_pos
      proved.fnAlign_dvd_page
  have symbolIs := here.symbol
  simp only [LoadedLink.symbolAddr, named, Option.map_eq_some_iff] at symbolIs
  obtain ⟨start', startFound', rfl⟩ := symbolIs
  rw [startFound] at startFound'
  cases startFound'
  have entryAt : run.loaded.entry = link.link.bias + start.addr := by
    rw [← link.loaded, LoadedLink.loaded_eq, link.image]
    exact congrArg (link.link.bias + ·) entryIs
  exact
    ⟨{  placement := link.program.placementAt (link.link.bias + start.addr)
        asm := fn.asm
        bytes := bytes
        assembled := assembled
        aligned := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans proved.codeAlign_dvd here.aligned)
        patched := (proved.patch_eq _ _ _ assembled).trans (here.patched _ rfl rfl)
        piece := here.piece
        start := by
          simp only [Backend.SelTarget.codeAddr, proved.offset_zero _ _ assembled, Nat.add_zero,
            entryAt]
        code := rfl
        symbols := rfl }⟩

/-- Entry-point placement, signature, and stack-bound facts for `init` and `step`. -/
private theorem programBuilt_entries {L : LinkTarget} (proved : L.Facts) {run : HeadlineRun}
    {steps : List CompileStep} (assumptions : run.Assumptions L.target) :
    run.CLinked L →
      ∀ (link : RunLink L run steps) (sym : String),
        sym = run.entry.init ∨ sym = run.entry.step →
          (∃ step ∈ steps, ∃ f ∈ step.module.fns, f.name = sym ∧ f.params.isEmpty = true) ∧
            (∃ addr, link.program.symbolAddr sym = some addr) ∧
            link.program.sigs sym = some run.entry.reactorSig ∧
            L.stubStack (run.rootBytes L.width) + link.program.symbolStack sym ≤
              run.config.stackSize ∧
            ∀ bound,
              run.built.stackBound = some bound →
                L.stubStack (run.rootBytes L.width) + link.program.symbolStack sym ≤ bound := by
  intro linked link sym isEntry
  have initFound := link.linux.initFound
  have stepFound := link.linux.stepFound
  rw [link.exports_eq] at initFound stepFound
  obtain ⟨decl, found, restDecl⟩ :
    ∃ decl,
      Core.Decl.find? (CompiledUnit.exports run.units) sym = some decl ∧
        decl.sig = run.entry.reactorSig ∧
        decl.stack ≤ max link.linux.init.stack link.linux.step.stack ∧ decl.generic = none :=
    by
    rcases isEntry with rfl | rfl
    · exact ⟨_, initFound, link.linux.initSig, Nat.le_max_left _ _, link.linux.initPlain⟩
    · exact ⟨_, stepFound, link.linux.stepSig, Nat.le_max_right _ _, link.linux.stepPlain⟩
  obtain ⟨sig, stackLe, plain⟩ := restDecl
  have named : decl.name = sym := by simpa using List.find?_some found
  obtain ⟨fnIn, addrIn⟩ := link.decl_placed proved linked (List.mem_of_find?_eq_some found) plain
  rw [named] at fnIn addrIn
  have codeStack := link.linux.codeStack
  have fits := assumptions.stackFits
  simp only [RunLink.program, found, Option.map_some, Option.getD_some]
  refine ⟨fnIn, addrIn, by rw [sig], ?_, fun bound isBound => ?_⟩
  · simp only [HeadlineRun.rootBytes]
    omega
  · rw [link.linux.stackBound bound isBound, codeStack]
    simp only [HeadlineRun.rootBytes]
    omega

/-- Step-bound facts for `init` and `step` in a `RunLink`. -/
private theorem programBuilt_steps {L : LinkTarget} {run : HeadlineRun} {steps : List CompileStep}
    (link : RunLink L run steps) :
    (∀ bound,
        run.built.stepBound = some bound →
          ∃ cost,
            link.program.symbolCost run.entry.init = some cost ∧
              (L.stubSteps (run.rootBytes L.width)).1 + cost ≤ bound) ∧
      (∀ bound,
        run.built.stepBound = some bound →
          ∃ cost,
            link.program.symbolCost run.entry.step = some cost ∧
              (L.stubSteps (run.rootBytes L.width)).2 + cost ≤ bound) := by
  have initFound := link.linux.initFound
  have stepFound := link.linux.stepFound
  rw [link.exports_eq] at initFound stepFound
  refine ⟨?_, ?_⟩
  · intro bound isBound
    obtain ⟨initBounded, stepBounded, restStep⟩ := link.linux.stepBound bound isBound
    obtain ⟨initConst, stepConst, rfl⟩ := restStep
    have hpow :=
      le_powerOfTwoAbove
        (max ((L.stubSteps (run.entry.root.size L.width)).1 + link.linux.init.cost.const)
          ((L.stubSteps (run.entry.root.size L.width)).2 + link.linux.step.cost.const))
    refine
      ⟨link.linux.init.cost.const, by
        simp [RunLink.program, initFound, Core.Decl.bound, initBounded, initConst], ?_⟩
    simp only [HeadlineRun.rootBytes]
    omega
  · intro bound isBound
    obtain ⟨initBounded, stepBounded, restStep⟩ := link.linux.stepBound bound isBound
    obtain ⟨initConst, stepConst, rfl⟩ := restStep
    have hpow :=
      le_powerOfTwoAbove
        (max ((L.stubSteps (run.entry.root.size L.width)).1 + link.linux.init.cost.const)
          ((L.stubSteps (run.entry.root.size L.width)).2 + link.linux.step.cost.const))
    refine
      ⟨link.linux.step.cost.const, by
        simp [RunLink.program, stepFound, Core.Decl.bound, stepBounded, stepConst], ?_⟩
    simp only [HeadlineRun.rootBytes]
    omega

/-- **The link and the loader give every run of a linked program what `ProgramBuilt` lists.** The
link of a Linux target links the C units' objects, the units' and the reactor's, `linkUnits_linux`,
and the loader starts the image in its state, by `elf_verified`, so `fn_placed` places each function
of each unit's object and the reactor's code at their symbols' addresses, the reactor's at the entry
symbol, which is the loader's entry. The stacks of `init` and `step` are within the code's stack,
which fits the loader's stack region, and within the stack bound when there is one. -/
public theorem programBuilt {L : LinkTarget} (proved : L.Facts) {run : HeadlineRun}
    (assumptions : run.Assumptions L.target) (linked : run.CLinked L) :
    ∀ {steps : List CompileStep},
      Steps L.toolchain run.units steps → Nonempty (ProgramBuilt L run steps) := by
  intro steps compiles
  obtain ⟨link⟩ := runLink_of proved assumptions compiles
  obtain ⟨stub⟩ := stubPlacement_of proved link
  have hSteps := programBuilt_steps link
  refine
    ⟨{  program := link.program
        env := rfl
        core := rfl
        units := fun step member =>
          link.unitPlaced proved linked (List.getElem?_of_mem member).choose_spec
        placement := stub.placement
        asm := stub.asm
        bytes := stub.bytes
        assembled := stub.assembled
        aligned := stub.aligned
        patched := stub.patched
        piece := stub.piece
        start := stub.start
        code := stub.code
        symbols := stub.symbols
        codeIn := link.codeIn linked
        addrs := link.symbolAddr_eq
        cStack := fun sym absent => by
          have none : Core.Decl.find? (CompiledUnit.exports run.units) sym = none :=
            List.find?_eq_none.mpr fun decl member named =>
              absent <| by
                rw [← show decl.name = sym by simpa using named]
                exact List.mem_map_of_mem (f := Core.Decl.name) member
          simp [RunLink.program, none]
        entries := programBuilt_entries proved assumptions linked link
        initSteps := hSteps.1
        stepSteps := hSteps.2 }⟩

end Millipede.Link
