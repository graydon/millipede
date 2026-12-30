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
  /-- the placed function has assembly `asm` -/
  asmEq : fn.asm = asm
  /-- the function is placed in `obj` -/
  placed : FnPlaced layout obj fn

/-- An object built by `placeObject` from target-assembled functions. This is a mix: the first
three fields are data, and the last two are proof-only evidence. -/
public structure AssembledObject (L : LinkTarget) where
  /-- the assembled functions placed in the object -/
  assembled : List (String × Backend.AsmOut)
  /-- the external symbol names referenced by the object -/
  externs : List String
  /-- the resulting object file -/
  obj : Obj.Object
  /-- `placeObject` succeeded with `obj` -/
  placed : placeObject L.textLayout assembled externs = .ok obj
  /-- every function in `assembled` came from `L.assemble` -/
  assembledOk : ∀ item ∈ assembled, ∃ instrs, L.assemble instrs = .ok item.2

/-- An object of assembled functions holds each of them as `FnPlaced` says, when the target's
assembled code has relocations that fit it. -/
public theorem placeObject_fn_of {L : LinkTarget} (proved : L.Facts) (built : AssembledObject L)
    {name : String} {asm : Backend.AsmOut} (member : (name, asm) ∈ built.assembled) :
    ∃ fn : PlacedFn, PlacedFnMatches L.textLayout built.obj name asm fn := by
  obtain ⟨fn, hFn⟩ :=
    Backend.placeObject_fn (ctx := ⟨L.textLayout, built.assembled, built.externs, built.obj⟩)
      ⟨built.placed, proved.fnAlign_pos, fun item itemMem reloc relocMem => by
        obtain ⟨instrs, assembled⟩ := built.assembledOk item itemMem
        exact (proved.relocs instrs _ assembled reloc relocMem).2⟩
      member
  exact ⟨fn, hFn.nameEq, hFn.asmEq, hFn.placed⟩

/-- Proof-only evidence that an emitted module object contains the selected, assembled, and placed
code of `f`. -/
public structure EmittedFnFacts (L : LinkTarget) (obj : Obj.Object) (f : Lin.Fn (Lin.Loc L.Reg))
    (instrs : List L.Instr) (asm : Backend.AsmOut) : Prop where
  /-- selection produces `instrs` -/
  selected : L.kit.select f = .ok instrs
  /-- assembly produces `asm` -/
  assembled : L.assemble instrs = .ok asm
  /-- the object places a matching `PlacedFn` -/
  placed : ∃ fn : PlacedFn, PlacedFnMatches L.textLayout obj f.name asm fn

/-- An emitted linear module together with the object produced by `L.toolchain.emit`. This is a
mix: `mod` and `obj` are data, and `emitted` is proof-only evidence. -/
public structure EmittedModule (L : LinkTarget) where
  /-- the register-allocated linear module -/
  mod : Lin.Module (Lin.Loc L.Reg)
  /-- the emitted object file -/
  obj : Obj.Object
  /-- proof that `L.toolchain.emit` produced `obj` -/
  emitted : L.toolchain.emit mod = .ok obj

/-- The object of a module holds each of its functions, selected and assembled, as `FnPlaced`
says. -/
public theorem emitModule_fn {L : LinkTarget} (proved : L.Facts) (emitted : EmittedModule L)
    {f : Lin.Fn (Lin.Loc L.Reg)} (member : f ∈ emitted.mod.fns) :
    ∃ (instrs : List L.Instr) (asm : Backend.AsmOut),
      EmittedFnFacts L emitted.obj f instrs asm := by
  have hEmitted := emitted.emitted
  simp only [Backend.emitModule, Bytes.bind_eq_ok, Bytes.ite_eq_ok, Bytes.throw_eq_ok, false_and,
    exists_false, and_false, false_or] at hEmitted
  obtain ⟨assembled, assembledOk, hPlaced⟩ := hEmitted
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
  obtain ⟨instrs, selected, hItem⟩ := each itemOk
  obtain ⟨fn, hmatch⟩ :=
    placeObject_fn_of proved
      ⟨assembled, _, emitted.obj, hPlaced.2, fun other otherMem =>
        let ⟨_, _, gOk⟩ := mapM_ok_result assembledOk other otherMem
        let ⟨instrs, hEach⟩ := each gOk
        ⟨instrs, hEach.2.1⟩⟩
      (by simpa using itemMem)
  exact
    ⟨instrs, item.2, selected, hItem.1, fn, hmatch.nameEq.trans hItem.2, hmatch.asmEq,
      hmatch.placed⟩

/-- Inputs for shifting a relative relocation field by a load bias. This is data. -/
private structure RelocShiftArgs where
  /-- relocation kind -/
  kind : Obj.RelocKind
  /-- load bias added to both target and place -/
  bias : Nat
  /-- target address -/
  target : Nat
  /-- relocation site address -/
  place : Nat
  /-- relocation addend -/
  addend : Int
  /-- position-independent flag for the moved image -/
  piMoved : Bool
  /-- position-independent flag for the unmoved image -/
  pi : Bool
  /-- computed relocation field bytes -/
  field : List UInt8

/-- The field of a relative relocation written for an image moved by the load bias is the field
written for the unmoved image, because it depends on the difference of two addresses. -/
theorem relocField_shift (a : RelocShiftArgs) (relative : a.kind.isAbsolute = false)
    (written :
      relocField { kind := a.kind, target := a.target, place := a.place, addend := a.addend } a.pi =
        .ok a.field) :
    relocField
        { kind := a.kind, target := a.bias + a.target, place := a.bias + a.place,
          addend := a.addend }
        a.piMoved =
      .ok a.field := by
  have same :
    ((a.bias + a.target : Nat) : Int) + a.addend - ((a.bias + a.place : Nat) : Int) =
      (a.target : Int) + a.addend - a.place := by
    push_cast
    omega
  cases hKind : a.kind with
  | abs32
  | abs64 =>
    rw [hKind] at relative
    exact Bool.noConfusion relative
  | _ =>
    simp only [relocField, hKind] at written ⊢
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
    obtain ⟨middle, middleOk, hSrc⟩ := sourced
    obtain ⟨_, tailSrcOk, rfl⟩ := hSrc
    simp only [List.mapM_cons, Bytes.bind_eq_ok, pure, Except.pure, Except.ok.injEq] at fixed
    obtain ⟨fix, fixOk, hFix⟩ := fixed
    obtain ⟨_, tailFixOk, rfl⟩ := hFix
    obtain ⟨moved, shifted, patched⟩ := each item List.mem_cons_self middle fix middleOk fixOk
    simp only [List.foldlM_cons, patched, List.filterMap_cons, shifted, patchAll]
    exact
      foldlM_patchAll _ (fun other member => each other (List.mem_cons_of_mem _ member)) tailSrcOk
        tailFixOk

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

/-- Named witness unpacking `Linker.link_ok`. This is data and proof-only evidence bundled
together. -/
structure LinkOkOut (objects : List Obj.Object) (opts : LinkOptions) (image : Image) where
  /-- input objects satisfy `checkObjects` -/
  checked : checkObjects 0 objects = .ok ()
  /-- resolved symbol table -/
  resolution : Resolution
  /-- `resolve` produces `resolution` -/
  resolved : resolve (imageLayout objects opts) 0 opts.cExports objects = .ok resolution
  /-- entry export record -/
  start : Export
  /-- entry export is found in `resolution.exports` -/
  startFound : (resolution.exports.find? fun ex => decide (ex.name = opts.entry)) = some start
  /-- image entry equals `start.addr` -/
  entryIs : image.entry = start.addr
  /-- image has no dynamic imports -/
  noImports : image.imports = []

/-- `Linker.link_spec` unpacks into a named `LinkOkOut` record. -/
theorem unpack_link_ok {objects : List Obj.Object} {opts : LinkOptions} {image : Image}
    (linked : link objects opts = .ok image) : Nonempty (LinkOkOut objects opts image) := by
  obtain ⟨data, spec⟩ := link_spec ⟨objects, opts, image, linked⟩
  exact
    ⟨⟨spec.checked, data.resolution, spec.resolved, data.entryExport, spec.entryFound,
        spec.imageEntry, spec.noImports⟩⟩

/-- The loader maps each segment of the image at the bias, over the background, and the stack. -/
public theorem loaded_eq :
    l.loaded =
      Loaded.ofSegments l.config (l.image.segments.map (imageMapping l.bias))
        (l.bias + l.image.entry) := by
  obtain ⟨ok⟩ := unpack_link_ok l.linked
  rw [l.state, Loaded.ofImage_of_imports ok.noImports]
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
  obtain ⟨seg, segInfo, hLow⟩ := member
  obtain ⟨segMem, text⟩ := segInfo
  obtain ⟨low, lowLt, hCnt⟩ := hLow
  obtain ⟨count, countLt, rfl⟩ := hCnt
  obtain ⟨mapped, covers, hSeg⟩ := segment_mapped segMem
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
    exact hSeg.2 inside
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
      obtain ⟨region, regionMem, hReg⟩ := writes 0 (by omega)
      have same :=
        regions_eq disjoint regionMem
          (List.mem_map_of_mem (List.mem_append_left _ (List.mem_map_of_mem segMem))) hReg.2
          (by simpa using contains i lt)
      simp [same, imageMapping, text] at hReg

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

/-- Named witness unpacking `Linker.link_section`. This is data and proof-only evidence bundled
together. -/
private structure LinkSectionOut (l : LoadedLink) (run : KindRun) (sec : Linker.Placed) where
  /-- image segment holding `sec` -/
  segment : Segment
  /-- `segment` belongs to `l.image.segments` -/
  segMem : segment ∈ l.image.segments
  /-- `segment` has kind `run.kind` -/
  segKind : segment.kind = run.kind
  /-- `segment.vaddr` is at most `sec.addr` -/
  segBelow : segment.vaddr ≤ sec.addr
  /-- patched section bytes -/
  bytes : List UInt8
  /-- `bytes` satisfies `SectionLinked` -/
  linked : SectionLinked ⟨l.opts, l.objects, l.resolution⟩ sec bytes
  /-- `sec` fits inside `segment` -/
  segFits : sec.addr + bytes.length ≤ segment.vaddr + segment.bytes.length
  /-- `segment` holds `bytes` at `sec.addr - segment.vaddr` -/
  slice : (segment.bytes.drop (sec.addr - segment.vaddr)).take bytes.length = bytes

/-- `Linker.link_section_spec` unpacks into a named `LinkSectionOut` record. -/
private theorem unpack_link_section {run : KindRun} {sec : Linker.Placed}
    (runMem : run ∈ imageLayout l.objects l.opts) (notBss : run.kind ≠ .bss)
    (inRun : sec ∈ run.placed) : Nonempty (LinkSectionOut l run sec) := by
  obtain ⟨data, out⟩ := link_section_spec ⟨_, _, _, l.linked⟩ runMem notBss inRun
  have hres : data.resolution = l.resolution := Except.ok.inj (out.resolved.symm.trans l.resolved)
  have hlinked := out.sectionLinked
  rw [hres] at hlinked
  exact
    ⟨{ segment := data.segment, segMem := out.segMem, segKind := out.kindEq,
       segBelow := out.vaddrLe, bytes := data.bytes, linked := hlinked, segFits := out.endLe,
       slice := out.sliceEq }⟩

/-- A `PlacedFn` in a `LoadedLink` object has a `FnSectionWitness` linking its export, placed
section, and image segment. -/
private theorem fn_section_witness {layout : Backend.TextLayout} {position : Nat} {obj : Obj.Object}
    {fn : PlacedFn} (found : l.objects[position]? = some obj) (placed : FnPlaced layout obj fn) :
    Nonempty (FnSectionWitness l layout position obj fn) := by
  obtain ⟨text, sections, hText⟩ := placed.text
  obtain ⟨index, symFound⟩ := List.getElem?_of_mem placed.symbol
  obtain ⟨ex, hEx⟩ := resolve_find l.resolved found symFound rfl
  have exFound := hEx.found
  obtain ⟨base, baseIs, exIs⟩ := hEx.ofDef _ rfl
  simp only [Nat.zero_add, sectionAddress, Option.map_eq_some_iff] at baseIs
  obtain ⟨sec, secFound, rfl⟩ := baseIs
  have secIs := List.find?_some secFound
  simp only [Bool.and_eq_true, decide_eq_true_eq] at secIs
  obtain ⟨run, runMem, inRun⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some secFound)
  obtain ⟨ok⟩ := unpack_link_ok l.linked
  obtain ⟨-, kindIs⟩ := layoutRuns_runPlaced ok.checked run runMem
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
  obtain ⟨ls⟩ :=
    unpack_link_section (l := l) runMem
      (by
        rw [isText]
        decide)
      inRun
  exact
    ⟨{ text, ex, sec, run, segment := ls.segment, bytes := ls.bytes, fnFits := hText.1,
       fnBytes := hText.2, exFound, exIs, secObj := secIs.1, secIdx := secIs.2,
       secIsText := secAt.symm, runMem, inRun, isText, segMem := ls.segMem, segKind := ls.segKind,
       segBelow := ls.segBelow, linked := ls.linked, segFits := ls.segFits, slice := ls.slice }⟩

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

/-- Inputs for checking that relocations outside `fn`'s window produce fixes outside that window.
This is data and proof-only evidence bundled together. -/
private structure OutsideFixesCtx (l : LoadedLink) where
  /-- placed section -/
  sec : Linker.Placed
  /-- placed function -/
  fn : PlacedFn
  /-- relocations before `fn` -/
  before : List Obj.Reloc
  /-- relocations after `fn` -/
  after : List Obj.Reloc
  /-- fixes computed from `before` -/
  fixesBefore : List Fix
  /-- fixes computed from `after` -/
  fixesAfter : List Fix
  /-- `relocFix` succeeds on `before` -/
  beforeOk :
    before.mapM (relocFix (PatchContext.sectionPatch ⟨l.opts, l.objects, l.resolution⟩ sec)) =
      .ok fixesBefore
  /-- `relocFix` succeeds on `after` -/
  afterOk :
    after.mapM (relocFix (PatchContext.sectionPatch ⟨l.opts, l.objects, l.resolution⟩ sec)) =
      .ok fixesAfter
  /-- every relocation in `before ++ after` lies outside `fn`'s window -/
  outside :
    ∀ reloc ∈ before ++ after,
      reloc.offset + fieldWidth reloc.kind ≤ fn.offset ∨
        fn.offset + fn.asm.bytes.length ≤ reloc.offset

/-- Partitioning a section's fixes into those inside `fn`'s window and those outside it. -/
private theorem fn_fixes_outside (ctx : OutsideFixesCtx l) :
    ∀ fix ∈ ctx.fixesBefore ++ ctx.fixesAfter,
      (fix.offset + fix.field.length ≤ ctx.fn.offset ∨
          ctx.fn.offset + ctx.fn.asm.bytes.length ≤ fix.offset) ∧
        0 < fix.field.length := by
  intro fix member
  obtain ⟨reloc, relocMem, fixed⟩ :
    ∃ reloc ∈ ctx.before ++ ctx.after,
      relocFix (PatchContext.sectionPatch ⟨l.opts, l.objects, l.resolution⟩ ctx.sec) reloc =
        .ok fix :=
    by
    rcases List.mem_append.mp member with h | h
    · obtain ⟨r, hm, hf⟩ := mapM_ok_result ctx.beforeOk fix h
      exact ⟨r, List.mem_append_left _ hm, hf⟩
    · obtain ⟨r, hm, hf⟩ := mapM_ok_result ctx.afterOk fix h
      exact ⟨r, List.mem_append_right _ hm, hf⟩
  have offsetIs : fix.offset = reloc.offset := (relocFix_ok fixed).1
  have widthIs : fix.field.length = fieldWidth reloc.kind := relocField_length (relocFix_ok fixed).2
  refine ⟨?_, ?_⟩
  · rw [offsetIs, widthIs]
    exact ctx.outside reloc relocMem
  · rw [widthIs]
    cases reloc.kind <;> decide

/-- Inputs for slicing a patched `.text` section to a single function's window. This is data and
proof-only evidence bundled together. -/
private structure FnWindowCtx (l : LoadedLink) (layout : Backend.TextLayout) where
  /-- object index in `l.objects` -/
  position : Nat
  /-- object at `position` -/
  obj : Obj.Object
  /-- placed function inside `obj` -/
  fn : PlacedFn
  /-- `l.objects[position]? = some obj` -/
  found : l.objects[position]? = some obj
  /-- `fn` is placed in `obj` -/
  placed : FnPlaced layout obj fn
  /-- section and segment witness for `fn` -/
  w : FnSectionWitness l layout position obj fn
  /-- every relocation of `fn` is relative and fits inside `fn.asm.bytes` -/
  relocsOk :
    ∀ reloc ∈ fn.asm.relocs,
      reloc.kind.isAbsolute = false ∧ reloc.offset + fieldWidth reloc.kind ≤ fn.asm.bytes.length

/-- Relocations of `fn` shift into its own window of the patched `.text` section, and all other
relocations of the section lie outside that window. -/
private theorem fn_window_patchAll {layout : Backend.TextLayout} (ctx : FnWindowCtx l layout) :
    ∃ own fixesOwn, FnWindowResult l layout ctx.position ctx.obj ctx.fn ctx.w own fixesOwn := by
  obtain ⟨fixes, fixesOk, bytesIs⟩ := linkedSection_ok ctx.w.linked.linked
  have fixesFit := sectionFixes_fit ctx.w.linked.fits fixesOk
  have job :
    (PatchContext.sectionPatch ⟨l.opts, l.objects, l.resolution⟩ ctx.w.sec).obj = ctx.obj := by
    simp [PatchContext.sectionPatch, ctx.w.secObj, ctx.found]
  simp only [sectionFixes, job] at fixesOk
  rw [List.filter_eq_self.mpr
      (fun reloc member => by
        simp [ctx.placed.inText reloc member, PatchContext.sectionPatch, ctx.w.secIdx])] at fixesOk
  obtain ⟨before, own, hRel⟩ := ctx.placed.relocs
  obtain ⟨after, relocsIs, hOwn⟩ := hRel
  rw [relocsIs] at fixesOk
  obtain ⟨front, fixesAfter, hAfter⟩ := mapM_append_ok fixesOk
  obtain ⟨fixesBefore, fixesOwn, hBefore⟩ := mapM_append_ok hAfter.frontOk
  have hFixEq : fixes = (fixesBefore ++ fixesOwn) ++ fixesAfter := by rw [hAfter.eq, hBefore.eq]
  have ownInside :
    ∀ fix ∈ fixesOwn,
      ctx.fn.offset ≤ fix.offset ∧
        fix.offset + fix.field.length ≤ ctx.fn.offset + ctx.fn.asm.bytes.length := by
    intro fix member
    obtain ⟨reloc, relocMem, fixed⟩ := mapM_ok_result hBefore.backOk fix member
    obtain ⟨r, rMem, hR⟩ := Backend.fnRelocs_mem hOwn.1 reloc relocMem
    have offsetIs : fix.offset = reloc.offset := (relocFix_ok fixed).1
    have widthIs : fix.field.length = fieldWidth reloc.kind :=
      relocField_length (relocFix_ok fixed).2
    have hfit := (ctx.relocsOk r rMem).2
    have hOff := hR.offset
    rw [hR.kind] at widthIs
    omega
  have othersOutside :=
    fn_fixes_outside (l := l)
      ⟨ctx.w.sec, ctx.fn, before, after, fixesBefore, fixesAfter, hBefore.frontOk, hAfter.backOk,
        hOwn.2⟩
  have outsideNone {list : List Fix} (sub : ∀ fix ∈ list, fix ∈ fixesBefore ++ fixesAfter) :
    list.filterMap (Fix.shiftIn ctx.fn.offset ctx.fn.asm.bytes.length) = [] :=
    List.filterMap_eq_nil_iff.mpr fun fix member => by
      obtain ⟨out, _⟩ := othersOutside fix (sub fix member)
      dsimp only at out
      simp only [Fix.shiftIn]
      split <;>
        first
        | rfl
        | omega
  refine ⟨own, fixesOwn, ⟨hOwn.1, hBefore.backOk, ?_⟩⟩
  rw [bytesIs, hFixEq,
    window_patchAll
      (fun fix member => by
        rw [← hFixEq] at member
        simpa [PatchContext.sectionPatch, ctx.w.secIsText] using fixesFit fix member)
      (fun fix member => by
        simp only [List.mem_append] at member
        rcases member with (h | h) | h
        · exact .inr (othersOutside fix (List.mem_append_left _ h)).1
        · exact .inl (ownInside fix h)
        · exact .inr (othersOutside fix (List.mem_append_right _ h)).1),
    ctx.w.secIsText, ctx.w.fnBytes]
  simp [outsideNone (fun _ => List.mem_append_left _),
    outsideNone (fun _ => List.mem_append_right _)]

/-- Inputs for proving `Backend.patchedBytes` equals the linker's shifted fixes. This is data and
proof-only evidence bundled together. -/
private structure FnPatchCtx (l : LoadedLink) (layout : Backend.TextLayout) where
  /-- window inputs for `fn` -/
  win : FnWindowCtx l layout
  /-- relocations belonging to `fn` -/
  own : List Obj.Reloc
  /-- fixes produced for `own` -/
  fixesOwn : List Fix
  /-- `fnRelocs` succeeds for `own` -/
  ownOk : Backend.fnRelocs win.obj.symbols win.fn = .ok own
  /-- `relocFix` succeeds for `own` -/
  ownFixesOk :
    own.mapM (relocFix (PatchContext.sectionPatch ⟨l.opts, l.objects, l.resolution⟩ win.w.sec)) =
      .ok fixesOwn

/-- `Backend.patchedBytes` produces the same patched bytes as the linker's shifted fixes. -/
private theorem fn_patchedBytes {layout : Backend.TextLayout} (ctx : FnPatchCtx l layout)
    (placement : Placement)
    (codeBase : placement.codeBase = l.bias + (ctx.win.w.sec.addr + ctx.win.fn.offset))
    (symbols : placement.symbolAddr = l.symbolAddr) :
    Backend.patchedBytes placement ctx.win.fn.asm =
      some
        (patchAll ctx.win.fn.asm.bytes
          (ctx.fixesOwn.filterMap
            (Fix.shiftIn ctx.win.fn.offset ctx.win.fn.asm.bytes.length))) := by
  refine foldlM_patchAll _ ?_ ctx.ownOk ctx.ownFixesOk
  intro r rMem reloc fix sourced fixed
  split at sourced <;> try cases sourced
  rename_i symIdx symIs
  obtain ⟨symLt, named, -⟩ := List.findIdx?_eq_some_iff_getElem.mp symIs
  simp only [beq_iff_eq] at named
  obtain ⟨ex', hEx'⟩ :=
    resolve_find l.resolved ctx.win.found (List.getElem?_eq_getElem symLt)
      (ctx.win.placed.global _ (List.getElem_mem symLt))
  have ex'Found := hEx'.found
  have ex'Addr := hEx'.addr
  obtain ⟨offsetIs, written⟩ := relocFix_ok fixed
  obtain ⟨relative, fits⟩ := ctx.win.relocsOk r rMem
  simp only [SectionPatch.request, fieldRequest, PatchContext.sectionPatch, ctx.win.w.secObj,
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
      placement.codeBase + r.offset =
        l.bias + (ctx.win.w.sec.addr + (ctx.win.fn.offset + r.offset)) := by
      rw [codeBase]
      omega
    have moved :=
      relocField_shift
        ⟨r.kind, l.bias, ex'.addr, ctx.win.w.sec.addr + (ctx.win.fn.offset + r.offset), r.addend,
          true, l.opts.positionIndependent, fix.field⟩
        relative written
    simp only [target, Option.bind_some, Option.bind_eq_bind, place, moved, Except.toOption]

/-- A function inside one input object of a loaded link together with its placement and alignment
preconditions. This is a mix: the first three fields are data, and the last five are proof-only
evidence. -/
public structure PlacedFnQuery (l : LoadedLink) (layout : Backend.TextLayout) where
  /-- index of the input object in `l.objects` -/
  position : Nat
  /-- the input object containing `fn` -/
  obj : Obj.Object
  /-- the placed function inside `obj` -/
  fn : PlacedFn
  /-- `obj` sits at `position` in `l.objects` -/
  found : l.objects[position]? = some obj
  /-- `fn` is placed in `obj` under `layout` -/
  placed : FnPlaced layout obj fn
  /-- every relocation of `fn` is relative and fits within its bytes -/
  relocsOk :
    ∀ reloc ∈ fn.asm.relocs,
      reloc.kind.isAbsolute = false ∧ reloc.offset + fieldWidth reloc.kind ≤ fn.asm.bytes.length
  /-- function alignment is positive -/
  positive : 0 < layout.fnAlign
  /-- function alignment divides the ELF page size -/
  dividesPage : layout.fnAlign ∣ Elf.pageSize

/-- The link and the loader place a function an object holds at its symbol's address, so memory
there holds a part of a segment of code, which is the function's bytes patched as `patchedBytes`
patches them where the loaded image places its symbols, and the address is a multiple of the
alignment of functions when that divides the page size. The function's section is placed in the
run of code, whose segment holds the section patched by its fixes. The function's own fixes are
those of its relocations moved to its offset, and the others lie outside it, so the function's
part of the patched section is its bytes patched by its own fixes, by `window_patchAll`. Each
field the linker writes is the one `patchedBytes` writes, because the bias moves the symbol and
the field's place alike. The address is the bias, a multiple of the page size, plus the section's
address, a multiple of its alignment by `placeRun_aligned`, plus the function's offset. -/
public theorem fn_placed {layout : Backend.TextLayout} (query : PlacedFnQuery l layout) :
    ∃ addr bytes, FnAt l layout.fnAlign query.fn addr bytes := by
  obtain ⟨w⟩ := fn_section_witness query.found query.placed
  let winCtx : FnWindowCtx l layout :=
    ⟨query.position, query.obj, query.fn, query.found, query.placed, w, query.relocsOk⟩
  obtain ⟨own, fixesOwn, hwin⟩ := fn_window_patchAll winCtx
  have patched := fn_patchedBytes ⟨winCtx, own, fixesOwn, hwin.ownOk, hwin.ownFixesOk⟩
  have bytesLength := linkedSection_length w.linked
  have length : w.bytes.length = w.text.length := by rw [bytesLength, w.secIsText]
  have hFits := w.fnFits
  have hSegFits := w.segFits
  have hSegBelow := w.segBelow
  have inside :
    w.sec.addr - w.segment.vaddr + query.fn.offset + query.fn.asm.bytes.length ≤
      w.segment.bytes.length := by
    omega
  have piece := mem_textCode w.segMem (w.segKind.trans w.isText) inside
  have bytesAt :
    (w.segment.bytes.drop (w.sec.addr - w.segment.vaddr + query.fn.offset)).take
        query.fn.asm.bytes.length =
      (w.bytes.drop query.fn.offset).take query.fn.asm.bytes.length := by
    rw [← w.slice, List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega)]
  rw [bytesAt, hwin.window,
    show
      l.bias + w.segment.vaddr + (w.sec.addr - w.segment.vaddr + query.fn.offset) =
        l.bias + (w.sec.addr + query.fn.offset)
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
          exact query.positive)
    rwa [w.secIsText] at hAlign
  have symbolIs : l.symbolAddr query.fn.name = some (l.bias + (w.sec.addr + query.fn.offset)) := by
    simp only [symbolAddr, Option.map_eq_some_iff]
    exact ⟨w.ex, w.exFound, by rw [w.exIs]⟩
  have dividesPage := query.dividesPage
  refine ⟨_, _, symbolIs, ?_, patched, piece⟩
  exact
    Nat.dvd_add (Nat.dvd_trans dividesPage (Nat.dvd_of_mod_eq_zero l.bias_aligned))
      (Nat.dvd_add sectionAligned query.placed.aligned)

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

/-- A successful entry lookup inside `linkUnits` yields the declaration, its reactor signature,
and non-genericity. -/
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
  unfold linkUnits at links
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at links
  split at links <;> try cases links
  split at links <;> try cases links
  split at links <;> try cases links
  rename_i init initOk
  split at links <;> try cases links
  rename_i step stepOk
  split at links <;> try cases links
  split at links <;> try cases links
  rename_i stub stubOk
  split at links <;> try cases links
  rename_i image imageOk
  split at links
  · cases links
    obtain ⟨initFound, initSig, initPlain⟩ := linkUnits_entryDecl initOk
    obtain ⟨stepFound, stepSig, stepPlain⟩ := linkUnits_entryDecl stepOk
    simp only [LinkTarget.toolchain, ObjectFormat.elf, bind, Except.bind, pure, Except.pure, throw,
      throwThe, MonadExceptOf.throw] at imageOk
    split at imageOk <;> try cases imageOk
    rename_i image' linked
    split at imageOk
    · cases imageOk
    rename_i notUnfit
    cases imageOk
    have fits : Elf.imageFits image = true := by simpa using notUnfit
    refine
      ⟨⟨init, step, stub, initFound, stepFound, initSig, stepSig, initPlain, stepPlain, stubOk, rfl,
          linked, fits, rfl, rfl, fun bound bounded => ?_, fun bound bounded => ?_⟩⟩
    · simp only [Bool.and_eq_true] at bounded
      split at bounded <;> cases bounded
      rfl
    · simp only [Bool.and_eq_true, List.isEmpty_iff] at bounded
      split at bounded
      · rename_i constant
        cases bounded
        exact ⟨constant.1.1, constant.1.2, constant.2.1, constant.2.2, rfl⟩
      · cases bounded
  · cases links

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
  exact find?_key ⟨Core.Decl.name, distinct, member, fun other => by simp⟩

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

/-- Inputs for placing one function of a unit's object inside `link.program`. This is data and
proof-only evidence bundled together. -/
private structure FnCodeCtx (link : RunLink L run steps) where
  /-- step position in `steps` -/
  index : Nat
  /-- compile step at `index` -/
  step : CompileStep
  /-- `steps[index]? = some step` -/
  found : steps[index]? = some step
  /-- placed function in `step.unit.object` -/
  fn : PlacedFn
  /-- `fn` is placed in `step.unit.object` -/
  placed : FnPlaced L.textLayout step.unit.object fn
  /-- every relocation of `fn` is relative and fits inside `fn.asm.bytes` -/
  relocsOk :
    ∀ reloc ∈ fn.asm.relocs,
      reloc.kind.isAbsolute = false ∧ reloc.offset + fieldWidth reloc.kind ≤ fn.asm.bytes.length

/-- The code of every function of a unit's object, at its symbol's address. -/
private theorem fn_code (proved : L.Facts) (ctx : FnCodeCtx link) :
    ∃ addr bytes, FnCodePlaced link ctx.fn addr bytes := by
  have unitFound :
    (run.cUnits ++ run.units)[run.cUnits.length + ctx.index]? = some ctx.step.unit := by
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, link.compiles.units]
    simp [ctx.found]
  have objectFound :
    link.link.objects[run.cUnits.length + ctx.index]? = some ctx.step.unit.object := by
    rw [link.objects,
      List.getElem?_append_left (by simpa using (List.getElem?_eq_some_iff.mp unitFound).1),
      List.getElem?_map, unitFound]
    rfl
  obtain ⟨addr, bytes, here⟩ :=
    link.link.fn_placed
      ⟨run.cUnits.length + ctx.index, ctx.step.unit.object, ctx.fn, objectFound, ctx.placed,
        ctx.relocsOk, proved.fnAlign_pos, proved.fnAlign_dvd_page⟩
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
    obtain ⟨instrs, asm, hem⟩ :=
      emitModule_fn proved ⟨parts.allocated, parts.object, stepFacts.facts.emitted⟩ member
    obtain ⟨fn, hmatch⟩ := hem.placed
    have asmEq := hmatch.asmEq
    have placed : FnPlaced L.textLayout parts.object fn := hmatch.placed
    subst asmEq
    rw [← stepFacts.object] at placed
    obtain ⟨addr, bytes, hcode⟩ :=
      fn_code proved ⟨index, step, found, fn, placed, proved.relocs instrs _ hem.assembled⟩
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
      rw [← hmatch.nameEq]
      exact hcode.symbol
    exact
      ⟨addr, symAt, noC, instrs, fn.asm, bytes, hem.selected, hem.assembled,
        Nat.mod_eq_zero_of_dvd hcode.aligned,
        (proved.patch_eq instrs _ _ hem.assembled).trans hcode.patched, hcode.piece⟩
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
  obtain ⟨position, declAt⟩ := List.getElem?_of_mem declMem
  obtain ⟨f, fFound, concrete⟩ := stepFacts.generic position decl declAt plain
  have fName : f.name = decl.name := by
    have := congrArg (·[position]?) stepFacts.names
    simpa [declAt, fFound] using this.symm
  refine ⟨⟨step, stepMem, f, List.mem_of_getElem? fFound, fName, concrete⟩, ?_⟩
  obtain ⟨compiled, _, hDecl⟩ := stepFacts.declared position f fFound concrete
  obtain ⟨_, compiledOk, -⟩ := hDecl
  have allocated := (Driver.compiledFn_facts compiledOk).allocated
  obtain ⟨addr, symbolIs, -⟩ :=
    (link.unitPlaced proved linked found).code parts stepFacts.partsOk compiled.allocated
      (List.mem_of_find?_eq_some allocated)
  have sameName := List.find?_some allocated
  simp only [decide_eq_true_eq] at sameName
  rw [sameName, fName] at symbolIs
  exact ⟨addr, symbolIs⟩

end RunLink

/-- The ELF linking and loading assumptions of a run yield a `RunLink`. -/
private theorem runLink_of {L : LinkTarget} (proved : L.Facts) {run : HeadlineRun}
    (assumptions : run.Assumptions L.target) {steps : List CompileStep}
    (compiles : Steps L.toolchain run.units steps) : Nonempty (RunLink L run steps) := by
  obtain ⟨linux⟩ := linkUnits_linux assumptions.links
  obtain ⟨ok⟩ := LoadedLink.unpack_link_ok linux.linked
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
          { objects := _, opts := _, image := run.built.image, resolution := ok.resolution,
            config := run.config, loaded := run.loaded, linked := linux.linked,
            resolved := ok.resolved, state, disjoint, sized,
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

/-- A `RunLink` yields a `StubPlacement` for the reactor entry stub. -/
private theorem stubPlacement_of {L : LinkTarget} (proved : L.Facts) {run : HeadlineRun}
    {steps : List CompileStep} (link : RunLink L run steps) : Nonempty (StubPlacement link) := by
  obtain ⟨ok⟩ := LoadedLink.unpack_link_ok link.linux.linked
  have sameRes : ok.resolution = link.link.resolution := by
    have hres := link.link.resolved
    rw [link.opts, link.objects] at hres
    exact Except.ok.inj (ok.resolved.symm.trans hres)
  have startFound := ok.startFound
  rw [sameRes] at startFound
  have stubOk := link.linux.stubOk
  simp only [Bytes.bind_eq_ok, Bytes.ite_eq_ok, Bytes.throw_eq_ok, false_and, exists_false,
    and_false, false_or] at stubOk
  obtain ⟨-, asm, hStub⟩ := stubOk
  obtain ⟨fn, hmatch⟩ :=
    placeObject_fn_of proved
      ⟨[("_start", asm)], _, link.linux.stub, hStub.2, by simpa using ⟨_, hStub.1⟩⟩
      List.mem_cons_self
  have asmEq := hmatch.asmEq
  subst asmEq
  have stubFound : link.link.objects[(run.cUnits ++ run.units).length]? = some link.linux.stub := by
    rw [link.objects]
    simp
  obtain ⟨addr, bytes, here⟩ :=
    link.link.fn_placed
      ⟨(run.cUnits ++ run.units).length, link.linux.stub, fn, stubFound, hmatch.placed,
        proved.relocs _ _ hStub.1, proved.fnAlign_pos, proved.fnAlign_dvd_page⟩
  have symbolIs := here.symbol
  simp only [LoadedLink.symbolAddr, hmatch.nameEq, Option.map_eq_some_iff] at symbolIs
  obtain ⟨start', startFound', rfl⟩ := symbolIs
  rw [startFound] at startFound'
  cases startFound'
  have entryAt : run.loaded.entry = link.link.bias + ok.start.addr := by
    rw [← link.loaded, LoadedLink.loaded_eq, link.image]
    exact congrArg (link.link.bias + ·) ok.entryIs
  exact
    ⟨{  placement := link.program.placementAt (link.link.bias + ok.start.addr)
        asm := fn.asm
        bytes := bytes
        assembled := hStub.1
        aligned := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans proved.codeAlign_dvd here.aligned)
        patched := (proved.patch_eq _ _ _ hStub.1).trans (here.patched _ rfl rfl)
        piece := here.piece
        start := by
          simp only [Backend.SelTarget.codeAddr, proved.offset_zero _ _ hStub.1, Nat.add_zero,
            entryAt]
        code := rfl
        symbols := rfl }⟩

/-- Context for checking placement, signature, and stack-bound facts of `init` and `step`. This is
data and proof-only evidence bundled together. -/
private structure ProgramEntriesCtx (L : LinkTarget) (run : HeadlineRun)
    (steps : List CompileStep) where
  /-- target facts -/
  proved : L.Facts
  /-- headline assumptions -/
  assumptions : run.Assumptions L.target
  /-- C-linked facts -/
  linked : run.CLinked L
  /-- run link record -/
  link : RunLink L run steps

/-- Entry-point placement, signature, and stack-bound facts for `init` and `step`. -/
private theorem programBuilt_entries {L : LinkTarget} {run : HeadlineRun} {steps : List CompileStep}
    (ctx : ProgramEntriesCtx L run steps) (sym : String)
    (isEntry : sym = run.entry.init ∨ sym = run.entry.step) :
    (∃ step ∈ steps, ∃ f ∈ step.module.fns, f.name = sym ∧ f.params.isEmpty = true) ∧
      (∃ addr, ctx.link.program.symbolAddr sym = some addr) ∧
      ctx.link.program.sigs sym = some run.entry.reactorSig ∧
      L.stubStack (run.rootBytes L.width) + ctx.link.program.symbolStack sym ≤
        run.config.stackSize ∧
      ∀ bound,
        run.built.stackBound = some bound →
          L.stubStack (run.rootBytes L.width) + ctx.link.program.symbolStack sym ≤ bound := by
  have initFound := ctx.link.linux.initFound
  have stepFound := ctx.link.linux.stepFound
  rw [ctx.link.exports_eq] at initFound stepFound
  obtain ⟨decl, found, hDecl⟩ :
    ∃ decl,
      Core.Decl.find? (CompiledUnit.exports run.units) sym = some decl ∧
        decl.sig = run.entry.reactorSig ∧
        decl.stack ≤ max ctx.link.linux.init.stack ctx.link.linux.step.stack ∧
        decl.generic = none :=
    by
    rcases isEntry with rfl | rfl
    · exact ⟨_, initFound, ctx.link.linux.initSig, Nat.le_max_left _ _, ctx.link.linux.initPlain⟩
    · exact ⟨_, stepFound, ctx.link.linux.stepSig, Nat.le_max_right _ _, ctx.link.linux.stepPlain⟩
  have sig := hDecl.1
  have stackLe := hDecl.2.1
  have plain := hDecl.2.2
  have named : decl.name = sym := by simpa using List.find?_some found
  obtain ⟨fnIn, addrIn⟩ :=
    ctx.link.decl_placed ctx.proved ctx.linked (List.mem_of_find?_eq_some found) plain
  rw [named] at fnIn addrIn
  have codeStack := ctx.link.linux.codeStack
  have fits := ctx.assumptions.stackFits
  simp only [RunLink.program, found, Option.map_some, Option.getD_some]
  refine ⟨fnIn, addrIn, by rw [sig], ?_, fun bound isBound => ?_⟩
  · simp only [HeadlineRun.rootBytes]
    omega
  · rw [ctx.link.linux.stackBound bound isBound, codeStack]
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
    have hBound := link.linux.stepBound bound isBound
    have hpow :=
      le_powerOfTwoAbove
        (max ((L.stubSteps (run.entry.root.size L.width)).1 + link.linux.init.cost.const)
          ((L.stubSteps (run.entry.root.size L.width)).2 + link.linux.step.cost.const))
    refine
      ⟨link.linux.init.cost.const, by
        simp [RunLink.program, initFound, Core.Decl.bound, hBound.1, hBound.2.2.1], ?_⟩
    rw [hBound.2.2.2.2]
    simp only [HeadlineRun.rootBytes]
    omega
  · intro bound isBound
    have hBound := link.linux.stepBound bound isBound
    have hpow :=
      le_powerOfTwoAbove
        (max ((L.stubSteps (run.entry.root.size L.width)).1 + link.linux.init.cost.const)
          ((L.stubSteps (run.entry.root.size L.width)).2 + link.linux.step.cost.const))
    refine
      ⟨link.linux.step.cost.const, by
        simp [RunLink.program, stepFound, Core.Decl.bound, hBound.2.1, hBound.2.2.2.1], ?_⟩
    rw [hBound.2.2.2.2]
    simp only [HeadlineRun.rootBytes]
    omega

/-- Proof-only premises of `programBuilt` for a linked run and its compile steps. -/
public structure ProgramBuiltPremises (L : LinkTarget) (run : HeadlineRun)
    (steps : List CompileStep) : Prop where
  /-- the target's soundness facts hold -/
  proved : L.Facts
  /-- the run satisfies the headline assumptions -/
  assumptions : run.Assumptions L.target
  /-- the run satisfies the C-linking contract -/
  linked : run.CLinked L
  /-- the run's units come from `steps` -/
  compiles : Steps L.toolchain run.units steps

/-- The link and the loader give every run of a linked program what `ProgramBuilt` lists. The
link of a Linux target links the C units' objects, the units' and the reactor's, `linkUnits_linux`,
and the loader starts the image in its state, by `elf_verified`, so `fn_placed` places each function
of each unit's object and the reactor's code at their symbols' addresses, the reactor's at the entry
symbol, which is the loader's entry. The stacks of `init` and `step` are within the code's stack,
which fits the loader's stack region, and within the stack bound when there is one. -/
public theorem programBuilt {L : LinkTarget} {run : HeadlineRun} {steps : List CompileStep}
    (premises : ProgramBuiltPremises L run steps) : Nonempty (ProgramBuilt L run steps) := by
  obtain ⟨link⟩ := runLink_of premises.proved premises.assumptions premises.compiles
  obtain ⟨stub⟩ := stubPlacement_of premises.proved link
  have hSteps := programBuilt_steps link
  refine
    ⟨{  program := link.program
        env := rfl
        core := rfl
        units := fun step member =>
          link.unitPlaced premises.proved premises.linked (List.getElem?_of_mem member).choose_spec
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
        codeIn := link.codeIn premises.linked
        addrs := link.symbolAddr_eq
        cStack := fun sym absent => by
          have none : Core.Decl.find? (CompiledUnit.exports run.units) sym = none :=
            List.find?_eq_none.mpr fun decl member named =>
              absent <| by
                rw [← show decl.name = sym by simpa using named]
                exact List.mem_map_of_mem (f := Core.Decl.name) member
          simp [RunLink.program, none]
        entries :=
          programBuilt_entries ⟨premises.proved, premises.assumptions, premises.linked, link⟩
        initSteps := hSteps.1
        stepSteps := hSteps.2 }⟩

end Millipede.Link
