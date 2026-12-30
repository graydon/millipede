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

/-! ## Format-parametric loaded image and link format -/

/-- Proof-only evidence that a function from an input object is placed in a loaded image's code at
`addr` with patched bytes `bytes`, aligned to `L.codeAlign`, and distinct from OS service
symbols. -/
public structure LoadedFnPlaced (L : LinkTarget) (code : List CodePiece)
    (symbolAddr : String → Option Nat) (fn : PlacedFn) (addr : Nat) (bytes : List UInt8) :
    Prop where
  /-- `fn.name` resolves to `addr` -/
  symbol : symbolAddr fn.name = some addr
  /-- `addr` is aligned to `L.codeAlign` -/
  aligned : L.codeAlign ∣ addr
  /-- `fn.name` is not an OS service symbol -/
  notService : fn.name ∉ serviceSymbols L.toolchain
  /-- patching `fn.asm` at `addr` yields `bytes` -/
  patched :
    ∀ placement : Placement,
      placement.codeBase = addr →
        placement.symbolAddr = symbolAddr → Backend.patchedBytes placement fn.asm = some bytes
  /-- the patched code piece belongs to `code` -/
  piece : ⟨addr, bytes⟩ ∈ code

/-- Per-run OS service-stub stack and availability policy supplied by a `LinkFormat`:
`stackPad` is the uniform stack headroom added to every call (`0` on Linux, macOS, and
stack-bounded Windows; `120` on unbounded Windows), `servicesEnabled` records whether compiled
functions may call OS service stubs, `serviceMinStack` is the minimum stack budget required by an
OS service stub when enabled, and `serviceSteps` is the minimum step bound required by any OS
service stub. This is data. -/
public structure ServiceStackPolicy where
  /-- uniform extra stack headroom added to every call's stack budget -/
  stackPad : Nat := 0
  /-- whether compiled functions may call OS service stubs -/
  servicesEnabled : Bool := true
  /-- minimum stack bytes required by an OS service stub when enabled -/
  serviceMinStack : Nat := 0
  /-- minimum instruction step bound required by any OS service stub (`1` on macOS, `30` on
  Windows) -/
  serviceSteps : Nat := 1

/-- Proof-only evidence that `policy` is sound for `run` on `L`: `stackPad` fits in the stack
region and vanishes whenever a static stack bound is active, disabled service calls never appear
in any unit's compiled functions, and any exported generic declaration shadowing a service symbol
still satisfies `L.retBytes`, `policy.serviceMinStack`, and `policy.serviceSteps`. -/
public structure ServicePolicyValid (L : LinkTarget) (run : HeadlineRun)
    (policy : ServiceStackPolicy) : Prop where
  /-- `codeStack + policy.stackPad` fits in `run.config.stackSize` whenever `codeStack` does -/
  headroom :
    run.built.codeStack ≤ run.config.stackSize →
      run.built.codeStack + policy.stackPad ≤ run.config.stackSize
  /-- whenever a static stack bound is active, `policy.stackPad = 0` -/
  boundedZero : run.built.stackBound.isSome = true → policy.stackPad = 0
  /-- when service calls are enabled, `Driver.cStack + policy.stackPad` meets
  `policy.serviceMinStack` -/
  enabledStack :
    policy.servicesEnabled = true → policy.serviceMinStack ≤ Driver.cStack + policy.stackPad
  /-- when `policy.servicesEnabled = false`, no unit compiled by `L.toolchain` calls an OS service
  symbol -/
  noDisabledService :
    policy.servicesEnabled = false →
      ∀ step : CompileStep,
        step.unit ∈ run.units →
          ∀ parts : Driver.UnitParts L.toolchain,
            Driver.compileUnitParts L.toolchain step.imports step.module = .ok parts →
              step.unit.object = parts.object →
              ∀ allocated ∈ parts.allocated.fns,
                ∀ sym ∈ Backend.callSyms allocated.code, sym ∉ serviceSymbols L.toolchain
  /-- any generic declaration in `run.units` shadowing a service symbol still provides
  `L.retBytes` of stack, `policy.serviceMinStack` with `policy.stackPad` when enabled, and at
  least `policy.serviceSteps` constant cost when `1 ≤ d.cost.const` -/
  shadowOk :
    ∀ d ∈ CompiledUnit.exports run.units,
      d.name ∈ serviceSymbols L.toolchain →
        d.generic ≠ none →
        1 ≤ d.cost.const →
        L.retBytes ≤ d.stack ∧
          (policy.servicesEnabled = true → policy.serviceMinStack ≤ d.stack + policy.stackPad) ∧
          policy.serviceSteps ≤ d.cost.const

/-- What a verified object format and loader give for a linked and loaded executable: the loaded
user-code pieces, symbol addresses matching `Build.cAddress`, placement of every function of every
input object, entry address resolution, and OS service stub realisation. This is a mix: `code` and
`symbolAddr` are data, and the remaining fields are proof-only evidence. -/
public structure LoadedImage (L : LinkTarget) (policy : ServiceStackPolicy) (oracle : Oracle)
    (entries : List CEntry) (objects : List Obj.Object) (opts : LinkOptions) (image : Image)
    (config : LoadConfig) (loaded : Loaded) where
  /-- the executable user-code pieces placed in the loaded memory -/
  code : List CodePiece
  /-- the address of each symbol in the loaded image -/
  symbolAddr : String → Option Nat
  /-- `symbolAddr` agrees with `Build.cAddress` for the built executable -/
  symbolAddr_eq :
    ∀ built : Build,
      built.objects = objects →
        opts = { entry := L.toolchain.entrySymbol, cSymbols := built.cSymbols } →
        built.image = image → ∀ sym, symbolAddr sym = built.cAddress L.toolchain config sym
  /-- the entry symbol resolves to `loaded.entry` -/
  entry_symbolAddr : symbolAddr opts.entry = some loaded.entry
  /-- the loaded memory holds `code` in any environment matching `L.execAt loaded` -/
  codeIn :
    ∀ env : L.Env,
      (∀ addr count, L.executable env addr count = L.execAt loaded addr count) →
        L.CodeIn env loaded.memory code
  /-- every function placed in an input object sits at its symbol's address, aligned to
  `L.codeAlign`, with its patched bytes in `code`, and its name is not an OS service symbol -/
  fn_placed :
    ∀ (position : Nat) (obj : Obj.Object) (fn : PlacedFn),
      objects[position]? = some obj →
        FnPlaced L.textLayout obj fn →
        (∀ reloc ∈ fn.asm.relocs,
          reloc.kind.isAbsolute = false ∧
            reloc.offset + fieldWidth reloc.kind ≤ fn.asm.bytes.length) →
        ∃ addr bytes, LoadedFnPlaced L code symbolAddr fn addr bytes
  /-- every OS service symbol resolves to an address fitting in `L.wordBits` -/
  serviceAddr_lt :
    ∀ sym ∈ serviceSymbols L.toolchain, ∀ addr, symbolAddr sym = some addr → addr < 2 ^ L.wordBits
  /-- when service calls are enabled, calling any OS service symbol at its placed address realises
  `L.serviceCalls` within any cost bound that is either unbounded or at least
  `policy.serviceSteps` -/
  serviceRealises :
    policy.servicesEnabled = true →
      let env := L.withC (L.loadEnv oracle loaded) entries
      L.oracle env = oracle →
        L.syscalls env = SyscallSpec.linux →
        (∀ addr count, L.executable env addr count = L.execAt loaded addr count) →
        (∀ sym ∈ serviceSymbols L.toolchain,
          ∀ addr, symbolAddr sym = some addr → L.cCall env addr = none) →
        ∀ sym ∈ serviceSymbols L.toolchain,
          ∀ addr need cost calls,
            symbolAddr sym = some addr →
              policy.serviceMinStack ≤ need →
              (∀ c, cost = some c → policy.serviceSteps ≤ c) →
              L.RealisesWithin env code addr need false cost fun _ _ world args mem outcome =>
                L.serviceCalls oracle calls sym world args mem = some outcome

/-- Proof-only evidence that `L`'s object format, loader, and OS service stubs satisfy the linking,
loading, code-placement, stack-placement, and service-call contracts needed by the link stack for
`run`. -/
public structure LinkFormat (L : LinkTarget) (run : HeadlineRun) : Prop where
  /-- guarded service-call semantics agreement obeyed by `run.meaning run.oracle` -/
  serviceGuard :
    ∃ guard,
      ServiceCallsSpec L guard ∧
        ∀ sym vals w r, run.meaning run.oracle sym vals w = some r → guard w r.world
  /-- every executable loaded by `L.objectFormat.load` places the stack below `L.stackMaxTop` -/
  loadStack :
    ∀ config file loaded,
      L.objectFormat.load config file = .ok loaded →
        Loader.StackPlaced L.objectFormat.stackResidue config loaded L.stackMaxTop
  /-- a valid service-stack policy and a `LoadedImage` builder for `run` -/
  policyAndImage :
    ∃ policy : ServiceStackPolicy,
      ServicePolicyValid L run policy ∧
        ∀ (objects : List Obj.Object) (opts : LinkOptions) (image : Image),
          opts.prelude = [] →
            L.objectFormat.link objects opts = .ok image →
            L.objectFormat.load run.config (L.objectFormat.writeExecutable image) = .ok run.loaded →
            Nonempty
              (LoadedImage L policy run.oracle run.entries objects opts image run.config run.loaded)

/-- Proof-only evidence unpacking a successful ELF link for `elfLoadedImage`. -/
private structure ElfLinkUnpacked (L : LinkTarget) (objects : List Obj.Object) (opts : LinkOptions)
    (image : Image) : Prop where
  /-- `Linker.link` succeeds with `L.textLayout.machine` -/
  linked : Linker.link objects { opts with machine := L.textLayout.machine } = .ok image
  /-- `Elf.imageFits` holds for `image` -/
  fits : Elf.imageFits image = true

/-- Unpacks `(ObjectFormat.elf L.textLayout.machine).link` into `ElfLinkUnpacked`. -/
private theorem unpack_elf_link {L : LinkTarget} {objects : List Obj.Object} {opts : LinkOptions}
    {image : Image}
    (hLink : (ObjectFormat.elf L.textLayout.machine).link objects opts = .ok image) :
    ElfLinkUnpacked L objects opts image := by
  simp only [ObjectFormat.elf, bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at hLink
  split at hLink <;> try cases hLink
  rename_i image' linked
  split at hLink
  · cases hLink
  rename_i notUnfit
  cases hLink
  exact ⟨linked, by simpa using notUnfit⟩

/-- Inputs identifying a linked and loaded ELF executable for `elfLoadedImage`. This is data. -/
private structure ElfLoadInputs where
  /-- object files passed to the ELF linker -/
  objects : List Obj.Object
  /-- linker options -/
  opts : LinkOptions
  /-- linked ELF image -/
  image : Image
  /-- loader configuration -/
  config : LoadConfig
  /-- loaded process image -/
  loaded : Loaded

/-- In an ELF `LoadedLink`, `ll.symbolAddr` agrees with `Build.cAddress`. -/
private theorem elf_symbolAddr_eq {L : LinkTarget} (elf : IsElfLinux L) (ll : LoadedLink) :
    ∀ (built : Build),
      built.objects = ll.objects →
        ll.opts =
          { entry := L.toolchain.entrySymbol, cSymbols := built.cSymbols,
            machine := L.textLayout.machine } →
        built.image = ll.image →
        ∀ sym, ll.symbolAddr sym = built.cAddress L.toolchain ll.config sym := by
  intro built hObj hOpts hImg sym
  simp only [LoadedLink.symbolAddr, LoadedLink.bias, Build.cAddress, LinkTarget.toolchain,
    elf.objectFormat_eq, ObjectFormat.elf, symbolAddress, symbolExports, exportAddress, hObj, hImg]
  rw [show
      Linker.imageLayout ll.objects { entry := L.os.entrySymbol, cSymbols := built.cSymbols } =
        Linker.imageLayout ll.objects ll.opts
      from by
      rw [hOpts]
      rfl]
  have sameFind : (fun ex : Export => ex.name == sym) = fun ex => decide (ex.name = sym) := rfl
  have hCExp :
    ({ entry := L.os.entrySymbol, cSymbols := built.cSymbols } : LinkOptions).cExports =
      ll.opts.cExports := by
    rw [hOpts]
    rfl
  rw [hCExp, ll.resolved]
  cases found : List.find? (fun ex => decide (ex.name = sym)) ll.resolution.exports <;>
    simp [Except.toOption, sameFind, found, Nat.add_comm]

/-- Builds a `LoadedImage` for a Linux ELF target from `ObjectFormat.elf_verified` and
`LoadedLink`. -/
private theorem elfLoadedImage {L : LinkTarget} (elf : IsElfLinux L) (proved : L.Facts)
    (run : HeadlineRun) {inp : ElfLoadInputs}
    (ready :
      L.objectFormat.link inp.objects inp.opts = .ok inp.image ∧
        L.objectFormat.load inp.config (L.objectFormat.writeExecutable inp.image) =
          .ok inp.loaded) :
    Nonempty
      (LoadedImage L {} run.oracle run.entries inp.objects inp.opts inp.image inp.config
        inp.loaded) := by
  obtain ⟨hLink, hLoad⟩ := ready
  have hLinkElf :
    (ObjectFormat.elf L.textLayout.machine).link inp.objects inp.opts = .ok inp.image := by
    rwa [elf.objectFormat_eq] at hLink
  have hLoadElf :
    (ObjectFormat.elf L.textLayout.machine).load inp.config (Elf.executableBytes inp.image) =
      .ok inp.loaded := by
    simpa [ObjectFormat.elf, elf.objectFormat_eq] using hLoad
  have hUnp := unpack_elf_link hLinkElf
  obtain ⟨ok⟩ := LoadedLink.unpack_link_ok hUnp.linked
  have state :=
    (ObjectFormat.elf_verified L.textLayout.machine).loadLinked _ _ _ hLinkElf _ _ hLoadElf
  obtain ⟨disjoint, sized⟩ := Elf.load_mappings (machine := L.textLayout.machine) hLoadElf
  let ll : LoadedLink :=
    { objects := inp.objects, opts := { inp.opts with machine := L.textLayout.machine },
      image := inp.image, resolution := ok.resolution, config := inp.config, loaded := inp.loaded,
      linked := hUnp.linked, resolved := ok.resolved, state, disjoint, sized,
      biasAligned := Elf.load_bias_aligned hLoadElf }
  have noSvc : ∀ sym, sym ∉ serviceSymbols L.toolchain := fun sym h => by
    simp [serviceSymbols, elf.os_eq, Os.linux] at h
  refine
    ⟨{  code := ll.textCode
        symbolAddr := ll.symbolAddr
        symbolAddr_eq := fun built hObj hOpts hImg sym =>
          elf_symbolAddr_eq elf ll built hObj (by simp [ll, hOpts]) hImg sym
        entry_symbolAddr := by
          have hEnt : inp.loaded.entry = ll.bias + ok.start.addr :=
            (congrArg Loaded.entry ll.loaded_eq).trans (congrArg (ll.bias + ·) ok.entryIs)
          rw [hEnt]
          simp only [ll, LoadedLink.symbolAddr, Option.map_eq_some_iff]
          exact ⟨ok.start, ok.startFound, rfl⟩
        codeIn := fun env hexec =>
          ll.textCode_in (L := L) (env := env)
            (fun addr count => by
              rw [hexec addr count, elf.execAt_eq]
              rfl)
            proved.mappingBound_lt
        fn_placed := fun position obj fn found placed relocsOk => by
          obtain ⟨addr, bytes, here⟩ :=
            ll.fn_placed
              ⟨position, obj, fn, found, placed, relocsOk, proved.fnAlign_pos,
                proved.fnAlign_dvd_page⟩
          exact
            ⟨addr, bytes,
              ⟨here.symbol, Nat.dvd_trans proved.codeAlign_dvd here.aligned, noSvc fn.name,
                here.patched, here.piece⟩⟩
        serviceAddr_lt := fun sym h => absurd h (noSvc sym)
        serviceRealises := fun _e _o _s _x _c sym h => absurd h (noSvc sym) }⟩

/-- Every Linux ELF target satisfies `LinkFormat` for every run. -/
public theorem elfLinkFormat {L : LinkTarget} (proved : L.Facts) (elf : IsElfLinux L)
    (run : HeadlineRun) : LinkFormat L run
    where
  serviceGuard := ⟨fun _ _ => True, ServiceCallsSpec.linux elf, fun _s _v _w _r _h => trivial⟩
  loadStack config file loaded loads := by
    have hRes : L.objectFormat.stackResidue = 0 := by
      rw [elf.objectFormat_eq]
      rfl
    rw [hRes]
    exact load_stack (L := L) loads elf
  policyAndImage :=
    ⟨{},
      { headroom := fun h => by simpa using h
        boundedZero := fun _ => rfl
        enabledStack := fun _ => Nat.zero_le _
        noDisabledService := fun h => by cases h
        shadowOk := fun _ _ h _ _ => by simp [serviceSymbols, elf.os_eq, Os.linux] at h },
      fun objects opts image _ hLink hLoad =>
      elfLoadedImage elf proved run (inp := ⟨objects, opts, image, run.config, run.loaded⟩)
        ⟨hLink, hLoad⟩⟩

/-! ## Generic declaration metadata for service-call targets -/

/-- `Driver.stage` succeeding implies the wrapped computation succeeded with the same value. -/
private theorem stage_ok_inner {α : Type} {lbl : String} {x : Except String α} {v : α}
    (h : Driver.stage lbl x = .ok v) : x = .ok v := by
  cases x with
  | error _ => simp [Driver.stage] at h
  | ok _ => simpa [Driver.stage] using h

/-- `Driver.declare` always produces a non-generic declaration. -/
private theorem declare_generic_none {toolchain : Toolchain} {acc : List Core.Decl}
    {fn : Driver.CompiledFn toolchain} {d : Core.Decl}
    (h : Driver.declare toolchain acc fn = .ok d) : d.generic = none := by
  simp only [Driver.declare, bind, Except.bind, pure, Except.pure] at h
  split at h <;> cases h
  rfl

/-- `Driver.declareGeneric` produces zero stack, no sized cost, and positive constant cost. -/
private theorem declareGeneric_meta {toolchain : Toolchain} {acc : List Core.Decl}
    {reqs : List Core.Instance} {fn : Core.Fn} {d : Core.Decl}
    (h : Driver.declareGeneric toolchain acc reqs fn = .ok d) :
    d.stack = 0 ∧ d.sizeCost = none ∧ 1 ≤ d.cost.const := by
  unfold Driver.declareGeneric at h
  simp only [pure, Except.pure, throw, throwThe, MonadExcept.throw, MonadExceptOf.throw] at h
  split at h
  · cases h
  split at h
  · obtain ⟨_, _, hv⟩ := Bytes.bind_eq_ok.mp h
    simp only [Except.ok.injEq] at hv
    rw [← hv]
    exact ⟨rfl, rfl, Nat.one_le_two_pow⟩
  · simp [Bind.bind, Except.bind] at h

/-- `Driver.declareFns` gives generic declarations zero stack, no sized cost, and positive constant
cost. -/
private theorem declareFns_generic_meta (toolchain : Toolchain)
    (scope : Driver.DeclScope toolchain) :
    ∀ (fns : List Core.Fn) (acc : Driver.KnownDecls) {decls : List Core.Decl},
      Driver.declareFns toolchain scope acc fns = .ok decls →
        ∀ d ∈ decls, d.generic ≠ none → d.stack = 0 ∧ d.sizeCost = none ∧ 1 ≤ d.cost.const
  | [], _, _, ok => by
    simp only [Driver.declareFns, Except.ok.injEq] at ok
    subst ok
    intro _ h
    cases h
  | fn :: rest, acc, _, ok => by
    by_cases hconc : fn.params.isEmpty = true
    · simp only [Driver.declareFns, hconc, ↓reduceIte] at ok
      obtain ⟨_, _, hStep1⟩ := Bytes.bind_eq_ok.mp ok
      obtain ⟨decl, declOk, hStep2⟩ := Bytes.bind_eq_ok.mp hStep1
      obtain ⟨restDecls, restOk, hret⟩ := Bytes.bind_eq_ok.mp hStep2
      simp only [pure, Except.pure, Except.ok.injEq] at hret
      subst hret
      have hNone := declare_generic_none (stage_ok_inner declOk)
      have ih := declareFns_generic_meta toolchain scope rest _ restOk
      intro d mem hgen
      rcases List.mem_cons.mp mem with rfl | htail
      · exact absurd hNone hgen
      · exact ih d htail hgen
    · simp only [Driver.declareFns, hconc, Bool.false_eq_true, ↓reduceIte] at ok
      obtain ⟨decl, declOk, hStep1⟩ := Bytes.bind_eq_ok.mp ok
      obtain ⟨_, _, hStep2⟩ := Bytes.bind_eq_ok.mp hStep1
      obtain ⟨restDecls, restOk, hret⟩ := Bytes.bind_eq_ok.mp hStep2
      simp only [pure, Except.pure, Except.ok.injEq] at hret
      subst hret
      have hMeta := declareGeneric_meta (stage_ok_inner declOk)
      have ih := declareFns_generic_meta toolchain scope rest _ restOk
      intro d mem hgen
      rcases List.mem_cons.mp mem with rfl | htail
      · exact hMeta
      · exact ih d htail hgen

/-- Every declaration exported by `Driver.compileInstance` has `generic = none`. -/
private theorem compileInstance_generic_none {toolchain : Toolchain} {known : List Core.Decl}
    {owner : CompiledUnit} {request : Core.Instance} {unit : CompiledUnit}
    (hinst : Driver.compileInstance toolchain known owner request = .ok unit) :
    ∀ decl ∈ unit.interface.exports, decl.generic = none := by
  unfold Driver.compileInstance at hinst
  cases h1 : Core.Decl.find? owner.interface.exports request.generic with
  | none => simp [h1] at hinst
  | some decl =>
    cases h2 : owner.generics.find? (·.name == request.generic) with
    | none => simp [h1, h2] at hinst
    | some generic =>
      simp only [h1, h2] at hinst
      split at hinst
      · obtain ⟨promised, hpr, hinst⟩ := Bytes.bind_eq_ok.mp hinst
        have hpr' := stage_ok_inner hpr
        have hPromGen : promised.generic = none := by
          unfold Core.Decl.instantiate at hpr'
          simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExcept.throw,
            MonadExceptOf.throw] at hpr'
          repeat' (split at hpr' <;> try cases hpr')
          rfl
        obtain ⟨_, _, hinst⟩ := Bytes.bind_eq_ok.mp hinst
        obtain ⟨_, _, hinst⟩ := Bytes.bind_eq_ok.mp hinst
        obtain ⟨_, _, hinst⟩ := Bytes.bind_eq_ok.mp hinst
        split at hinst
        · split at hinst
          · split at hinst
            · obtain ⟨_, _, hinst⟩ := Bytes.bind_eq_ok.mp hinst
              simp only [pure, Except.pure] at hinst
              have hUnit := Except.ok.inj hinst
              subst hUnit
              intro d hd
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
              rw [hd]
              exact hPromGen
            · simp [bind, Except.bind, throw, throwThe, MonadExcept.throw,
                MonadExceptOf.throw] at hinst
          · simp [bind, Except.bind, throw, throwThe, MonadExcept.throw,
              MonadExceptOf.throw] at hinst
        · simp [bind, Except.bind, throw, throwThe, MonadExcept.throw, MonadExceptOf.throw] at hinst
      · simp [bind, Except.bind, throw, throwThe, MonadExcept.throw, MonadExceptOf.throw] at hinst

/-- Every generic declaration exported by a `CompileStep` has zero stack, no sized cost, and
positive constant cost. -/
private theorem compileStep_generic_meta {toolchain : Toolchain} {units : List CompiledUnit}
    {step : CompileStep} (compiles : CompileStep.Compiles toolchain units step) :
    ∀ d ∈ step.unit.interface.exports,
      d.generic ≠ none → d.stack = 0 ∧ d.sizeCost = none ∧ 1 ≤ d.cost.const := by
  cases compiles with
  | module _ _ hcu =>
    obtain ⟨w⟩ := (Driver.compileUnit_facts hcu).partsWitness
    exact declareFns_generic_meta toolchain _ _ _ w.declared
  | inst decl name args body h1 h2 h3 h4 hinst =>
    intro d hd hgen
    exact absurd (compileInstance_generic_none hinst d hd) hgen

/-! ## What the link of any target gives -/

/-- What the link of units for any target gives: the declarations of `init` and `step`, with the
reactor's signature, the reactor's object, the image of the units' objects and the reactor's, the
stack of the code and the program's bounds. This is a mix: the first three fields are data, the
rest proofs. -/
public structure UnitsLinked (L : LinkTarget) (units : List CompiledUnit) (entry : ProgramEntry)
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
  /-- the object format's linker gives the image from the units' objects and the reactor's, with
  the C functions given at their addresses -/
  linked :
    L.objectFormat.link (units.map (·.object) ++ [stub])
        ({ entry := L.toolchain.entrySymbol, cSymbols := built.cSymbols } : LinkOptions) =
      .ok built.image
  /-- the executable is the object format's bytes for the image -/
  executable : built.executable = L.objectFormat.writeExecutable built.image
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

/-- The link of units for any target gives what `UnitsLinked` lists. -/
public theorem linkUnits_linked {L : LinkTarget} {units : List CompiledUnit} {entry : ProgramEntry}
    {cSymbols : List (String × Nat)} {built : Build}
    (links : linkUnits L.toolchain units entry cSymbols = .ok built) :
    Nonempty (UnitsLinked L units entry built) := by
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
    refine
      ⟨⟨init, step, stub, initFound, stepFound, initSig, stepSig, initPlain, stepPlain, stubOk, rfl,
          imageOk, rfl, rfl, fun bound bounded => ?_, fun bound bounded => ?_⟩⟩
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
  /-- OS service-call realisation for `program` -/
  services : ServiceProgramSpec program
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
  stacks (including `program.stackPad`) fit, with the reactor's frame, the stack region and the
  stack bound -/
  entries :
    ∀ sym,
      sym = run.entry.init ∨ sym = run.entry.step →
        (∃ step ∈ steps, ∃ f ∈ step.module.fns, f.name = sym ∧ f.params.isEmpty = true) ∧
          (∃ addr, program.symbolAddr sym = some addr) ∧
          program.sigs sym = some run.entry.reactorSig ∧
          L.stubStack (run.rootBytes L.width) + (program.symbolStack sym + program.stackPad) ≤
            run.config.stackSize ∧
          ∀ bound,
            run.built.stackBound = some bound →
              L.stubStack (run.rootBytes L.width) + (program.symbolStack sym + program.stackPad) ≤
                bound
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

/-- The link and the load of a run, as the proof of `programBuilt` reads them: the loaded image of
the C units' objects, the units' and the reactor's, what `linkUnits` gives, the target's
`LinkFormat`, the service-stack policy, the program's compiles, the distinct symbols of its units
and the C units, which declare nothing. This is a mix: the first three fields are data, the rest
proofs. -/
public structure RunLink (L : LinkTarget) (run : HeadlineRun) (steps : List CompileStep) where
  /-- what `linkUnits` gives -/
  linkedUnits : UnitsLinked L (run.cUnits ++ run.units) run.entry run.built
  /-- per-run service-stack policy -/
  policy : ServiceStackPolicy
  /-- the loaded executable image -/
  img :
    LoadedImage L policy run.oracle run.entries
      ((run.cUnits ++ run.units).map (·.object) ++ [linkedUnits.stub])
      { entry := L.toolchain.entrySymbol, cSymbols := run.built.cSymbols } run.built.image
      run.config run.loaded
  /-- the target's object-format and service-stub contract -/
  format : LinkFormat L run
  /-- validity of `policy` for `run` -/
  policyValid : ServicePolicyValid L run policy
  /-- the program's compiles -/
  compiles : Steps L.toolchain run.units steps
  /-- no two units declare a symbol -/
  distinct : (declaredSymbols (run.cUnits ++ run.units)).Nodup
  /-- the C units declare nothing -/
  cDeclare : ∀ c ∈ run.cUnits, c.interface.exports = []
  /-- width bits match wordBits -/
  hbits : L.width.bits = L.wordBits

namespace RunLink

variable {L : LinkTarget} {run : HeadlineRun} {steps : List CompileStep}

/-- The program a run links: its machine, the code of the loaded image, the addresses of the
exports, and the signatures, stacks and costs of the units' declarations, where a symbol no unit
declares, a C function, may use the stack of its return address. -/
@[expose]
public def program (link : RunLink L run steps) : ProgramCode L where
  hbits := link.hbits
  stackPad := link.policy.stackPad
  servicesEnabled := link.policy.servicesEnabled
  env := run.env L
  code := link.img.code
  symbolAddr := link.img.symbolAddr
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
    link.program.symbolAddr sym = run.built.cAddress L.toolchain run.config sym :=
  link.img.symbolAddr_eq run.built link.linkedUnits.objects rfl rfl sym

variable {link : RunLink L run steps}

/-- The program's code is placed in the loaded memory, on the run's machine. -/
public theorem codeIn (link : RunLink L run steps) (linked : run.CLinked L) :
    L.CodeIn (run.env L) run.loaded.memory link.program.code :=
  link.img.codeIn (run.env L) linked.executable

/-- Proof-only outcome of placing a function from a unit's object inside `link.program`. -/
private structure FnCodePlaced (link : RunLink L run steps) (fn : PlacedFn) (addr : Nat)
    (bytes : List UInt8) : Prop where
  /-- the symbol resolves to `addr` -/
  symbol : link.program.symbolAddr fn.name = some addr
  /-- `addr` is aligned to `L.codeAlign` -/
  aligned : L.codeAlign ∣ addr
  /-- the function's symbol is not an OS service symbol -/
  notService : fn.name ∉ serviceSymbols L.toolchain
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
private theorem fn_code (ctx : FnCodeCtx link) :
    ∃ addr bytes, FnCodePlaced link ctx.fn addr bytes := by
  have unitFound :
    (run.cUnits ++ run.units)[run.cUnits.length + ctx.index]? = some ctx.step.unit := by
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, link.compiles.units]
    simp [ctx.found]
  have objectFound :
    ((run.cUnits ++ run.units).map (·.object) ++
          [link.linkedUnits.stub])[run.cUnits.length + ctx.index]? =
      some ctx.step.unit.object := by
    rw [List.getElem?_append_left (by simpa using (List.getElem?_eq_some_iff.mp unitFound).1),
      List.getElem?_map, unitFound]
    rfl
  obtain ⟨addr, bytes, hPlaced⟩ :=
    link.img.fn_placed (run.cUnits.length + ctx.index) ctx.step.unit.object ctx.fn objectFound
      ctx.placed ctx.relocsOk
  exact
    ⟨addr, bytes,
      ⟨hPlaced.symbol, hPlaced.aligned, hPlaced.notService, hPlaced.patched _ rfl rfl,
        hPlaced.piece⟩⟩

/-- Context for locating a concrete function of a compile step inside `steps`. This is a mix of
data and proof-only evidence. -/
private structure StepConcreteCtx (steps : List CompileStep) where
  /-- step position in `steps` -/
  index : Nat
  /-- compile step at `index` -/
  step : CompileStep
  /-- `steps[index]? = some step` -/
  found : steps[index]? = some step
  /-- concrete function in `step.module.fns` -/
  fn : Core.Fn
  /-- `fn` belongs to `step.module.fns` -/
  member : fn ∈ step.module.fns
  /-- `fn` is not generic -/
  plain : fn.params.isEmpty = true

/-- Every concrete function of a compile step is placed in `link.program`, and its name is not an
OS service symbol. -/
private theorem step_concrete_placed (link : RunLink L run steps) (proved : L.Facts)
    (ctx : StepConcreteCtx steps) :
    (∃ addr, link.program.symbolAddr ctx.fn.name = some addr) ∧
      ctx.fn.name ∉ serviceSymbols L.toolchain := by
  obtain ⟨position, fFound⟩ := List.getElem?_of_mem ctx.member
  obtain ⟨parts, stepFacts⟩ := (link.compiles.compile ctx.index ctx.step ctx.found).compiles.facts
  obtain ⟨compiled, _, hDecl⟩ := stepFacts.declared position ctx.fn fFound ctx.plain
  obtain ⟨_, compiledOk, -⟩ := hDecl
  have allocated := (Driver.compiledFn_facts compiledOk).allocated
  obtain ⟨instrs, asm, hem⟩ :=
    emitModule_fn proved ⟨parts.allocated, parts.object, stepFacts.facts.emitted⟩
      (List.mem_of_find?_eq_some allocated)
  obtain ⟨fn, hmatch⟩ := hem.placed
  have placed : FnPlaced L.textLayout ctx.step.unit.object fn := by
    rw [stepFacts.object]
    exact hmatch.placed
  obtain ⟨addr, _, hcode⟩ :=
    fn_code (link := link)
      ⟨ctx.index, ctx.step, ctx.found, fn, placed, by
        rw [hmatch.asmEq]
        exact proved.relocs instrs _ hem.assembled⟩
  have sameName : compiled.allocated.name = ctx.fn.name := by simpa using List.find?_some allocated
  have fnName : fn.name = ctx.fn.name := hmatch.nameEq.trans sameName
  have hSym : link.program.symbolAddr ctx.fn.name = some addr := by
    rw [← fnName]
    exact hcode.symbol
  have hNot : ctx.fn.name ∉ serviceSymbols L.toolchain := by
    rw [← fnName]
    exact hcode.notService
  exact ⟨⟨addr, hSym⟩, hNot⟩

/-- A symbol a unit declares of a function that is not generic names a function of a compile's
module, which the program places and which is not an OS service symbol. -/
theorem decl_placed (link : RunLink L run steps) (proved : L.Facts) {decl : Core.Decl}
    (member : decl ∈ CompiledUnit.exports run.units) (plain : decl.generic = none) :
    (∃ step ∈ steps, ∃ f ∈ step.module.fns, f.name = decl.name ∧ f.params.isEmpty = true) ∧
      (∃ addr, link.program.symbolAddr decl.name = some addr) ∧
      decl.name ∉ serviceSymbols L.toolchain := by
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
  obtain ⟨addrIn, notSvc⟩ :=
    link.step_concrete_placed proved ⟨index, step, found, f, List.mem_of_getElem? fFound, concrete⟩
  rw [fName] at addrIn notSvc
  exact ⟨⟨step, stepMem, f, List.mem_of_getElem? fFound, fName, concrete⟩, addrIn, notSvc⟩

/-- Every generic declaration exported by `run.units` has zero stack, no sized cost, and positive
constant cost. -/
private theorem generic_meta (link : RunLink L run steps) {d : Core.Decl}
    (member : d ∈ CompiledUnit.exports run.units) (hgen : d.generic ≠ none) :
    d.stack = 0 ∧ d.sizeCost = none ∧ 1 ≤ d.cost.const := by
  rw [link.compiles.units] at member
  obtain ⟨_, hMap, hdu⟩ := List.mem_flatMap.mp member
  obtain ⟨step, stepMem, rfl⟩ := List.mem_map.mp hMap
  obtain ⟨index, found⟩ := List.getElem?_of_mem stepMem
  exact compileStep_generic_meta (link.compiles.compile index step found).compiles d hdu hgen

/-- Any exported declaration whose name is an OS service symbol must be generic. -/
private theorem service_decl_generic (link : RunLink L run steps) (proved : L.Facts) {d : Core.Decl}
    (member : d ∈ CompiledUnit.exports run.units) (hSvc : d.name ∈ serviceSymbols L.toolchain) :
    d.generic ≠ none := fun hplain => (link.decl_placed proved member hplain).2.2 hSvc

/-- No OS service symbol is placed at a C entry address in `link.program`. -/
private theorem service_noC (link : RunLink L run steps) (linked : run.CLinked L) {sym : String}
    (hSvc : sym ∈ serviceSymbols L.toolchain) {addr : Nat}
    (placed : link.program.symbolAddr sym = some addr) : L.cCall link.program.env addr = none := by
  have below := link.img.serviceAddr_lt sym hSvc addr placed
  have atBuild : run.built.cAddress L.toolchain run.config sym = some addr := by
    rw [← link.symbolAddr_eq]
    exact placed
  exact linked.osApart sym hSvc addr atBuild below

/-- Proof-only stack-room bounds for an OS service symbol in `link.program`. -/
private structure ServiceStackBounds (link : RunLink L run steps) (sym : String) : Prop where
  /-- at least `L.retBytes` bytes of stack room -/
  retLe : L.retBytes ≤ link.program.symbolStack sym
  /-- at most `Driver.cStack` bytes of declared stack -/
  leCStack : link.program.symbolStack sym ≤ Driver.cStack
  /-- meets `link.policy.serviceMinStack` with `link.policy.stackPad` when services are enabled -/
  enabledMin :
    link.policy.servicesEnabled = true →
      link.policy.serviceMinStack ≤ link.program.symbolStack sym + link.policy.stackPad

/-- Every OS service symbol has at least `L.retBytes` and at most `Driver.cStack` stack room in
`link.program`, and meets `link.policy.serviceMinStack` with `link.policy.stackPad` when service
calls are enabled. -/
private theorem service_stack_bounds (link : RunLink L run steps) (proved : L.Facts) {sym : String}
    (hSvc : sym ∈ serviceSymbols L.toolchain) : ServiceStackBounds link sym := by
  cases hf : Core.Decl.find? (CompiledUnit.exports run.units) sym with
  | none =>
    refine ⟨?_, ?_, ?_⟩
    · simp only [program, hf, Option.map_none, Option.getD_none]
      exact Nat.le_trans proved.retBytes_le (by decide)
    · simp only [program, hf, Option.map_none, Option.getD_none]
      exact Nat.le_refl _
    · simp only [program, hf, Option.map_none, Option.getD_none]
      exact link.policyValid.enabledStack
  | some d =>
    have hname : d.name = sym := by simpa using List.find?_some hf
    have hSvcD : d.name ∈ serviceSymbols L.toolchain := by
      rw [hname]
      exact hSvc
    have hMem := List.mem_of_find?_eq_some hf
    have hgen := link.service_decl_generic proved hMem hSvcD
    have hMeta := link.generic_meta hMem hgen
    have hSh := link.policyValid.shadowOk d hMem hSvcD hgen hMeta.2.2
    exact
      ⟨by simpa [program, hf] using hSh.1, by simp [program, hf, hMeta.1], fun hEn => by
        simpa [program, hf] using hSh.2.1 hEn⟩

/-- Every OS service symbol has no sized cost bound and any constant cost bound is at least
`link.policy.serviceSteps`. -/
private theorem service_cost_bounds (link : RunLink L run steps) (proved : L.Facts) {sym : String}
    (hSvc : sym ∈ serviceSymbols L.toolchain) :
    link.program.symbolSized sym = none ∧
      ∀ c, link.program.symbolCost sym = some c → link.policy.serviceSteps ≤ c := by
  cases hf : Core.Decl.find? (CompiledUnit.exports run.units) sym with
  | none => simp [program, hf]
  | some d =>
    have hname : d.name = sym := by simpa using List.find?_some hf
    have hSvcD : d.name ∈ serviceSymbols L.toolchain := by
      rw [hname]
      exact hSvc
    have hMem := List.mem_of_find?_eq_some hf
    have hgen := link.service_decl_generic proved hMem hSvcD
    have hMeta := link.generic_meta hMem hgen
    have hSh := link.policyValid.shadowOk d hMem hSvcD hgen hMeta.2.2
    refine ⟨by simp [program, hf, hMeta.2.1], fun c hc => ?_⟩
    simp only [program, hf, Option.bind_some, Core.Decl.bound] at hc
    split at hc <;> cases hc
    exact hSh.2.2

/-- The OS service stubs of `L` satisfy `ServiceProgramSpec` in `link.program`. -/
theorem serviceProgramSpec (proved : L.Facts) (linked : run.CLinked L) :
    ServiceProgramSpec link.program
    where
  guarded :=
    let ⟨guard, hSpec, hCore⟩ := link.format.serviceGuard
    ⟨guard, hSpec, hCore⟩
  syscalls := linked.syscalls
  noC sym hSvc addr placed := link.service_noC linked hSvc placed
  stackRoom sym hSvc := (link.service_stack_bounds proved hSvc).retLe
  stackLe sym hSvc := (link.service_stack_bounds proved hSvc).leCStack
  noSized sym hSvc := (link.service_cost_bounds proved hSvc).1
  realises hEn sym hSvc addr calls placed := by
    have hReal :=
      link.img.serviceRealises hEn linked.oracle linked.syscalls linked.executable
        (fun s hs a hp => link.service_noC linked hs hp) sym hSvc addr
        (link.program.symbolStack sym + link.policy.stackPad) (link.program.symbolCost sym) calls
        placed ((link.service_stack_bounds proved hSvc).enabledMin hEn)
        (link.service_cost_bounds proved hSvc).2
    simpa only [program, linked.oracle] using hReal

/-- Neither a concrete function of `step` nor a concrete declaration in `step.known` names an OS
service symbol. -/
private theorem unitPlaced_declsNotService (link : RunLink L run steps) (proved : L.Facts)
    {index : Nat} {step : CompileStep} (found : steps[index]? = some step) :
    (∀ f ∈ step.module.fns, f.params.isEmpty = true → f.name ∉ serviceSymbols L.toolchain) ∧
      ∀ decl ∈ step.known, decl.generic = none → decl.name ∉ serviceSymbols L.toolchain := by
  have after := link.compiles.compile index step found
  refine
    ⟨fun f fMem plain => (link.step_concrete_placed proved ⟨index, step, found, f, fMem, plain⟩).2,
      fun decl declMem plain => ?_⟩
  obtain ⟨unit, unitMem, inExp⟩ := List.mem_flatMap.mp (after.imports decl declMem)
  have exported : decl ∈ CompiledUnit.exports run.units := by
    rw [link.compiles.units]
    exact List.mem_flatMap.mpr ⟨unit, ((List.take_sublist index steps).map _).subset unitMem, inExp⟩
  exact (link.decl_placed proved exported plain).2.2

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
      rw [show link.program.env = run.env L from rfl, linked.syscalls],
      link.serviceProgramSpec proved linked, link.unitPlaced_declsNotService proved found,
      fun hDis parts partsOk allocated member sym hCall => ?_⟩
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
      fn_code ⟨index, step, found, fn, placed, proved.relocs instrs _ hem.assembled⟩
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
  · obtain ⟨parts', stepFacts⟩ := after.compiles.facts
    have hEq : parts = parts' := Except.ok.inj (partsOk.symm.trans stepFacts.partsOk)
    subst hEq
    exact
      link.policyValid.noDisabledService hDis step stepUnit parts partsOk stepFacts.object allocated
        member sym hCall

end RunLink

/-- The linking and loading assumptions of a run under a `LinkFormat` yield a `RunLink`. -/
private theorem runLink_of {L : LinkTarget} {run : HeadlineRun} {steps : List CompileStep}
    (proved : L.Facts) (format : LinkFormat L run)
    (ready : run.Assumptions L.target ∧ Steps L.toolchain run.units steps) :
    Nonempty (RunLink L run steps) := by
  obtain ⟨linkedUnits⟩ := linkUnits_linked ready.1.links
  have loads := ready.1.loads
  rw [linkedUnits.executable] at loads
  obtain ⟨policy, policyValid, hImg⟩ := format.policyAndImage
  obtain ⟨img⟩ :=
    hImg ((run.cUnits ++ run.units).map (·.object) ++ [linkedUnits.stub])
      { entry := L.toolchain.entrySymbol, cSymbols := run.built.cSymbols } run.built.image rfl
      linkedUnits.linked loads
  exact
    ⟨{ linkedUnits, policy, img, format, policyValid, compiles := ready.2,
       distinct := (linkUnits_symbols ready.1.links).1, cDeclare := ready.1.cDeclare,
       hbits := L.width_bits proved.wordBits_eq }⟩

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
  have stubOk := link.linkedUnits.stubOk
  simp only [Bytes.bind_eq_ok, Bytes.ite_eq_ok, Bytes.throw_eq_ok, false_and, exists_false,
    and_false, false_or] at stubOk
  obtain ⟨-, asm, hStub⟩ := stubOk
  obtain ⟨fn, hmatch⟩ :=
    placeObject_fn_of proved
      ⟨[(L.os.entrySymbol, asm)], _, link.linkedUnits.stub, hStub.2, by simpa using ⟨_, hStub.1⟩⟩
      List.mem_cons_self
  have asmEq := hmatch.asmEq
  subst asmEq
  have stubFound :
    ((run.cUnits ++ run.units).map (·.object) ++
          [link.linkedUnits.stub])[(run.cUnits ++ run.units).length]? =
      some link.linkedUnits.stub := by
    simp
  obtain ⟨addr, bytes, hPlaced⟩ :=
    link.img.fn_placed (run.cUnits ++ run.units).length link.linkedUnits.stub fn stubFound
      hmatch.placed (proved.relocs _ _ hStub.1)
  have hStartSym : link.img.symbolAddr L.toolchain.entrySymbol = some addr := by
    change link.img.symbolAddr L.os.entrySymbol = some addr
    rw [← hmatch.nameEq]
    exact hPlaced.symbol
  have hEntrySym := link.img.entry_symbolAddr
  obtain rfl : addr = run.loaded.entry := Option.some.inj (hStartSym.symm.trans hEntrySym)
  exact
    ⟨{  placement := link.program.placementAt run.loaded.entry
        asm := fn.asm
        bytes := bytes
        assembled := hStub.1
        aligned := Nat.mod_eq_zero_of_dvd hPlaced.aligned
        patched := (proved.patch_eq _ _ _ hStub.1).trans (hPlaced.patched _ rfl rfl)
        piece := hPlaced.piece
        start := by
          simp only [Backend.SelTarget.codeAddr, proved.offset_zero _ _ hStub.1, Nat.add_zero]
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
      L.stubStack (run.rootBytes L.width) +
          (ctx.link.program.symbolStack sym + ctx.link.program.stackPad) ≤
        run.config.stackSize ∧
      ∀ bound,
        run.built.stackBound = some bound →
          L.stubStack (run.rootBytes L.width) +
              (ctx.link.program.symbolStack sym + ctx.link.program.stackPad) ≤
            bound := by
  have initFound := ctx.link.linkedUnits.initFound
  have stepFound := ctx.link.linkedUnits.stepFound
  rw [ctx.link.exports_eq] at initFound stepFound
  obtain ⟨decl, found, hDecl⟩ :
    ∃ decl,
      Core.Decl.find? (CompiledUnit.exports run.units) sym = some decl ∧
        decl.sig = run.entry.reactorSig ∧
        decl.stack ≤ max ctx.link.linkedUnits.init.stack ctx.link.linkedUnits.step.stack ∧
        decl.generic = none :=
    by
    rcases isEntry with rfl | rfl
    · exact
        ⟨_, initFound, ctx.link.linkedUnits.initSig, Nat.le_max_left _ _,
          ctx.link.linkedUnits.initPlain⟩
    · exact
        ⟨_, stepFound, ctx.link.linkedUnits.stepSig, Nat.le_max_right _ _,
          ctx.link.linkedUnits.stepPlain⟩
  have sig := hDecl.1
  have stackLe := hDecl.2.1
  have plain := hDecl.2.2
  have named : decl.name = sym := by simpa using List.find?_some found
  obtain ⟨fnIn, addrIn, -⟩ :=
    ctx.link.decl_placed ctx.proved (List.mem_of_find?_eq_some found) plain
  rw [named] at fnIn addrIn
  have codeStack := ctx.link.linkedUnits.codeStack
  have headroom := ctx.link.policyValid.headroom ctx.assumptions.stackFits
  simp only [RunLink.program, found, Option.map_some, Option.getD_some]
  refine ⟨fnIn, addrIn, by rw [sig], ?_, fun bound isBound => ?_⟩
  · simp only [HeadlineRun.rootBytes]
    omega
  · have hZero := ctx.link.policyValid.boundedZero (by simp [isBound])
    rw [ctx.link.linkedUnits.stackBound bound isBound, codeStack, hZero]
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
  have initFound := link.linkedUnits.initFound
  have stepFound := link.linkedUnits.stepFound
  rw [link.exports_eq] at initFound stepFound
  refine ⟨?_, ?_⟩
  · intro bound isBound
    have hBound := link.linkedUnits.stepBound bound isBound
    have hpow :=
      le_powerOfTwoAbove
        (max ((L.stubSteps (run.entry.root.size L.width)).1 + link.linkedUnits.init.cost.const)
          ((L.stubSteps (run.entry.root.size L.width)).2 + link.linkedUnits.step.cost.const))
    refine
      ⟨link.linkedUnits.init.cost.const, by
        simp [RunLink.program, initFound, Core.Decl.bound, hBound.1, hBound.2.2.1], ?_⟩
    rw [hBound.2.2.2.2]
    simp only [HeadlineRun.rootBytes]
    omega
  · intro bound isBound
    have hBound := link.linkedUnits.stepBound bound isBound
    have hpow :=
      le_powerOfTwoAbove
        (max ((L.stubSteps (run.entry.root.size L.width)).1 + link.linkedUnits.init.cost.const)
          ((L.stubSteps (run.entry.root.size L.width)).2 + link.linkedUnits.step.cost.const))
    refine
      ⟨link.linkedUnits.step.cost.const, by
        simp [RunLink.program, stepFound, Core.Decl.bound, hBound.2.1, hBound.2.2.2.1], ?_⟩
    rw [hBound.2.2.2.2]
    simp only [HeadlineRun.rootBytes]
    omega

/-- Proof-only premises of `programBuilt` for a linked run and its compile steps. -/
public structure ProgramBuiltPremises (L : LinkTarget) (run : HeadlineRun)
    (steps : List CompileStep) : Prop where
  /-- the target's soundness facts hold -/
  proved : L.Facts
  /-- the target's object format and OS service stubs satisfy `LinkFormat` for `run` -/
  format : LinkFormat L run
  /-- the run satisfies the headline assumptions -/
  assumptions : run.Assumptions L.target
  /-- the run satisfies the C-linking contract -/
  linked : run.CLinked L
  /-- the run's units come from `steps` -/
  compiles : Steps L.toolchain run.units steps

/-- The link and the loader give every run of a linked program what `ProgramBuilt` lists. The
link joins the C units' objects, the units' and the reactor's, `linkUnits_linked`, and `format`
produces a `LoadedImage` whose `fn_placed` places each function of each unit's object and the
reactor's code at their symbols' addresses, the reactor's at the entry symbol, which is the
loader's entry. The stacks of `init` and `step` are within the code's stack, which fits the
loader's stack region, and within the stack bound when there is one. -/
public theorem programBuilt {L : LinkTarget} {run : HeadlineRun} {steps : List CompileStep}
    (premises : ProgramBuiltPremises L run steps) : Nonempty (ProgramBuilt L run steps) := by
  obtain ⟨link⟩ :=
    runLink_of premises.proved premises.format ⟨premises.assumptions, premises.compiles⟩
  obtain ⟨stub⟩ := stubPlacement_of premises.proved link
  have hSteps := programBuilt_steps link
  refine
    ⟨{  program := link.program
        env := rfl
        core := rfl
        units := fun step member =>
          link.unitPlaced premises.proved premises.linked (List.getElem?_of_mem member).choose_spec
        services := link.serviceProgramSpec premises.proved premises.linked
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
