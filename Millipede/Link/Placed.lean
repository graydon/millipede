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

/-- An object of assembled functions holds each of them as `FnPlaced` says, when the target's
assembled code has relocations that fit it. -/
public theorem placeObject_fn_of {L : LinkTarget} (proved : L.Facts)
    {assembled : List (String × Backend.AsmOut)} {externs : List String} {obj : Obj.Object}
    (ok : placeObject L.textLayout assembled externs = .ok obj)
    (assembledOk : ∀ item ∈ assembled, ∃ instrs, L.assemble instrs = .ok item.2) {name : String}
    {asm : Backend.AsmOut} (member : (name, asm) ∈ assembled) :
    ∃ fn : PlacedFn, fn.name = name ∧ fn.asm = asm ∧ FnPlaced L.textLayout obj fn :=
  Backend.placeObject_fn ok proved.fnAlign_pos
    (fun item itemMem reloc relocMem => by
      obtain ⟨instrs, assembled⟩ := assembledOk item itemMem
      exact (proved.relocs instrs _ assembled reloc relocMem).2)
    member

/-- The object of a module holds each of its functions, selected and assembled, as `FnPlaced`
says. -/
public theorem emitModule_fn {L : LinkTarget} (proved : L.Facts) {mod : Lin.Module (Lin.Loc L.Reg)}
    {obj : Obj.Object} (emitted : L.toolchain.emit mod = .ok obj) {f : Lin.Fn (Lin.Loc L.Reg)}
    (member : f ∈ mod.fns) :
    ∃ (instrs : List L.Instr) (asm : Backend.AsmOut),
      L.kit.select f = .ok instrs ∧
        L.assemble instrs = .ok asm ∧
        ∃ fn : PlacedFn, fn.name = f.name ∧ fn.asm = asm ∧ FnPlaced L.textLayout obj fn := by
  simp only [Backend.emitModule, Bytes.bind_eq_ok, Bytes.ite_eq_ok, Bytes.throw_eq_ok, false_and,
    exists_false, and_false, false_or] at emitted
  obtain ⟨assembled, assembledOk, -, placed⟩ := emitted
  have each {g item}
    (ok :
      (do
          let asm ←
            (do
                L.assemble (← L.kit.select g));
          pure (g.name, asm) : Except String (String × Backend.AsmOut)) =
        .ok item) :
    ∃ instrs, L.kit.select g = .ok instrs ∧ L.assemble instrs = .ok item.2 ∧ item.1 = g.name := by
    simp only [Bytes.bind_eq_ok, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨asm, ⟨instrs, selected, assembled⟩, rfl⟩ := ok
    exact ⟨instrs, selected, assembled, rfl⟩
  obtain ⟨item, itemMem, itemOk⟩ := mapM_ok_mem assembledOk f member
  obtain ⟨instrs, selected, assembled, named⟩ := each itemOk
  obtain ⟨fn, fnName, fnAsm, fnPlaced⟩ :=
    placeObject_fn_of proved placed
      (fun other otherMem =>
        let ⟨_, _, gOk⟩ := mapM_ok_result assembledOk other otherMem
        let ⟨instrs, _, assembled, _⟩ := each gOk
        ⟨instrs, assembled⟩)
      (by simpa using itemMem)
  exact ⟨instrs, item.2, selected, assembled, fn, fnName.trans named, fnAsm, fnPlaced⟩

/-- The field of a relative relocation written for an image moved by the load bias is the field
written for the unmoved image, because it depends on the difference of two addresses. -/
theorem relocField_shift {kind : Obj.RelocKind} (relative : kind.isAbsolute = false)
    {bias target place : Nat} {addend : Int} {piMoved pi : Bool} {field : List UInt8}
    (written : relocField { kind, target, place, addend } pi = .ok field) :
    relocField { kind, target := bias + target, place := bias + place, addend } piMoved =
      .ok field := by
  have same :
    ((bias + target : Nat) : Int) + addend - ((bias + place : Nat) : Int) =
      (target : Int) + addend - place := by
    push_cast; omega
  cases kind with
  | abs32 | abs64 => exact Bool.noConfusion relative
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
    obtain ⟨middle, middleOk, _, restOk, rfl⟩ := sourced
    simp only [List.mapM_cons, Bytes.bind_eq_ok, pure, Except.pure, Except.ok.injEq] at fixed
    obtain ⟨fix, fixOk, _, fixRestOk, rfl⟩ := fixed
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
  /-- each mapping covers its bytes and ends below `2^32` (for 32-bit) or at or below `2^47` (for 64-bit) -/
  sized :
    ∀ mapping ∈ loaded.mappings,
      mapping.bytes.length ≤ mapping.region.size ∧
        mapping.region.base + mapping.region.size ≤
          (match opts.machine.width with | .w32 => 2 ^ 32 - 1 | .w64 => 2 ^ 47)
  /-- the load bias of a position independent image is a multiple of the page size -/
  biasAligned : image.positionIndependent = true → config.loadBias % Elf.pageSize = 0

namespace LoadedLink

variable (l : LoadedLink)

/-- The address the loader adds to every address of the image. -/
@[expose] public def bias : Nat :=
  if l.image.positionIndependent then l.config.loadBias else 0

/-- The bias is a multiple of the page size, because it is zero or the configuration's. -/
theorem bias_aligned : l.bias % Elf.pageSize = 0 := by
  unfold bias
  split
  · exact l.biasAligned ‹_›
  · rfl

/-- The address of a symbol in the loaded image: its export's, moved by the bias. -/
@[expose] public def symbolAddr (sym : String) : Option Nat :=
  (l.resolution.exports.find? fun ex => decide (ex.name = sym)).map (l.bias + ·.addr)

/-- The code of a loaded image: every part of each segment of code, at its address. -/
@[expose] public def textCode : List CodePiece :=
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
  obtain ⟨-, -, -, -, -, -, -, -, -, -, noImports⟩ := link_ok ⟨_, _, _, l.linked⟩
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
  have below47 : l.bias + seg.vaddr + seg.memSize ≤ 2 ^ 47 := by
    split at below <;> omega
  refine ⟨mapped, covers, below47, fun {low count} inside => ?_⟩
  have disjoint := l.disjoint
  rw [loaded_eq] at disjoint ⊢
  apply
    List.ext_getElem
      (by
        simp [Memory.readBytes]; omega)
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
      (match l.opts.machine.width with | .w32 => 2 ^ 32 - 1 | .w64 => 2 ^ 47) < 2 ^ L.wordBits) :
    L.CodeIn env l.loaded.memory l.textCode := by
  intro piece member
  simp only [textCode, List.mem_flatMap, List.mem_filter, List.mem_range, List.mem_map,
    beq_iff_eq] at member
  obtain ⟨seg, ⟨segMem, text⟩, low, lowLt, count, countLt, rfl⟩ := member
  obtain ⟨mapped, covers, _, reads⟩ := segment_mapped segMem
  have below :
      l.bias + seg.vaddr + seg.memSize ≤
        (match l.opts.machine.width with | .w32 => 2 ^ 32 - 1 | .w64 => 2 ^ 47) :=
    (l.sized _ mapped).2
  have inside : low + count ≤ seg.bytes.length := by omega
  have length : ((seg.bytes.drop low).take count).length = count := by
    simp; omega
  -- every address of the piece is in the segment's mapping
  have contains :
    ∀ i < count,
      (imageMapping l.bias seg).region.contains (l.bias + seg.vaddr + low + i) = true := by
    intro i lt
    simp only [imageMapping, Region.contains, Bool.and_eq_true]
    exact ⟨decide_eq_true (by omega), decide_eq_true (by omega)⟩
  have belowBits := Nat.lt_of_le_of_lt below bound_lt
  have hpiece :
    l.bias + seg.vaddr + low + ((seg.bytes.drop low).take count).length < 2 ^ L.wordBits := by
    rw [length]; exact Nat.lt_of_le_of_lt (by omega) belowBits
  refine
    ⟨by
      rw [length]; exact reads inside, ?_, ?_, hpiece⟩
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
      obtain ⟨region, regionMem, writable, inside⟩ := writes 0 (by omega)
      have same :=
        regions_eq disjoint regionMem
          (List.mem_map_of_mem (List.mem_append_left _ (List.mem_map_of_mem segMem))) inside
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
  /-- the bytes are the function's patched for a placement at the address with the image's symbols -/
  patched :
    ∀ placement : Placement,
      placement.codeBase = addr →
        placement.symbolAddr = l.symbolAddr → Backend.patchedBytes placement fn.asm = some bytes
  /-- the bytes are a piece of the image's code -/
  piece : ⟨addr, bytes⟩ ∈ l.textCode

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
public theorem fn_placed {layout : Backend.TextLayout} {position : Nat} {obj : Obj.Object} {fn : PlacedFn}
    (found : l.objects[position]? = some obj) (placed : FnPlaced layout obj fn)
    (relocsOk :
      ∀ reloc ∈ fn.asm.relocs,
        reloc.kind.isAbsolute = false ∧ reloc.offset + fieldWidth reloc.kind ≤ fn.asm.bytes.length)
    (positive : 0 < layout.fnAlign) (dividesPage : layout.fnAlign ∣ Elf.pageSize) :
    ∃ addr bytes, FnAt l layout.fnAlign fn addr bytes := by
  obtain ⟨text, sections, fnFits, fnBytes⟩ := placed.text
  -- the function's symbol is exported at its section's address plus its offset
  obtain ⟨index, symFound⟩ := List.getElem?_of_mem placed.symbol
  obtain ⟨ex, exFound, -, exAddr⟩ := resolve_find l.resolved found symFound rfl
  obtain ⟨base, baseIs, exIs⟩ := exAddr _ rfl
  simp only [Nat.zero_add, sectionAddress, Option.map_eq_some_iff] at baseIs
  obtain ⟨sec, secFound, rfl⟩ := baseIs
  have secIs := List.find?_some secFound
  simp only [Bool.and_eq_true, decide_eq_true_eq] at secIs
  obtain ⟨run, runMem, inRun⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some secFound)
  -- the section is the object's `.text`, in the run of code
  obtain ⟨checked, -⟩ := link_ok ⟨_, _, _, l.linked⟩
  obtain ⟨-, kindIs⟩ := layoutRuns_runPlaced checked run runMem
  obtain ⟨obj', objFound, secAt⟩ :=
    mem_sectionRefs (List.mem_filter.mp (mem_placeRun ((layoutRuns_placed run runMem) ▸ inRun))).1
  rw [secIs.1, found] at objFound
  cases objFound
  rw [secIs.2, sections] at secAt
  simp only [List.getElem?_cons_zero, Option.some.injEq] at secAt
  have isText : run.kind = .text := by rw [← kindIs sec inRun, ← secAt]
  -- the linker patches the section into a segment of code
  obtain
    ⟨resolution, resolved, segment, segMem, segKind, segBelow, bytes, linked, segFits, slice⟩ :=
    link_section ⟨_, _, _, l.linked⟩ runMem
      (by
        rw [isText]; decide)
      inRun
  rw [l.resolved] at resolved
  cases resolved
  have bytesLength := linkedSection_length linked
  obtain ⟨fixes, fixesOk, bytesIs⟩ := linkedSection_ok linked.linked
  have fixesFit := sectionFixes_fit linked.fits fixesOk
  have job : (PatchContext.sectionPatch ⟨l.opts, l.objects, l.resolution⟩ sec).obj = obj := by
    simp [PatchContext.sectionPatch, secIs.1, found]
  simp only [sectionFixes, job] at fixesOk
  rw [List.filter_eq_self.mpr
      (fun reloc member => by
        simp [placed.inText reloc member, PatchContext.sectionPatch, secIs.2])] at fixesOk
  obtain ⟨before, own, after, relocsIs, ownOk, outside⟩ := placed.relocs
  rw [relocsIs] at fixesOk
  obtain ⟨front, fixesAfter, frontOk, afterOk, rfl⟩ := mapM_append_ok fixesOk
  obtain ⟨fixesBefore, fixesOwn, beforeOk, ownFixesOk, rfl⟩ := mapM_append_ok frontOk
  -- each fix is at its relocation's offset, as wide as its field
  have fixAt :
    ∀ reloc fix,
      relocFix (PatchContext.sectionPatch ⟨l.opts, l.objects, l.resolution⟩ sec) reloc = .ok fix →
        fix.offset = reloc.offset ∧ fix.field.length = fieldWidth reloc.kind :=
    fun _ _ ok => ⟨(relocFix_ok ok).1, relocField_length (relocFix_ok ok).2⟩
  -- the function's own fixes lie inside it, and the others outside
  have ownInside :
    ∀ fix ∈ fixesOwn,
      fn.offset ≤ fix.offset ∧ fix.offset + fix.field.length ≤ fn.offset + fn.asm.bytes.length :=
    fun fix member => by
    obtain ⟨reloc, relocMem, fixed⟩ := mapM_ok_result ownFixesOk fix member
    obtain ⟨r, rMem, -, _, kind⟩ := Backend.fnRelocs_mem ownOk reloc relocMem
    obtain ⟨_, widthIs⟩ := fixAt reloc fix fixed
    have := (relocsOk r rMem).2
    rw [kind] at widthIs
    omega
  have othersOutside :
    ∀ fix ∈ fixesBefore ++ fixesAfter,
      (fix.offset + fix.field.length ≤ fn.offset ∨ fn.offset + fn.asm.bytes.length ≤ fix.offset) ∧
        0 < fix.field.length := by
    intro fix member
    obtain ⟨reloc, relocMem, fixed⟩ :
      ∃ reloc ∈ before ++ after,
        relocFix (PatchContext.sectionPatch ⟨l.opts, l.objects, l.resolution⟩ sec) reloc =
          .ok fix :=
      by
      rcases List.mem_append.mp member with h | h
      · obtain ⟨r, hm, hf⟩ := mapM_ok_result beforeOk fix h
        exact ⟨r, List.mem_append_left _ hm, hf⟩
      · obtain ⟨r, hm, hf⟩ := mapM_ok_result afterOk fix h
        exact ⟨r, List.mem_append_right _ hm, hf⟩
    obtain ⟨offsetIs, widthIs⟩ := fixAt reloc fix fixed
    exact
      ⟨by
        rw [offsetIs, widthIs]; exact outside reloc relocMem, by
        rw [widthIs]; cases reloc.kind <;> decide⟩
  have outsideNone :
    ∀ {list : List Fix},
      (∀ fix ∈ list, fix ∈ fixesBefore ++ fixesAfter) →
        list.filterMap (Fix.shiftIn fn.offset fn.asm.bytes.length) = [] :=
    fun sub =>
    List.filterMap_eq_nil_iff.mpr fun fix member => by
      obtain ⟨out, pos⟩ := othersOutside fix (sub fix member)
      simp only [Fix.shiftIn]
      split <;>
        first
        | rfl
        | omega
  have window :
    (bytes.drop fn.offset).take fn.asm.bytes.length =
      patchAll fn.asm.bytes (fixesOwn.filterMap (Fix.shiftIn fn.offset fn.asm.bytes.length)) := by
    rw [bytesIs,
      window_patchAll
        (fun fix member => by simpa [PatchContext.sectionPatch, ← secAt] using fixesFit fix member)
        (fun fix member => by
          simp only [List.mem_append] at member
          rcases member with (h | h) | h
          · exact Or.inr (othersOutside fix (List.mem_append_left _ h)).1
          · exact Or.inl (ownInside fix h)
          · exact Or.inr (othersOutside fix (List.mem_append_right _ h)).1),
      ← secAt, fnBytes]
    simp only [List.filterMap_append, outsideNone (fun _ => List.mem_append_left _),
      outsideNone (fun _ => List.mem_append_right _), List.nil_append, List.append_nil]
  -- the fold of `patchedBytes` writes the fields the function's own fixes hold
  have patched :
    ∀ placement : Placement,
      placement.codeBase = l.bias + (sec.addr + fn.offset) →
        placement.symbolAddr = l.symbolAddr →
        Backend.patchedBytes placement fn.asm =
          some
            (patchAll fn.asm.bytes
              (fixesOwn.filterMap (Fix.shiftIn fn.offset fn.asm.bytes.length))) := by
    intro placement codeBase symbols
    refine foldlM_patchAll _ ?_ ownOk ownFixesOk
    intro r rMem reloc fix sourced fixed
    split at sourced
    · rename_i symIdx symIs
      cases sourced
      obtain ⟨symLt, named, -⟩ := List.findIdx?_eq_some_iff_getElem.mp symIs
      simp only [beq_iff_eq] at named
      obtain ⟨ex', ex'Found, ex'Addr, -⟩ :=
        resolve_find l.resolved found (List.getElem?_eq_getElem symLt)
          (placed.global _ (List.getElem_mem symLt))
      obtain ⟨offsetIs, written⟩ := relocFix_ok fixed
      obtain ⟨relative, fits⟩ := relocsOk r rMem
      simp only [SectionPatch.request, fieldRequest, PatchContext.sectionPatch, secIs.1,
        ex'Addr] at written
      have width := relocField_length written
      refine ⟨⟨r.offset, fix.field⟩, ?_, ?_⟩
      · simp only [Fix.shiftIn, offsetIs, width]
        rw [ite_eq_left (by omega)]
        simp
      intro bytes
      have target : placement.symbolAddr r.symbol = some (l.bias + ex'.addr) := by
        rw [symbols, symbolAddr, ← named, ex'Found]; rfl
      have place :
        placement.codeBase + r.offset = l.bias + (sec.addr + (fn.offset + r.offset)) := by
        rw [codeBase]; omega
      have moved := relocField_shift (bias := l.bias) (piMoved := true) relative written
      simp only [target, Option.bind_some, Option.bind_eq_bind, place, moved, Except.toOption]
    · cases sourced
  -- memory holds the function's part of the segment at its symbol's address
  have length : bytes.length = text.length := by rw [bytesLength, ← secAt]
  have inside :
    sec.addr - segment.vaddr + fn.offset + fn.asm.bytes.length ≤ segment.bytes.length := by omega
  have piece := mem_textCode segMem (segKind.trans isText) inside
  have bytesAt :
    (segment.bytes.drop (sec.addr - segment.vaddr + fn.offset)).take fn.asm.bytes.length =
      (bytes.drop fn.offset).take fn.asm.bytes.length := by
    rw [← slice, List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega)]
  rw [bytesAt, window,
    show
      l.bias + segment.vaddr + (sec.addr - segment.vaddr + fn.offset) =
        l.bias + (sec.addr + fn.offset)
      by omega] at piece
  have sectionAligned : layout.fnAlign ∣ sec.addr := by
    have :=
      placeRun_aligned (layoutRuns_placed run runMem ▸ inRun)
        (by
          rw [← secAt]; exact positive)
    rwa [← secAt] at this
  have symbolIs : l.symbolAddr fn.name = some (l.bias + (sec.addr + fn.offset)) := by
    simp only [symbolAddr, Option.map_eq_some_iff]
    exact ⟨ex, exFound, by rw [exIs]⟩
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

/-- The link of units for a Linux target gives what `LinuxLinked` lists. -/
theorem linkUnits_linux {L : LinkTarget} {units : List CompiledUnit} {entry : ProgramEntry}
    {cSymbols : List (String × Nat)} {built : Build}
    (links : linkUnits L.toolchain units entry cSymbols = .ok built) :
    Nonempty (LinuxLinked L units entry built) := by
  simp only [linkUnits, Bytes.bind_eq_ok, Bytes.ite_eq_ok, Bytes.throw_eq_ok, false_and,
    exists_false, and_false, false_or] at links
  obtain ⟨_, _, _, _, init, initOk, step, stepOk, _, stub, stubOk, image, imageOk, ended⟩ := links
  obtain ⟨-, built'⟩ := ended.resolve_right not_false
  simp only [pure, Except.pure, Except.ok.injEq] at built'
  subst built'
  -- each entry function is declared with the reactor's signature
  have declOf :
    ∀ {sym : String} {decl : Core.Decl},
      (match Core.Decl.find? (CompiledUnit.exports units) sym with
          | none => Except.error (toString "link: no unit declares " ++ toString sym)
          | some decl =>
            if decl.sig = entry.reactorSig ∧ decl.generic = none then Except.ok decl
            else
              Except.error
                (toString "link: " ++ toString sym ++
                  toString " is generic or does not have the signature (&mut root) → Unit")) =
          .ok decl →
        Core.Decl.find? (CompiledUnit.exports units) sym = some decl ∧
          decl.sig = entry.reactorSig ∧ decl.generic = none := by
    intro sym decl ok
    split at ok
    · cases ok
    · rename_i found
      split at ok
      · cases ok
        exact ⟨found, by assumption⟩
      · cases ok
  obtain ⟨initFound, initSig, initPlain⟩ := declOf initOk
  obtain ⟨stepFound, stepSig, stepPlain⟩ := declOf stepOk
  simp only [LinkTarget.toolchain, ObjectFormat.elf, Bytes.bind_eq_ok, Bytes.ite_eq_ok,
    Bytes.throw_eq_ok, false_and, exists_false, and_false, false_or, pure, Except.pure,
    Except.ok.injEq] at imageOk
  obtain ⟨image', linked, fits, rfl⟩ := imageOk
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
    (match L.textLayout.machine.width with | .w32 => 2 ^ 32 - 1 | .w64 => 2 ^ 47) < 2 ^ L.wordBits

namespace RunLink

variable {L : LinkTarget} {run : HeadlineRun} {steps : List CompileStep}

/-- The program a run links: its machine, the code of the loaded image, the addresses of the
exports, and the signatures, stacks and costs of the units' declarations, where a symbol no unit
declares, a C function, may use the stack of its return address. -/
@[expose] public def program (link : RunLink L run steps) : ProgramCode L where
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
        rw [link.loaded]; exact linked.executable)
      (by rw [link.opts]; exact link.bound_lt)
  rw [link.loaded] at placed
  exact placed

/-- The code of every function of a unit's object, at its symbol's address. -/
theorem fn_code (proved : L.Facts) {index : Nat} {step : CompileStep}
    (found : steps[index]? = some step) {fn : PlacedFn}
    (placed : FnPlaced L.textLayout step.unit.object fn)
    (relocsOk :
      ∀ reloc ∈ fn.asm.relocs,
        reloc.kind.isAbsolute = false ∧ reloc.offset + fieldWidth reloc.kind ≤ fn.asm.bytes.length) :
    ∃ addr bytes,
      link.program.symbolAddr fn.name = some addr ∧
        L.codeAlign ∣ addr ∧
        Backend.patchedBytes (link.program.placementAt addr) fn.asm = some bytes ∧
        ⟨addr, bytes⟩ ∈ link.program.code := by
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
    ⟨addr, bytes, here.symbol, Nat.dvd_trans proved.codeAlign_dvd here.aligned,
      here.patched _ rfl rfl, here.piece⟩

/-- **The link places each module as `UnitPlaced` says**: each function of its object at its
symbol's address by `fn_placed`, where no C entry sits, because the function's symbol is one the
unit declares, and each declaration of the unit and of the compile is the one its symbol finds, by
`find_decl`. -/
theorem unitPlaced (proved : L.Facts) (linked : run.CLinked L) {index : Nat} {step : CompileStep}
    (found : steps[index]? = some step) : UnitPlaced link.program step := by
  have after := link.compiles.compile index step found
  have stepUnit : step.unit ∈ run.units := by
    rw [link.compiles.units]; exact List.mem_map_of_mem (List.mem_of_getElem? found)
  refine
    ⟨fun parts partsOk allocated member => ?_, fun decl member => ?_, by
      rw [show link.program.env = run.env L from rfl, linked.syscalls]⟩
  · obtain ⟨parts', stepFacts⟩ := after.compiles.facts
    have partsOk' := stepFacts.partsOk
    rw [partsOk] at partsOk'
    cases partsOk'
    obtain ⟨instrs, asm, selected, assembled, fn, named, rfl, placed⟩ :=
      emitModule_fn proved stepFacts.facts.emitted member
    rw [← stepFacts.object] at placed
    obtain ⟨addr, bytes, symbolIs, aligned, patched, piece⟩ :=
      fn_code proved found placed (proved.relocs instrs _ assembled)
    -- the function's symbol is one its unit declares, so no C entry is at its address
    have defined : fn.name ∈ step.unit.object.definedGlobals :=
      List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨placed.symbol, by simp⟩, rfl⟩
    obtain ⟨decl, declMember, declName⟩ := Driver.checkDefines_mem stepFacts.defines _ defined
    have declared : fn.name ∈ declaredSymbols (run.cUnits ++ run.units) := by
      rw [declaredSymbols, link.exports_eq, ← declName]
      exact List.mem_map_of_mem (List.mem_flatMap.mpr ⟨step.unit, stepUnit, declMember⟩)
    have below : addr < 2 ^ L.wordBits :=
      Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (link.codeIn linked _ piece).noWrap
    have noC :=
      linked.apart _ declared addr
        (by
          rw [← link.symbolAddr_eq]; exact symbolIs)
        below
    exact
      ⟨addr, named ▸ symbolIs, noC, instrs, fn.asm, bytes, selected, assembled,
        Nat.mod_eq_zero_of_dvd aligned, (proved.patch_eq instrs _ _ assembled).trans patched, piece⟩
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
  obtain ⟨compiled, -, -, compiledOk, -⟩ := stepFacts.declared position f fFound concrete
  have allocated := (Driver.compiledFn_facts compiledOk).allocated
  obtain ⟨addr, symbolIs, -⟩ :=
    (link.unitPlaced proved linked found).code parts stepFacts.partsOk compiled.allocated
      (List.mem_of_find?_eq_some allocated)
  have sameName := List.find?_some allocated
  simp only [decide_eq_true_eq] at sameName
  rw [sameName, fName] at symbolIs
  exact ⟨addr, symbolIs⟩

end RunLink

/-- **The link and the loader give every run of a linked program what `ProgramBuilt` lists.** The
link of a Linux target links the C units' objects, the units' and the reactor's, `linkUnits_linux`,
and the loader starts the image in its state, by `elf_verified`, so `fn_placed` places each function
of each unit's object and the reactor's code at their symbols' addresses, the reactor's at the entry
symbol, which is the loader's entry. The stacks of `init` and `step` are within the code's stack,
which fits the loader's stack region, and within the stack bound when there is one. -/
public theorem programBuilt {L : LinkTarget} (proved : L.Facts) {run : HeadlineRun}
    (assumptions : run.Assumptions L.target) (linked : run.CLinked L) {steps : List CompileStep}
    (compiles : Steps L.toolchain run.units steps) :
    Nonempty (ProgramBuilt L run steps) := by
  obtain ⟨linux⟩ := linkUnits_linux assumptions.links
  obtain ⟨-, resolution, resolved, -, -, start, startFound, -, entryIs, -, -⟩ :=
    link_ok ⟨_, _, _, linux.linked⟩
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
  let link : RunLink L run steps :=
    { link :=
        { objects := _, opts := _, image := run.built.image, resolution, config := run.config,
          loaded := run.loaded, linked := linux.linked, resolved, state, disjoint, sized,
          biasAligned := Elf.load_bias_aligned loads }
      linux, objects := rfl, opts := rfl, image := rfl, config := rfl, loaded := rfl, compiles,
      distinct := (linkUnits_symbols assumptions.links).1, cDeclare := assumptions.cDeclare,
      hbits := L.width_bits proved.wordBits_eq, bound_lt := proved.mappingBound_lt }
  have exports := link.exports_eq
  -- the reactor's object holds its code, which the link places at the entry symbol
  have stubOk := linux.stubOk
  simp only [Bytes.bind_eq_ok, Bytes.ite_eq_ok, Bytes.throw_eq_ok, false_and, exists_false,
    and_false, false_or] at stubOk
  obtain ⟨-, asm, assembled, placedOk⟩ := stubOk
  obtain ⟨fn, named, rfl, placed⟩ :=
    placeObject_fn_of proved placedOk (by simpa using ⟨_, assembled⟩) List.mem_cons_self
  have stubFound : link.link.objects[(run.cUnits ++ run.units).length]? = some linux.stub := by
    simp [link]
  obtain ⟨addr, bytes, here⟩ :=
    link.link.fn_placed stubFound placed (proved.relocs _ _ assembled) proved.fnAlign_pos
      proved.fnAlign_dvd_page
  have symbolIs := here.symbol
  simp only [LoadedLink.symbolAddr, named, Option.map_eq_some_iff] at symbolIs
  obtain ⟨start', startFound', rfl⟩ := symbolIs
  have aligned := here.aligned
  rw [startFound] at startFound'
  cases startFound'
  have entryAt : run.loaded.entry = link.link.bias + start.addr := by
    rw [← link.loaded, LoadedLink.loaded_eq]
    exact congrArg (link.link.bias + ·) entryIs
  have initFound := linux.initFound
  have stepFound := linux.stepFound
  rw [exports] at initFound stepFound
  refine
    ⟨{  program := link.program, env := rfl, core := rfl,
        units := fun step member =>
          link.unitPlaced proved linked (List.getElem?_of_mem member).choose_spec,
        placement := link.program.placementAt (link.link.bias + start.addr), asm := fn.asm, bytes,
        assembled := assembled,
        aligned := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans proved.codeAlign_dvd aligned),
        patched := (proved.patch_eq _ _ _ assembled).trans (here.patched _ rfl rfl),
        piece := here.piece,
        start := by
          simp only [Backend.SelTarget.codeAddr, proved.offset_zero _ _ assembled,
            Nat.add_zero, entryAt]
        code := rfl, symbols := rfl, codeIn := link.codeIn linked, addrs := link.symbolAddr_eq,
        cStack := fun sym absent => ?_, entries := ?_, initSteps := ?_, stepSteps := ?_ }⟩
  · -- no declaration names a symbol no unit declares
    have none : Core.Decl.find? (CompiledUnit.exports run.units) sym = none :=
      List.find?_eq_none.mpr fun decl member named =>
        absent <| by
          rw [← show decl.name = sym by simpa using named]
          exact List.mem_map_of_mem (f := Core.Decl.name) member
    simp [RunLink.program, none]
  · intro sym isEntry
    obtain ⟨decl, found, sig, stackLe, plain⟩ :
      ∃ decl,
        Core.Decl.find? (CompiledUnit.exports run.units) sym = some decl ∧
          decl.sig = run.entry.reactorSig ∧
          decl.stack ≤ max linux.init.stack linux.step.stack ∧ decl.generic = none :=
      by
      rcases isEntry with rfl | rfl
      · exact ⟨_, initFound, linux.initSig, Nat.le_max_left _ _, linux.initPlain⟩
      · exact ⟨_, stepFound, linux.stepSig, Nat.le_max_right _ _, linux.stepPlain⟩
    have named : decl.name = sym := by simpa using List.find?_some found
    obtain ⟨fnIn, addrIn⟩ := link.decl_placed proved linked (List.mem_of_find?_eq_some found) plain
    rw [named] at fnIn addrIn
    have codeStack := linux.codeStack
    have fits := assumptions.stackFits
    simp only [RunLink.program, found, Option.map_some, Option.getD_some]
    refine
      ⟨fnIn, addrIn, by rw [sig], by
        simp only [HeadlineRun.rootBytes]; omega, fun bound isBound => ?_⟩
    rw [linux.stackBound bound isBound, codeStack]
    simp only [HeadlineRun.rootBytes]
    omega
  all_goals
    intro bound isBound
    obtain ⟨initBounded, stepBounded, initConst, stepConst, rfl⟩ := linux.stepBound bound isBound
    have :=
      le_powerOfTwoAbove
        (max ((L.stubSteps (run.entry.root.size L.width)).1 + linux.init.cost.const)
          ((L.stubSteps (run.entry.root.size L.width)).2 + linux.step.cost.const))
    first
    |
      exact
        ⟨linux.init.cost.const, by
          simp [RunLink.program, initFound, Core.Decl.bound, initBounded, initConst], by
          simp only [HeadlineRun.rootBytes]; omega⟩
    |
      exact
        ⟨linux.step.cost.const, by
          simp [RunLink.program, stepFound, Core.Decl.bound, stepBounded, stepConst], by
          simp only [HeadlineRun.rootBytes]; omega⟩

end Millipede.Link
