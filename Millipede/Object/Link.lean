module

public import Millipede.Object.Image
public import Millipede.Core.Shape
public import Millipede.Object.Obj
public import Std.Data.HashMap
public import Std.Data.HashSet

@[expose] public section

/-!
# The linker

`link cfg objs` turns relocatable objects into a loadable image, in the following steps:

1. It merges the sections into three groups, in object order and section order. `text` is read
   and execute, `rodata` is read only, and `rw`, which holds `data` and `bss`, is read and write.
   Each section is placed at the next address aligned to its `align`, the gaps are zero bytes, and
   a section's contents in memory are its `bytes` followed by `bssSize` zero bytes.
2. It assigns addresses. The text group starts at `cfg.base`, and each later group at the next
   page boundary after the previous one. Each non-empty group becomes one page-aligned segment
   with the group's permissions, so code is never writable.
3. It resolves symbols. A name is looked up first among the symbols of the referring object,
   local or global, and then among the global symbols of all objects. A symbol's address is its
   section's address plus its offset.
4. It applies the relocations, patching the field at the section's address plus the
   relocation's offset.
5. It sets the entry to the address of the global symbol `cfg.entry`, and sets the stack size.

The linker refuses a duplicate symbol name within an object, a duplicate global symbol across
objects, a symbol or relocation that names a section that does not exist, and a relocation whose
field does not lie inside its section's bytes. It also refuses an unresolved symbol, a relocation
value out of reach, such as a `pc32` value beyond ±2 GiB, an undefined entry symbol, a base
address that is not page-aligned, an empty stack, a stack top that is not page-aligned or is too
small for the stack, and an image that does not end below the stack. It never emits anything
else in place of a refusal. Its laws are proved in `LinkProof.lean`.
-/

namespace Millipede.Link

/-- The linker's parameters, whose page size and stack top must be the ABI's. -/
structure Config where
  /-- the base-2 logarithm of the page size -/
  pageBits : Nat
  /-- the address just above the stack -/
  stackTop : UInt64
  /-- the address of the first segment, the text segment, which must be page-aligned -/
  base : Nat
  /-- the name of the global symbol where execution starts -/
  entry : String
  /-- the bytes of stack the program needs -/
  stackSize : Nat
  /-- whether every segment extends with zero bytes to the end of its last page. This is needed
  when the layout page is larger than the kernel's, as on arm64 Linux, which lays out in 64 KiB
  pages for kernels with 4, 16 or 64 KiB pages, so that the kernel maps exactly the pages that
  the model's segments cover. -/
  fullPages : Bool := false
deriving Repr, Inhabited

/-- Rounds `a` up to a multiple of `k` as `Millipede.alignUp` does, except that `k = 0` leaves `a`
unchanged, because a section's alignment may be zero. -/
def alignUp (a k : Nat) : Nat := if k = 0 then a else Millipede.alignUp a k

/-- The output groups, each of which becomes at most one segment. -/
inductive Group where
  | text
  | rodata
  | rw
deriving DecidableEq, Repr, Inhabited

/-- The group a section kind goes to. -/
def _root_.Millipede.SecKind.group : SecKind → Group
  | .text => .text
  | .rodata => .rodata
  | .data => .rw
  | .bss => .rw

/-- The permissions of a group's segment. -/
def Group.perm : Group → Perm
  | .text => Perm.rx
  | .rodata => Perm.r_
  | .rw => Perm.rw

theorem group_perm (k : SecKind) : k.group.perm = k.perm := by cases k <;> rfl

/-- A section tagged with its object index, its section index and its object's relocations. -/
structure Item where
  obj : Nat
  idx : Nat
  sec : Section
  relocs : List Reloc

/-- The sections of object `j`, numbered from `i`. -/
def secItems (j : Nat) (rs : List Reloc) : Nat → List Section → List Item
  | _, [] => []
  | i, s :: ss => ⟨j, i, s, rs⟩ :: secItems j rs (i + 1) ss

/-- All sections of the objects numbered from `j`, in order. -/
def items : Nat → List Obj → List Item
  | _, [] => []
  | j, o :: os => secItems j o.relocs 0 o.sections ++ items (j + 1) os

/-- The sections of one group, in order. -/
def groupItems (g : Group) (objs : List Obj) : List Item :=
  (items 0 objs).filter (fun it => it.sec.kind.group == g)

/-- Places sections one after the other from address `cur`, each aligned, and pairs each section
with its address. -/
def place : Nat → List Item → List (Item × Nat)
  | _, [] => []
  | cur, it :: its =>
    let a := alignUp cur it.sec.align
    (it, a) :: place (a + it.sec.size) its

/-- The address just after the last section placed from `cur`. -/
def placeEnd : Nat → List Item → Nat
  | cur, [] => cur
  | cur, it :: its => placeEnd (alignUp cur it.sec.align + it.sec.size) its

/-- The address layout, which holds the group bases and ends and every section's address. -/
structure Layout where
  textBase : Nat
  textEnd : Nat
  roBase : Nat
  roEnd : Nat
  rwBase : Nat
  rwEnd : Nat
  placed : List (Item × Nat)

/-- Computes the layout, with text from `cfg.base` and each later group from the next page
boundary. -/
def layout (cfg : Config) (objs : List Obj) : Layout :=
  let P := 2 ^ cfg.pageBits
  let tb := cfg.base
  let te := placeEnd tb (groupItems .text objs)
  let rb := alignUp te P
  let re := placeEnd rb (groupItems .rodata objs)
  let wb := alignUp re P
  let we := placeEnd wb (groupItems .rw objs)
  { textBase := tb, textEnd := te, roBase := rb, roEnd := re, rwBase := wb, rwEnd := we
    placed := place tb (groupItems .text objs) ++ place rb (groupItems .rodata objs) ++
      place wb (groupItems .rw objs) }

/-- The address of section `i` of object `j`. -/
def secAddr (L : Layout) (j i : Nat) : Option Nat :=
  (L.placed.find? (fun p => p.1.obj == j && p.1.idx == i)).map (·.2)

/-- The address of a symbol of object `j`. -/
def symAddr (L : Layout) (j : Nat) (s : Symbol) : Option Nat :=
  (secAddr L j s.sec).map (· + s.offset)

/-- The first symbol that satisfies `p` among the objects numbered from `j`, with the number of
its object. -/
def findSym (p : Symbol → Bool) : Nat → List Obj → Option (Nat × Symbol)
  | _, [] => none
  | j, o :: os =>
    match o.symbols.find? p with
    | some s => some (j, s)
    | none => findSym p (j + 1) os

/-- The first global symbol named `n` among the objects numbered from `j`. -/
def globalSym (n : String) (j : Nat) (objs : List Obj) : Option (Nat × Symbol) :=
  findSym (fun s => s.global && s.name == n) j objs

/-- The address of the global symbol `n`. -/
def globalAddr (L : Layout) (objs : List Obj) (n : String) : Option UInt64 :=
  match globalSym n 0 objs with
  | some (j, s) => (symAddr L j s).map UInt64.ofNat
  | none => none

/-- Symbol resolution for references from object `j`, which looks among its own symbols first
and then among the global symbols of all objects. -/
def resolve (L : Layout) (objs : List Obj) (j : Nat) (n : String) : Option UInt64 :=
  match (objs[j]?).bind (fun o => o.symbols.find? (fun s => s.name == n)) with
  | some s => (symAddr L j s).map UInt64.ofNat
  | none => globalAddr L objs n

/-- The address of the first symbol named `n` in any object, local or global. When no name is
defined twice, every object's references resolve to it. -/
def defAddr (L : Layout) (objs : List Obj) (n : String) : Option UInt64 :=
  match findSym (fun s => s.name == n) 0 objs with
  | some (j, s) => (symAddr L j s).map UInt64.ofNat
  | none => none
/-! ### Symbol tables

`resolve` scans the symbols of the objects for each reference. The compiled linker instead builds,
once per section and once per object, hash maps from names to the first symbol with that name,
and `resolveWith` looks a reference up in them. `resolveWith_eq` proves the two equal. -/

/-- The symbols `syms` by name, each name mapped to `f` of its first symbol, over the map `m`. -/
def symTable {β : Type} (f : Symbol → β) (syms : List Symbol) (m : Std.HashMap String β) :
    Std.HashMap String β :=
  syms.foldr (fun s m => m.insert s.name (f s)) m

theorem symTable_get {β : Type} (f : Symbol → β) (m : Std.HashMap String β) (n : String) :
    ∀ syms : List Symbol, (symTable f syms m)[n]? = ((syms.find? (·.name == n)).map f).or m[n]?
  | [] => by simp [symTable]
  | s :: ss => by
    have ih := symTable_get f m n ss
    simp only [symTable, List.foldr_cons] at ih ⊢
    rw [Std.HashMap.getElem?_insert, ih, List.find?_cons]
    cases s.name == n <;> simp

/-- The global symbols of the objects numbered from `j`, each name mapped to its first object
and symbol. -/
def globalTable : Nat → List Obj → Std.HashMap String (Nat × Symbol)
  | _, [] => ∅
  | j, o :: os => symTable (fun s => (j, s)) (o.symbols.filter (·.global)) (globalTable (j + 1) os)

theorem globalTable_get (n : String) :
    ∀ (j : Nat) (objs : List Obj), (globalTable j objs)[n]? = globalSym n j objs
  | _, [] => by simp [globalTable, globalSym, findSym]
  | j, o :: os => by
    have hp : (fun a : Symbol => decide (a.global = true ∧ (a.name == n) = true)) =
        fun s => s.global && s.name == n := by funext a; simp only [Bool.decide_and, Bool.decide_eq_true]
    simp only [globalTable, globalSym, symTable_get, globalTable_get n (j + 1) os, List.find?_filter,
      hp, findSym]
    cases o.symbols.find? (fun s => s.global && s.name == n) <;> rfl

/-- The address of each placed section by object and section number, the first placement of a
section winning. -/
def placedTable (L : Layout) : Std.HashMap (Nat × Nat) Nat :=
  L.placed.foldr (fun p m => m.insert (p.1.obj, p.1.idx) p.2) ∅

theorem placedTable_get (L : Layout) (j i : Nat) :
    (placedTable L)[(j, i)]? = secAddr L j i := by
  unfold placedTable secAddr
  generalize L.placed = l
  induction l with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldr_cons, Std.HashMap.getElem?_insert, List.find?_cons]
    by_cases h : p.1.obj = j ∧ p.1.idx = i
    · simp [h]
    · have : ¬ ((p.1.obj, p.1.idx) == (j, i)) = true := by simpa [Prod.ext_iff] using h
      have h2 : (p.1.obj == j && p.1.idx == i) = false := by simpa using h
      simp [this, h2, ih]

/-- The symbols of object `j` of the array `objs`, each name mapped to its first symbol. -/
def localTable (objs : Array Obj) (j : Nat) : Std.HashMap String Symbol :=
  symTable id (((objs[j]?).map (·.symbols)).getD []) ∅

/-- Symbol resolution for references from object `j` through the tables `loc` of its own symbols
and `glob` of the global symbols. -/
def resolveWith (pt : Std.HashMap (Nat × Nat) Nat) (j : Nat) (loc : Std.HashMap String Symbol)
    (glob : Std.HashMap String (Nat × Symbol)) (n : String) : Option UInt64 :=
  match loc[n]? with
  | some s => (pt[(j, s.sec)]?).map fun a => UInt64.ofNat (a + s.offset)
  | none =>
    match glob[n]? with
    | some (j', s) => (pt[(j', s.sec)]?).map fun a => UInt64.ofNat (a + s.offset)
    | none => none

theorem resolveWith_eq (L : Layout) (objs : List Obj) (j : Nat) :
    resolveWith (placedTable L) j (localTable objs.toArray j) (globalTable 0 objs) = resolve L objs j := by
  funext n
  simp only [resolveWith, localTable, resolve, globalAddr, symTable_get, globalTable_get,
    Std.HashMap.getElem?_empty, Option.or_none, placedTable_get, symAddr, Option.map_map,
    Function.comp_def, List.getElem?_toArray]
  cases objs[j]? <;> simp

/-! ### Fast evaluation of `applyRelocs` and `relocsOk`

The model patches a list once per relocation, which takes time quadratic in the code size because
the compiled code carries a relocation for each call and each buffer reference. The compiled linker
instead patches one array in place and checks relocation fields against precomputed section
lengths, and `@[csimp]` lemmas prove both equal to the model. -/

/-- `patchBytes` on an array, with one `setIfInBounds` per byte. -/
def patchArr (a : Array UInt8) (off : Nat) : List UInt8 → Array UInt8
  | [] => a
  | n :: ns => patchArr (a.setIfInBounds off n) (off + 1) ns

@[simp] theorem patchBytes_nil (bs : List UInt8) (off : Nat) : patchBytes bs off [] = bs := by
  cases bs <;> rfl

theorem patchBytes_succ (b : UInt8) (bs : List UInt8) (off : Nat) (ns : List UInt8) :
    patchBytes (b :: bs) (off + 1) ns = b :: patchBytes bs off ns := by
  cases ns <;> simp [patchBytes]

theorem patchBytes_cons : ∀ (bs : List UInt8) (off : Nat) (n : UInt8) (ns : List UInt8),
    patchBytes bs off (n :: ns) = patchBytes (bs.set off n) (off + 1) ns
  | [], _, _, _ => by simp [patchBytes]
  | _ :: bs, 0, n, ns => by simp [patchBytes, patchBytes_succ]
  | b :: bs, off + 1, n, ns => by
    simp only [patchBytes, List.set_cons_succ, patchBytes_succ, patchBytes_cons bs off n ns]

theorem patchArr_toList : ∀ (a : Array UInt8) (off : Nat) (ns : List UInt8),
    (patchArr a off ns).toList = patchBytes a.toList off ns
  | a, off, [] => by cases h : a.toList <;> simp [patchArr, patchBytes, h]
  | a, off, n :: ns => by
    rw [patchArr, patchArr_toList, patchBytes_cons, Array.toList_setIfInBounds]

/-- `applyRelocs` on an array. -/
def applyRelocsArr (symTab : String → Option UInt64) (base : UInt64) (sec : Nat) :
    List Reloc → Array UInt8 → Option (Array UInt8)
  | [], bs => some bs
  | r :: rs, bs =>
    if r.sec = sec then
      match symTab r.sym with
      | none => none
      | some S =>
        match r.kind.patch S (base + UInt64.ofNat r.offset) r.addend
            (bs.extract r.offset (r.offset + r.kind.width)).toList with
        | none => none
        | some v => applyRelocsArr symTab base sec rs (patchArr bs r.offset v)
    else applyRelocsArr symTab base sec rs bs

theorem applyRelocsArr_toList (symTab : String → Option UInt64) (base : UInt64) (sec : Nat) :
    ∀ (rs : List Reloc) (a : Array UInt8),
      (applyRelocsArr symTab base sec rs a).map Array.toList = applyRelocs symTab base sec rs a.toList
  | [], _ => rfl
  | r :: rs, a => by
    simp only [applyRelocsArr, applyRelocs]
    split
    · cases symTab r.sym with
      | none => rfl
      | some S =>
        dsimp only
        rw [Array.toList_extract, List.extract_eq_take_drop, Nat.add_sub_cancel_left]
        cases r.kind.patch S (base + UInt64.ofNat r.offset) r.addend
            ((a.toList.drop r.offset).take r.kind.width) with
        | none => rfl
        | some v => dsimp only; rw [applyRelocsArr_toList symTab base sec rs, patchArr_toList]
    · exact applyRelocsArr_toList symTab base sec rs a

/-- `applyRelocs` computed through an array, which is what the compiled code runs. -/
def applyRelocsFast (symTab : String → Option UInt64) (base : UInt64) (sec : Nat) (rs : List Reloc)
    (bs : List UInt8) : Option (List UInt8) :=
  (applyRelocsArr symTab base sec rs bs.toArray).map Array.toList

@[csimp] theorem applyRelocs_eq_fast : @applyRelocs = @applyRelocsFast := by
  funext symTab base sec rs bs
  simp only [applyRelocsFast, applyRelocsArr_toList]

/-- The bytes of a placed section, which are its relocated bytes followed by the zero fill. -/
def content (L : Layout) (objs : List Obj) (it : Item) (a : Nat) : Option (List UInt8) :=
  (applyRelocs (resolve L objs it.obj) (UInt64.ofNat a) it.idx it.relocs it.sec.bytes).map
    (· ++ List.replicate it.sec.bssSize 0)

/-- `content` through the symbol tables `pt` of the placed sections and `glob` of the global
symbols, which are built once for all sections. -/
def contentWith (pt : Std.HashMap (Nat × Nat) Nat) (glob : Std.HashMap String (Nat × Symbol))
    (objs : Array Obj) (it : Item) (a : Nat) : Option (List UInt8) :=
  let symTab := resolveWith pt it.obj (localTable objs it.obj) glob
  (applyRelocs symTab (UInt64.ofNat a) it.idx it.relocs it.sec.bytes).map
    (· ++ List.replicate it.sec.bssSize 0)

theorem content_eq_with (L : Layout) (objs : List Obj) :
    content L objs = contentWith (placedTable L) (globalTable 0 objs) objs.toArray := by
  funext it a
  simp only [content, contentWith, resolveWith_eq]

/-- The bytes of a group placed from `cur`, which are the alignment padding and the contents. -/
def emit (cont : Item → Nat → Option (List UInt8)) : Nat → List Item → Option (List UInt8)
  | _, [] => some []
  | cur, it :: its =>
    let a := alignUp cur it.sec.align
    match cont it a, emit cont (a + it.sec.size) its with
    | some X, some B => some (List.replicate (a - cur) 0 ++ X ++ B)
    | _, _ => none

/-- A group's bytes as its segment holds them, with the group starting at `base`. With
`cfg.fullPages` they are padded with zeros to the end of the last page. -/
def fill (cfg : Config) (base : Nat) (bs : List UInt8) : List UInt8 :=
  if cfg.fullPages then
    bs ++ List.replicate (alignUp (base + bs.length) (2 ^ cfg.pageBits) - (base + bs.length)) 0
  else bs

/-- `bs` without its trailing zeros. -/
def dropZeros : List UInt8 → List UInt8
  | [] => []
  | b :: bs => match dropZeros bs with
    | [] => if b = 0 then [] else [b]
    | r => b :: r

/-- A segment holding `bs` in memory. With `trim`, its trailing zeros are left out of the file,
while `memSize` keeps the full length and the loader fills the rest with zeros. The linker trims
the read-write segment, so zero-initialised data takes no file bytes. -/
def mkSeg (base : Nat) (bs : List UInt8) (perm : Perm) (trim := false) : Segment :=
  ⟨UInt64.ofNat base, if trim then dropZeros bs else bs, bs.length, perm⟩

/-- The number of stack pages. -/
def stackPages (cfg : Config) : Nat := (cfg.stackSize + 2 ^ cfg.pageBits - 1) / 2 ^ cfg.pageBits

/-- The lowest stack address, at or below which the image must end. -/
def limit (cfg : Config) : Nat :=
  (cfg.stackTop.toNat / 2 ^ cfg.pageBits - stackPages cfg) * 2 ^ cfg.pageBits

/-- Fails with `msg` unless `b` holds. -/
def req (b : Bool) (msg : String) : Except String Unit := if b then .ok () else .error msg

/-- Every relocation of object `j` is well formed, which means that it names a real section, its
field lies inside the section's bytes, and its symbol is resolved. -/
def relocsOk (L : Layout) (objs : List Obj) (j : Nat) (o : Obj) : Bool :=
  o.relocs.all fun r =>
    match o.sections[r.sec]? with
    | none => false
    | some s => r.offset + r.kind.width ≤ s.bytes.length && (resolve L objs j r.sym).isSome

/-- `relocsOk` against precomputed section lengths and symbol tables, which is what the compiled
code runs. -/
def relocsOkFast (pt : Std.HashMap (Nat × Nat) Nat) (glob : Std.HashMap String (Nat × Symbol))
    (objs : Array Obj) (j : Nat) (o : Obj) : Bool :=
  let lens := (o.sections.map fun s => s.bytes.length).toArray
  let symTab := resolveWith pt j (localTable objs j) glob
  o.relocs.all fun r =>
    match lens[r.sec]? with
    | none => false
    | some n => r.offset + r.kind.width ≤ n && (symTab r.sym).isSome

theorem relocsOk_eq_fast (L : Layout) (objs : List Obj) (j : Nat) (o : Obj) :
    relocsOk L objs j o = relocsOkFast (placedTable L) (globalTable 0 objs) objs.toArray j o := by
  simp only [relocsOk, relocsOkFast, List.getElem?_toArray, List.getElem?_map, resolveWith_eq]
  congr; funext r
  cases o.sections[r.sec]? <;> rfl

/-- `relocsOk` for every object, numbered from `j`. -/
def allRelocsOk (L : Layout) (objs : List Obj) : Nat → List Obj → Bool
  | _, [] => true
  | j, o :: os => relocsOk L objs j o && allRelocsOk L objs (j + 1) os

/-- `allRelocsOk` with the tables built once, which is what the compiled code runs. -/
def allRelocsOkFast (pt : Std.HashMap (Nat × Nat) Nat) (glob : Std.HashMap String (Nat × Symbol))
    (objs : Array Obj) : Nat → List Obj → Bool
  | _, [] => true
  | j, o :: os => relocsOkFast pt glob objs j o && allRelocsOkFast pt glob objs (j + 1) os

theorem allRelocsOk_eq_fast (L : Layout) (objs : List Obj) :
    ∀ (j : Nat) (os : List Obj),
      allRelocsOk L objs j os = allRelocsOkFast (placedTable L) (globalTable 0 objs) objs.toArray j os
  | _, [] => rfl
  | j, o :: os => by
    simp only [allRelocsOk, allRelocsOkFast, relocsOk_eq_fast, allRelocsOk_eq_fast L objs (j + 1) os]

/-- The names of the symbols of the objects that satisfy `p`. -/
def symNames (p : Symbol → Bool) (objs : List Obj) : List String :=
  objs.flatMap fun o => (o.symbols.filter p).map (·.name)

/-- All global symbol names of the objects. -/
def globalNames (objs : List Obj) : List String := symNames (·.global) objs

/-- The linker, given the layout `L`, whether every relocation is well formed, and the bytes of
each placed section. -/
def linkWith (cfg : Config) (objs : List Obj) (L : Layout) (relocsAreOk : Bool)
    (cont : Item → Nat → Option (List UInt8)) : Except String Image := do
  let P := 2 ^ cfg.pageBits
  req (objs.all fun o => namesNodup (o.symbols.map (·.name))) "link: duplicate symbol"
  req (namesNodup (globalNames objs)) "link: duplicate global symbol"
  req (objs.all fun o => o.symbols.all (·.sec < o.sections.length))
    "link: symbol in a missing section"
  req relocsAreOk "link: unresolved symbol or malformed relocation"
  req (cfg.base % P == 0) "link: base address not page-aligned"
  req (0 < cfg.stackSize && cfg.stackTop.toNat % P == 0 &&
      stackPages cfg ≤ cfg.stackTop.toNat / P) "link: bad stack"
  req (L.rwEnd ≤ limit cfg) "link: image does not fit below the stack"
  match emit cont L.textBase (groupItems .text objs),
      emit cont L.roBase (groupItems .rodata objs),
      emit cont L.rwBase (groupItems .rw objs) with
  | some T, some R, some W =>
    match globalAddr L objs cfg.entry with
    | none => .error "link: undefined entry symbol"
    | some e =>
      pure { segments := [mkSeg L.textBase (fill cfg L.textBase T) .rx,
                mkSeg L.roBase (fill cfg L.roBase R) .r_,
                mkSeg L.rwBase (fill cfg L.rwBase W) .rw true].filter
                  (fun sg => 0 < sg.memSize)
             entry := e
             stackSize := cfg.stackSize }
  | _, _, _ => .error "link: relocation out of range"

/-- The linker. -/
def link (cfg : Config) (objs : List Obj) : Except String Image :=
  let L := layout cfg objs
  linkWith cfg objs L (allRelocsOk L objs 0 objs) (content L objs)

/-- `link` with the symbol tables built once, which is what the compiled code runs. -/
def linkFast (cfg : Config) (objs : List Obj) : Except String Image :=
  let L := layout cfg objs
  let pt := placedTable L
  let glob := globalTable 0 objs
  let objArr := objs.toArray
  linkWith cfg objs L (allRelocsOkFast pt glob objArr 0 objs) (contentWith pt glob objArr)

@[csimp] theorem link_eq_fast : @link = @linkFast := by
  funext cfg objs
  simp only [link, linkFast, allRelocsOk_eq_fast, content_eq_with]

/-- The linker settings for x64 Linux, with 4 KiB pages, the stack top of `X64.linux`, and text at
`0x400000`. -/
def Config.x64Linux (entry : String) (stackSize : Nat) : Config :=
  { pageBits := 12, stackTop := 0x7ffffffff000, base := 0x400000, entry, stackSize }

/-- The linker settings for AArch64 Linux, with 64 KiB layout pages and whole-page segments, the
stack top `Abi.a64LinuxStackTop`, which lies below 2^39, and text at `0x400000`. -/
def Config.a64Linux (entry : String) (stackSize : Nat) : Config :=
  { pageBits := 16, stackTop := Abi.a64LinuxStackTop, base := 0x400000, entry, stackSize,
    fullPages := true }

/-- The linker settings for RV64 Linux, with 4 KiB pages, the stack top `0x3ffffff000` of
`RV64.linux`, which is `2^38 - 2^12`, and text at `0x10000`. -/
def Config.rv64Linux (entry : String) (stackSize : Nat) : Config :=
  { pageBits := 12, stackTop := 0x3ffffff000, base := 0x10000, entry, stackSize }

end Millipede.Link
