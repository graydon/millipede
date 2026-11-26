module

public import Millipede.Object.Elf.Laws

@[expose] public section

/-!
# The static ELF32 writer and loader model

A static ELF32 executable has the layout of the ELF64 one that `Elf.write` produces, with the
32-bit forms of the two headers. `e_ident` declares `ELFCLASS32`, the ELF header is 52 bytes
long, with 4-byte `e_entry`, `e_phoff` and `e_shoff`, and a program header is 32 bytes long,
with every field 4 bytes wide and `p_flags` after `p_memsz`. The header flags `e_flags` come from
the platform, since 32-bit ARM Linux reads its EABI version from them.

`write32` and `parse32` reuse the segment layout, the program headers and the image check of the
ELF64 format, so the loader model makes the same checks as `Elf.parse`, which its documentation
lists, except that the ELF header must hold the platform's `e_flags`. The image check bounds the
program-header table by the 56-byte ELF64 header size, which is stricter than needed. The laws
are those of ELF64: the loader reads back exactly the image the writer was given, so loading the
written bytes gives the image's initial machine state, and the writer refuses invalid images.
-/

namespace Millipede.Elf

/-- `e_ident` of ELF32: the magic number, `ELFCLASS32`, `ELFDATA2LSB`, `EV_CURRENT`, the SysV
ABI, ABI version 0 and padding. -/
def ident32 : List UInt8 := [0x7f, 0x45, 0x4c, 0x46, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def EHDR32_SIZE : Nat := 52
def PHDR32_SIZE : Nat := 32
def SHDR32_SIZE : Nat := 40

/-- The platform facts of an ELF32 file: those of `Config` and the header flags. -/
structure Config32 extends Config where
  eflags : Nat
deriving DecidableEq, Repr

/-- Linux on 32-bit ARM, with `EM_ARM` (40), the header flags of EABI version 5 with the
soft-float calling convention, 4 KiB pages, an `mmap_min_addr` of 64 KiB, user space up to
`0x7F000000`, the end under the 2G/2G split of the kernel's address space, and at most 4 MiB of
stack. -/
def Config32.armLinux : Config32 where
  machine := 40
  osPageBits := 12
  minAddr := 0x10000
  maxAddr := 0x7F000000
  maxStack := 2 ^ 22
  eflags := 0x05000200

/-- Linux on i386, with `EM_386` (3), no header flags, and otherwise the facts of 32-bit ARM
Linux. -/
def Config32.i386Linux : Config32 := { Config32.armLinux with machine := 3, eflags := 0 }

/-! ### Headers -/

/-- The widths of the fields of the ELF32 header after `e_ident`. -/
def ehdr32W : List Nat := [2, 2, 4, 4, 4, 4, 4, 2, 2, 2, 2, 2, 2]

/-- Every field fits its width. -/
def Ehdr.fits32 (h : Ehdr) : Bool := fitsW ehdr32W h.toList

/-- The 52-byte ELF32 header. -/
def encodeEhdr32 (h : Ehdr) : List UInt8 := ident32 ++ encodeW ehdr32W h.toList

/-- Decodes the ELF32 header, which is `none` unless the file starts with exactly `ident32`. -/
def decodeEhdr32 (bs : List UInt8) : Option Ehdr :=
  if bs.take 16 = ident32 then some (Ehdr.ofList (decodeW ehdr32W (bs.drop 16))) else none

@[simp] theorem encodeEhdr32_length (h : Ehdr) : (encodeEhdr32 h).length = EHDR32_SIZE := by
  simp [encodeEhdr32, encodeW, ehdr32W, Ehdr.toList, ident32, EHDR32_SIZE]

theorem decodeEhdr32_encodeEhdr32 (h : Ehdr) (hf : h.fits32 = true) (rest : List UInt8) :
    decodeEhdr32 (encodeEhdr32 h ++ rest) = some h := by
  have hi : ident32.length = 16 := rfl
  simp only [decodeEhdr32, encodeEhdr32, List.append_assoc, List.take_left' hi, List.drop_left' hi,
    ite_true, decodeW_encodeW _ _ hf, Ehdr.ofList_toList]

/-- The fields of `Elf32_Phdr` in file order: `p_type`, `p_offset`, `p_vaddr`, `p_paddr`,
`p_filesz`, `p_memsz`, `p_flags` and `p_align`, each 4 bytes. -/
def Phdr.toList32 (p : Phdr) : List Nat :=
  [p.type, p.offset, p.vaddr, p.paddr, p.filesz, p.memsz, p.flags, p.align]

/-- The header of a record of ELF32 program-header fields. -/
def Phdr.ofList32 : List Nat → Phdr
  | [type, offset, vaddr, paddr, filesz, memsz, flags, align] =>
    { type, flags, offset, vaddr, paddr, filesz, memsz, align }
  | _ => ⟨0, 0, 0, 0, 0, 0, 0, 0⟩

@[simp] theorem Phdr.ofList32_toList32 (p : Phdr) : Phdr.ofList32 p.toList32 = p := rfl

def phdr32W : List Nat := [4, 4, 4, 4, 4, 4, 4, 4]

/-- Every field fits its width. -/
def Phdr.fits32 (p : Phdr) : Bool := fitsW phdr32W p.toList32

/-- The ELF32 program-header table, 32 bytes per header. -/
def encodePhdrs32 (ps : List Phdr) : List UInt8 := encodeTab phdr32W (ps.map Phdr.toList32)

/-- Decodes `n` consecutive ELF32 program headers. -/
def decodePhdrs32 (n : Nat) (bs : List UInt8) : List Phdr :=
  (decodeTab phdr32W n bs).map Phdr.ofList32

theorem encodePhdrs32_length (ps : List Phdr) (hf : ps.all Phdr.fits32 = true) :
    (encodePhdrs32 ps).length = PHDR32_SIZE * ps.length := by
  rw [encodePhdrs32, encodeTab_length _ _ (by simpa [List.all_map, Phdr.fits32] using hf)]
  simp [phdr32W, PHDR32_SIZE]

theorem decodePhdrs32_encodePhdrs32 (ps : List Phdr) (hf : ps.all Phdr.fits32 = true)
    (rest : List UInt8) : decodePhdrs32 ps.length (encodePhdrs32 ps ++ rest) = ps := by
  have := decodeTab_encodeTab phdr32W (ps.map Phdr.toList32)
    (by simpa [List.all_map, Phdr.fits32] using hf) rest
  simp only [List.length_map] at this
  simp only [decodePhdrs32, encodePhdrs32, this, List.map_map]
  exact List.map_id'' Phdr.ofList32_toList32 ps

/-! ### The writer -/

/-- The bytes of the ELF32 header plus `n` program headers. -/
def headerSize32 (n : Nat) : Nat := EHDR32_SIZE + PHDR32_SIZE * n

/-- The ELF32 header for an image with `phnum` program headers. -/
def ehdrOf32 (c : Config32) (img : Image) (phnum : Nat) : Ehdr where
  type := ET_EXEC
  machine := c.machine
  version := EV_CURRENT
  entry := img.entry.toNat
  phoff := EHDR32_SIZE
  shoff := 0
  flags := c.eflags
  ehsize := EHDR32_SIZE
  phentsize := PHDR32_SIZE
  phnum := phnum
  shentsize := SHDR32_SIZE
  shnum := 0
  shstrndx := 0

/-- The file offset of the first segment's bytes, the headers rounded up to a page. -/
def dataStart32 (P : Nat) (img : Image) : Nat := alignUp (headerSize32 (img.segments.length + 1)) P

/-- All the program headers of the file. -/
def phdrsOf32 (P : Nat) (img : Image) : List Phdr :=
  layout P (dataStart32 P img) img.segments ++ [stackPhdr img.stackSize]

/-- The file, assuming that the checks passed. -/
def fileBytes32 (c : Config32) (P : Nat) (img : Image) : List UInt8 :=
  let phs := phdrsOf32 P img
  encodeEhdr32 (ehdrOf32 c img phs.length) ++ encodePhdrs32 phs ++
    zeros (dataStart32 P img - headerSize32 phs.length) ++ blob P img.segments

/-- The ELF32 writer, which refuses images that are not valid for the platform or whose header
fields would not fit. -/
def write32 (c : Config32) (pageBits : Nat) (stackTop : UInt64) (img : Image) :
    Except String (List UInt8) :=
  let P := 2 ^ pageBits
  let phs := phdrsOf32 P img
  if imageOk c.toConfig pageBits stackTop img = false then
    .error "elf32: image not valid for this platform"
  else if ((ehdrOf32 c img phs.length).fits32 && phs.all Phdr.fits32) = false then
    .error "elf32: header field out of range"
  else .ok (fileBytes32 c P img)

/-! ### The loader model -/

/-- The checks on the ELF32 header. -/
def ehdrOk32 (c : Config32) (h : Ehdr) (fileLen : Nat) : Bool :=
  h.type == ET_EXEC && h.machine == c.machine && h.version == EV_CURRENT && h.flags == c.eflags &&
    h.ehsize == EHDR32_SIZE && h.phentsize == PHDR32_SIZE &&
    decide (h.phoff + PHDR32_SIZE * h.phnum ≤ fileLen)

/-- Parses a static ELF32 executable into the image that the kernel maps, or returns `none`. -/
def parse32 (c : Config32) (pageBits : Nat) (stackTop : UInt64) (bs : List UInt8) :
    Option Image :=
  match decodeEhdr32 bs with
  | none => none
  | some h =>
    if ehdrOk32 c h bs.length then
      match splitPhdrs (decodePhdrs32 h.phnum (bs.drop h.phoff)) with
      | none => none
      | some (loads, st) =>
        if st.flags = PF_R + PF_W then
          match loadSegs (2 ^ pageBits) bs loads with
          | none => none
          | some segs =>
            let img : Image :=
              { segments := segs, entry := UInt64.ofNat h.entry, stackSize := st.memsz }
            if imageOk c.toConfig pageBits stackTop img then some img else none
        else none
    else none

/-- The ELF32 loader model. -/
def load32 (c : Config32) {isa : Isa} (abi : Abi isa) (bs : List UInt8) :
    Option (MState isa.Regs) :=
  (parse32 c abi.pageBits abi.stackTop bs).map (·.init abi)

/-! ### Laws -/

/-- How `parse32` succeeds, step by step. -/
theorem parse32_of {c : Config32} {pageBits : Nat} {stackTop : UInt64} {bs : List UInt8}
    {h : Ehdr} {loads : List Phdr} {st : Phdr} {segs : List Segment}
    (h1 : decodeEhdr32 bs = some h) (h2 : ehdrOk32 c h bs.length = true)
    (h3 : splitPhdrs (decodePhdrs32 h.phnum (bs.drop h.phoff)) = some (loads, st))
    (h4 : st.flags = PF_R + PF_W) (h5 : loadSegs (2 ^ pageBits) bs loads = some segs)
    (h6 : imageOk c.toConfig pageBits stackTop
      { segments := segs, entry := UInt64.ofNat h.entry, stackSize := st.memsz } = true) :
    parse32 c pageBits stackTop bs =
      some { segments := segs, entry := UInt64.ofNat h.entry, stackSize := st.memsz } := by
  simp [parse32, h1, h2, h3, h4, h5, h6]

theorem write32_inv {c : Config32} {pageBits : Nat} {stackTop : UInt64} {img : Image}
    {bs : List UInt8} (h : write32 c pageBits stackTop img = .ok bs) :
    imageOk c.toConfig pageBits stackTop img = true ∧
      (ehdrOf32 c img (phdrsOf32 (2 ^ pageBits) img).length).fits32 = true ∧
      (phdrsOf32 (2 ^ pageBits) img).all Phdr.fits32 = true ∧
      bs = fileBytes32 c (2 ^ pageBits) img := by
  unfold write32 at h; grind

/-- The loader model parses what the writer wrote into exactly the image the writer was given. -/
theorem parse32_write32 {c : Config32} {pageBits : Nat} {stackTop : UInt64} {img : Image}
    {bs : List UInt8} (h : write32 c pageBits stackTop img = .ok bs) :
    parse32 c pageBits stackTop bs = some img := by
  have hP : 0 < 2 ^ pageBits := Nat.two_pow_pos _
  obtain ⟨hok, hfe, hfp, hbs⟩ := write32_inv h
  let P := 2 ^ pageBits
  let phs := phdrsOf32 P img
  let eh := ehdrOf32 c img phs.length
  let gap := zeros (dataStart32 P img - headerSize32 phs.length)
  have hn : phs.length = img.segments.length + 1 := by simp [phs, phdrsOf32]
  have hhs : headerSize32 phs.length ≤ dataStart32 P img := by
    rw [hn]; exact le_alignUp _ _ hP
  have hpl := encodePhdrs32_length phs hfp
  have hpre : (encodeEhdr32 eh ++ (encodePhdrs32 phs ++ gap)).length = dataStart32 P img := by
    simp only [List.length_append, encodeEhdr32_length, hpl, gap, zeros_length]
    simp [headerSize32] at hhs ⊢; omega
  have hsegs := loadSegs_layout hP img.segments _ (by rw [hpre]; exact alignUp_mod _ _)
    (validAt_bytes_le (imageOk_valid hok))
  rw [hpre] at hsegs
  simp only [List.append_assoc] at hsegs
  have e : Image.mk img.segments (UInt64.ofNat eh.entry) (stackPhdr img.stackSize).memsz = img := by
    simp [eh, ehdrOf32, stackPhdr]
  have hparse := parse32_of (c := c) (pageBits := pageBits) (stackTop := stackTop)
    (bs := encodeEhdr32 eh ++ (encodePhdrs32 phs ++ (gap ++ blob P img.segments)))
    (h := eh) (loads := layout P (dataStart32 P img) img.segments)
    (st := stackPhdr img.stackSize) (segs := img.segments)
    (decodeEhdr32_encodeEhdr32 _ hfe _)
    (by
      simp only [ehdrOk32, eh, ehdrOf32, beq_self_eq_true, Bool.true_and, decide_eq_true_eq]
      simp only [List.length_append, encodeEhdr32_length, hpl, gap, zeros_length]
      simp [headerSize32] at hhs ⊢)
    (by
      rw [show eh.phoff = (encodeEhdr32 eh).length by simp [eh, ehdrOf32], List.drop_left' rfl,
        show eh.phnum = phs.length from rfl, decodePhdrs32_encodePhdrs32 phs hfp]
      exact splitPhdrs_layout _ _ rfl _ _)
    rfl hsegs
    (by rw [e]; exact hok)
  rw [e] at hparse
  rw [hbs]
  simpa [fileBytes32, eh, phs, gap] using hparse

/-- Loading what the writer produced gives exactly the image's initial machine state. -/
theorem load32_write32 {c : Config32} {isa : Isa} {abi : Abi isa} {img : Image} {bs : List UInt8}
    (h : write32 c abi.pageBits abi.stackTop img = .ok bs) : load32 c abi bs = some (img.init abi) := by
  simp [load32, parse32_write32 h]

/-- The writer refuses invalid images. -/
theorem write32_valid {c : Config32} {isa : Isa} {abi : Abi isa} {img : Image} {bs : List UInt8}
    (h : write32 c abi.pageBits abi.stackTop img = .ok bs) : img.valid abi = true := by
  rw [valid_eq]; exact imageOk_valid (write32_inv h).1

/-- The static ELF32 format for an ABI, under the platform facts `c`. -/
def format32 (c : Config32) {isa : Isa} (abi : Abi isa) : Format isa abi where
  write := write32 c abi.pageBits abi.stackTop
  load := load32 c abi

/-- The ELF32 format satisfies the format laws. -/
theorem laws32 (c : Config32) {isa : Isa} (abi : Abi isa) : (format32 c abi).Laws where
  write_valid _ _ h := write32_valid h
  load_write _ _ h := load32_write32 h

/-- Static ELF32 for 32-bit ARM Linux. -/
def armLinux {isa : Isa} (abi : Abi isa) : Format isa abi := format32 Config32.armLinux abi

theorem armLinux_laws {isa : Isa} (abi : Abi isa) : (armLinux abi).Laws := laws32 _ abi

/-- Static ELF32 for i386 Linux. -/
def i386Linux {isa : Isa} (abi : Abi isa) : Format isa abi := format32 Config32.i386Linux abi

theorem i386Linux_laws {isa : Isa} (abi : Abi isa) : (i386Linux abi).Laws := laws32 _ abi

end Millipede.Elf
