module

public import Millipede.Object.Image
public import Millipede.Core.Shape

@[expose] public section

/-!
# The ELF64 file format

This file describes the shape of a static ELF64 executable as far as the writer and the loader model
need it. A header is a record of little-endian fields whose widths a list of numbers gives, so
`encodeW` writes a record and `decodeW` reads it back, and `decodeW_encodeW` proves the two inverse
when every field fits its width. The ELF header `Ehdr`, 64 bytes long, and the program header
`Phdr`, 56 bytes long, are such records, and the relocatable, PE and Mach-O formats write their
headers with the same codec. `Config` holds the facts about the operating system on which the loader
model depends. Everything is defined over `List UInt8` and `Nat` by structural recursion.
-/

namespace Millipede.Elf

/-! ### Little-endian fields -/

/-- Reads a `k`-byte little-endian field and returns it with the rest of the bytes. -/
def takeNat (k : Nat) (bs : List UInt8) : Nat × List UInt8 := (natOfBytes (bs.take k), bs.drop k)

@[simp] theorem takeNat_natBytes (n k : Nat) (rest : List UInt8) :
    takeNat k (natBytes k n ++ rest) = (n % 256 ^ k, rest) := by
  simp [takeNat, List.take_left' (natBytes_length k n), List.drop_left' (natBytes_length k n),
    natOfBytes_natBytes]

/-- A field value fits in `k` bytes. -/
def fits (k n : Nat) : Bool := n < 256 ^ k

@[simp] theorem fits_iff (k n : Nat) : fits k n = true ↔ n < 256 ^ k := by simp [fits]

theorem mod_of_fits {k n : Nat} (h : fits k n = true) : n % 256 ^ k = n :=
  Nat.mod_eq_of_lt (by simpa [fits] using h)

/-! ### Records of little-endian fields -/

/-- Writes the values `vs` as little-endian fields of the widths `ws`. -/
def encodeW : List Nat → List Nat → List UInt8
  | w :: ws, v :: vs => natBytes w v ++ encodeW ws vs
  | _, _ => []

/-- Reads one little-endian field of each width in `ws`, reading missing bytes as zero. -/
def decodeW : List Nat → List UInt8 → List Nat
  | [], _ => []
  | w :: ws, bs => natOfBytes (bs.take w) :: decodeW ws (bs.drop w)

/-- Each value fits its width, and there is one value per width. -/
def fitsW : List Nat → List Nat → Bool
  | [], [] => true
  | w :: ws, v :: vs => fits w v && fitsW ws vs
  | _, _ => false

theorem encodeW_length : ∀ (ws vs : List Nat), fitsW ws vs = true →
    (encodeW ws vs).length = ws.sum
  | [], [], _ => rfl
  | w :: ws, v :: vs, h => by
    simp only [fitsW, Bool.and_eq_true] at h
    simp [encodeW, encodeW_length ws vs h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [fitsW] at h

theorem decodeW_encodeW : ∀ (ws vs : List Nat), fitsW ws vs = true → ∀ rest : List UInt8,
    decodeW ws (encodeW ws vs ++ rest) = vs
  | [], [], _, _ => rfl
  | w :: ws, v :: vs, h, rest => by
    simp only [fitsW, Bool.and_eq_true] at h
    simp only [encodeW, decodeW, List.append_assoc, List.take_left' (natBytes_length w v),
      List.drop_left' (natBytes_length w v), natOfBytes_natBytes, mod_of_fits h.1,
      decodeW_encodeW ws vs h.2]
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp [fitsW] at h

/-- A table of records, one after the other. -/
def encodeTab (ws : List Nat) : List (List Nat) → List UInt8
  | [] => []
  | e :: es => encodeW ws e ++ encodeTab ws es

/-- Reads `n` consecutive records of widths `ws`. -/
def decodeTab (ws : List Nat) : Nat → List UInt8 → List (List Nat)
  | 0, _ => []
  | n + 1, bs => decodeW ws bs :: decodeTab ws n (bs.drop ws.sum)

theorem encodeTab_length (ws : List Nat) : ∀ es : List (List Nat), es.all (fitsW ws) = true →
    (encodeTab ws es).length = ws.sum * es.length
  | [], _ => rfl
  | e :: es, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp [encodeTab, encodeW_length ws e h.1, encodeTab_length ws es h.2, Nat.mul_succ,
      Nat.add_comm]

theorem decodeTab_encodeTab (ws : List Nat) : ∀ es : List (List Nat), es.all (fitsW ws) = true →
    ∀ rest, decodeTab ws es.length (encodeTab ws es ++ rest) = es
  | [], _, _ => rfl
  | e :: es, h, rest => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [List.length_cons, decodeTab, encodeTab, List.append_assoc,
      decodeW_encodeW ws e h.1, List.drop_left' (encodeW_length ws e h.1),
      decodeTab_encodeTab ws es h.2]

/-- `n` zero bytes. -/
def zeros (n : Nat) : List UInt8 := List.replicate n 0

@[simp] theorem zeros_length (n : Nat) : (zeros n).length = n := List.length_replicate

/-! ### Constants -/

/-- `e_ident`, which holds the magic number, `ELFCLASS64`, `ELFDATA2LSB`, `EV_CURRENT`,
`ELFOSABI_SYSV`, ABI version 0 and padding. -/
def ident : List UInt8 := [0x7f, 0x45, 0x4c, 0x46, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def ET_EXEC : Nat := 2
def EV_CURRENT : Nat := 1
def EHDR_SIZE : Nat := 64
def PHDR_SIZE : Nat := 56
def SHDR_SIZE : Nat := 64
def PT_LOAD : Nat := 1
def PT_GNU_STACK : Nat := 0x6474e551
def PF_X : Nat := 1
def PF_W : Nat := 2
def PF_R : Nat := 4

/-- The program-header flags for a permission. -/
def permFlags (p : Perm) : Nat :=
  (if p.r then PF_R else 0) + (if p.w then PF_W else 0) + (if p.x then PF_X else 0)

/-- The permission given by program-header flags. The loader checks that `flags < 8`. -/
def flagsPerm (f : Nat) : Perm := ⟨f / 4 % 2 == 1, f / 2 % 2 == 1, f % 2 == 1⟩

theorem flagsPerm_permFlags (p : Perm) : flagsPerm (permFlags p) = p := by
  obtain ⟨r, w, x⟩ := p
  cases r <;> cases w <;> cases x <;> decide

theorem permFlags_lt (p : Perm) : permFlags p < 8 := by
  obtain ⟨r, w, x⟩ := p
  cases r <;> cases w <;> cases x <;> decide

/-! ### Operating-system facts -/

/-- What the loader model assumes about the operating system, which the assumption ledger lists.
`machine` is the `e_machine` the kernel runs, 62 for x86-64. `osPageBits` is the base-2 logarithm
of the kernel's page size, which the ABI's layout page size must equal, because mappings are made
in whole pages. `minAddr` is the lowest address at which a segment may be mapped, the kernel's
`vm.mmap_min_addr`, and `maxAddr` the end of user address space, below which the whole image and
the stack lie.

`maxStack` is the largest stack the model promises. ELF cannot make Linux reserve a stack, which
grows on demand up to `RLIMIT_STACK`, 8 MiB by default, and also holds `argv` and `envp`. The
requested size is recorded in `PT_GNU_STACK.p_memsz`, as `ld -z stack-size` does, and the loader
model refuses requests above `maxStack`.

When `fullPages` holds, `osPageBits` is the largest page size of the platform's kernels, 64 KiB on
arm64 Linux, whose kernels use 4, 16 or 64 KiB pages, and every segment must end at a boundary of
such a page. The kernel maps `[p_vaddr, p_vaddr + p_memsz)` in its own pages, which are no larger,
so it maps exactly the pages that the model's segments cover whatever its page size. -/
structure Config where
  machine : Nat
  osPageBits : Nat
  minAddr : Nat
  maxAddr : Nat
  maxStack : Nat
  fullPages : Bool := false
deriving DecidableEq, Repr

/-- Linux on x86-64, with `EM_X86_64`, 4 KiB pages, an `mmap_min_addr` of 64 KiB, a 47-bit user
space less the guard page, and at most 4 MiB of stack. -/
def Config.x64Linux : Config where
  machine := 62
  osPageBits := 12
  minAddr := 0x10000
  maxAddr := 2 ^ 47 - 2 ^ 12
  maxStack := 2 ^ 22

/-- Linux on AArch64, with `EM_AARCH64` (183), segments laid out in 64 KiB pages and extended to
whole pages, which kernels with 4, 16 or 64 KiB pages map alike, an `mmap_min_addr` of 64 KiB, a
user space of at least 39 bits, which is the smallest common configuration of 4 KiB pages and 3
levels, and at most 4 MiB of stack. -/
def Config.a64Linux : Config where
  machine := 183
  osPageBits := 16
  minAddr := 0x10000
  maxAddr := 2 ^ 39 - 2 ^ 16
  maxStack := 2 ^ 22
  fullPages := true

/-- Linux on RV64, with `EM_RISCV` (243), 4 KiB pages, which is the only page size of RISC-V
Linux, an `mmap_min_addr` of 64 KiB, a user space of 38 bits, which is that of Sv39, the smallest
configuration, and at most 4 MiB of stack. The header flags are 0, which declares the soft-float
ABI and no compressed instructions, and that fits code that uses no floating point and no
compressed instructions. -/
def Config.rv64Linux : Config where
  machine := 243
  osPageBits := 12
  minAddr := 0x10000
  maxAddr := 2 ^ 38 - 2 ^ 12
  maxStack := 2 ^ 22

/-! ### ELF header -/

/-- The fields of the ELF header after `e_ident`, all little-endian. -/
structure Ehdr where
  type : Nat
  machine : Nat
  version : Nat
  entry : Nat
  phoff : Nat
  shoff : Nat
  flags : Nat
  ehsize : Nat
  phentsize : Nat
  phnum : Nat
  shentsize : Nat
  shnum : Nat
  shstrndx : Nat
deriving DecidableEq, Repr

/-- The widths of the fields of the ELF header after `e_ident`: `e_type`, `e_machine`,
`e_version`, `e_entry`, `e_phoff`, `e_shoff`, `e_flags`, `e_ehsize`, `e_phentsize`, `e_phnum`,
`e_shentsize`, `e_shnum` and `e_shstrndx`. -/
def ehdrW : List Nat := [2, 2, 4, 8, 8, 8, 4, 2, 2, 2, 2, 2, 2]

def Ehdr.toList (h : Ehdr) : List Nat :=
  [h.type, h.machine, h.version, h.entry, h.phoff, h.shoff, h.flags, h.ehsize, h.phentsize,
    h.phnum, h.shentsize, h.shnum, h.shstrndx]

/-- The header of a record of `ehdrW`, with zeros for missing fields. -/
def Ehdr.ofList : List Nat → Ehdr
  | [type, machine, version, entry, phoff, shoff, flags, ehsize, phentsize, phnum, shentsize,
      shnum, shstrndx] =>
    { type, machine, version, entry, phoff, shoff, flags, ehsize, phentsize, phnum, shentsize,
      shnum, shstrndx }
  | _ => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

@[simp] theorem Ehdr.ofList_toList (h : Ehdr) : Ehdr.ofList h.toList = h := rfl

/-- Every field fits its width. -/
def Ehdr.fits (h : Ehdr) : Bool := fitsW ehdrW h.toList

/-- The 64-byte ELF header. -/
def encodeEhdr (h : Ehdr) : List UInt8 := ident ++ encodeW ehdrW h.toList

/-- Decodes the ELF header, which is `none` unless the file starts with exactly `ident`, and
reads missing bytes as zero. -/
def decodeEhdr (bs : List UInt8) : Option Ehdr :=
  if bs.take 16 = ident then some (Ehdr.ofList (decodeW ehdrW (bs.drop 16))) else none

@[simp] theorem encodeEhdr_length (h : Ehdr) : (encodeEhdr h).length = EHDR_SIZE := by
  simp [encodeEhdr, encodeW, ehdrW, Ehdr.toList, ident, EHDR_SIZE]

theorem decodeEhdr_encodeEhdr (h : Ehdr) (hf : h.fits = true) (rest : List UInt8) :
    decodeEhdr (encodeEhdr h ++ rest) = some h := by
  have hi : ident.length = 16 := rfl
  simp only [decodeEhdr, encodeEhdr, List.append_assoc, List.take_left' hi, List.drop_left' hi,
    ite_true, decodeW_encodeW _ _ hf, Ehdr.ofList_toList]

/-! ### Program headers -/

/-- An ELF64 program header. -/
structure Phdr where
  type : Nat
  flags : Nat
  offset : Nat
  vaddr : Nat
  paddr : Nat
  filesz : Nat
  memsz : Nat
  align : Nat
deriving DecidableEq, Repr

/-- The widths of the fields of `Elf64_Phdr`: `p_type`, `p_flags`, `p_offset`, `p_vaddr`,
`p_paddr`, `p_filesz`, `p_memsz` and `p_align`. -/
def phdrW : List Nat := [4, 4, 8, 8, 8, 8, 8, 8]

def Phdr.toList (p : Phdr) : List Nat :=
  [p.type, p.flags, p.offset, p.vaddr, p.paddr, p.filesz, p.memsz, p.align]

/-- The header of a record of `phdrW`, with zeros for missing fields. -/
def Phdr.ofList : List Nat → Phdr
  | [type, flags, offset, vaddr, paddr, filesz, memsz, align] =>
    { type, flags, offset, vaddr, paddr, filesz, memsz, align }
  | _ => ⟨0, 0, 0, 0, 0, 0, 0, 0⟩

@[simp] theorem Phdr.ofList_toList (p : Phdr) : Phdr.ofList p.toList = p := rfl

/-- Every field fits its width. -/
def Phdr.fits (p : Phdr) : Bool := fitsW phdrW p.toList

/-- The program-header table, 56 bytes per header. -/
def encodePhdrs (ps : List Phdr) : List UInt8 := encodeTab phdrW (ps.map Phdr.toList)

/-- Decodes `n` consecutive program headers, reading missing bytes as zero. -/
def decodePhdrs (n : Nat) (bs : List UInt8) : List Phdr := (decodeTab phdrW n bs).map Phdr.ofList

@[simp] theorem encodePhdrs_length : ∀ ps : List Phdr,
    (encodePhdrs ps).length = PHDR_SIZE * ps.length
  | [] => rfl
  | p :: ps => by
    have ih := encodePhdrs_length ps
    simp only [encodePhdrs] at ih
    simp only [encodePhdrs, List.map_cons, encodeTab, List.length_append, ih, List.length_cons]
    simp [encodeW, phdrW, Phdr.toList, PHDR_SIZE, Nat.mul_succ]
    omega

theorem decodePhdrs_encodePhdrs (ps : List Phdr) (hf : ps.all Phdr.fits = true)
    (rest : List UInt8) : decodePhdrs ps.length (encodePhdrs ps ++ rest) = ps := by
  have := decodeTab_encodeTab phdrW (ps.map Phdr.toList) (by simpa [List.all_map, Phdr.fits] using hf) rest
  simp only [List.length_map] at this
  simp only [decodePhdrs, encodePhdrs, this, List.map_map]
  exact List.map_id'' Phdr.ofList_toList ps

end Millipede.Elf

namespace Millipede.Elf

/-! ### Page arithmetic and image checks shared by writer and loader -/

/-- The zero padding after `l` bytes up to the next multiple of `P`. -/
def pad (P l : Nat) : Nat := alignUp l P - l

/-- `Image.valid` with only the two ABI fields it reads, so that `Image.valid abi = validAt ..`
holds by `rfl`. -/
def validAt (pageBits : Nat) (stackTop : UInt64) (img : Image) : Bool :=
  let P := 2 ^ pageBits
  let top := stackTop.toNat / P
  let n := img.stackPages pageBits
  0 < img.stackSize && stackTop.toNat % P == 0 && n ≤ top &&
    img.segments.all (Image.segOk pageBits ((top - n) * P)) &&
    Image.sortedDisjoint pageBits img.segments

theorem valid_eq {isa : Isa} (abi : Abi isa) (img : Image) :
    img.valid abi = validAt abi.pageBits abi.stackTop img := rfl

/-- The image checks that both the writer and the loader make. They are `Image.valid`, the
operating-system facts of `Config`, and that the program headers, one per segment plus
`PT_GNU_STACK`, fit in one page, because Linux refuses larger tables. -/
def imageOk (c : Config) (pageBits : Nat) (stackTop : UInt64) (img : Image) : Bool :=
  (pageBits == c.osPageBits &&
    (!c.fullPages || img.segments.all (fun sg => sg.memSize % 2 ^ pageBits == 0))) &&
    validAt pageBits stackTop img &&
    decide (stackTop.toNat ≤ c.maxAddr) && decide (img.stackSize ≤ c.maxStack) &&
    img.segments.all (fun sg => decide (c.minAddr ≤ sg.vaddr.toNat)) &&
    decide (PHDR_SIZE * (img.segments.length + 1) ≤ 2 ^ pageBits)

end Millipede.Elf
