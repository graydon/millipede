module

public import Millipede.Target.Abi

@[expose] public section

/-!
# Linked images

An `Image` is what the linker produces and what a format writer serialises. It holds the loadable
segments, each with an address, initialised bytes, a size in memory with zero fill, and
permissions, together with the entry point and the stack size. An image has no imports or
exports, so a format whose system calls go through a library adds the library's memory with
`withSystem` when it loads the file.

`Image.init abi img` is the machine state in which the program starts. Its memory holds the
segments' bytes and zeros elsewhere, page permissions come from the segments, and a read-write
stack of `stackSize` bytes, rounded up to pages, lies directly below `abi.stackTop`. The registers
are the ABI's entry registers with `sp = abi.stackTop`, and the world is empty. Every format's
loader model must produce exactly this state from the bytes its writer produced.

`Image.valid abi img` is the check that every writer must perform. It requires the segments to be
page-aligned, non-empty, sorted, on disjoint pages, below the stack and never both writable and
executable, and the stack to be non-empty and page-aligned. `Image.init_wxorx` proves that the
initial memory of a valid image is W^X, so code never changes.

`resolveAll resolve lib fs` looks up the functions `fs` of library `lib`, where `resolve lib f`
is the address at which the system has `f`, and `img.withSystem sys e` is the image with the
system's segments `sys` after its own and the entry `e`. The PE and Mach-O loader models build a
process from both.
-/

namespace Millipede

/-- A loadable segment, which holds `bytes` at `vaddr` followed by zeros up to `memSize` bytes. -/
structure Segment where
  vaddr : UInt64
  bytes : List UInt8
  memSize : Nat
  perm : Perm
deriving DecidableEq, Repr, Inhabited

/-- A linked, loadable program. -/
structure Image where
  segments : List Segment
  entry : UInt64
  /-- the bytes of stack the program needs, which is the proved bound rounded as the backend
  chooses -/
  stackSize : Nat
deriving DecidableEq, Repr, Inhabited

namespace Segment

/-- The segment's memory range contains address `a`. -/
def contains (sg : Segment) (a : UInt64) : Bool :=
  sg.vaddr.toNat ≤ a.toNat && a.toNat < sg.vaddr.toNat + sg.memSize

/-- The byte at `a`, which is zero past `bytes`. -/
def byteAt (sg : Segment) (a : UInt64) : UInt8 :=
  sg.bytes.getD (a.toNat - sg.vaddr.toNat) 0

/-- The first page that the segment touches. -/
def firstPage (pageBits : Nat) (sg : Segment) : Nat := sg.vaddr.toNat / 2 ^ pageBits

/-- The last page that the segment touches, which is meaningful when `memSize > 0`. -/
def lastPage (pageBits : Nat) (sg : Segment) : Nat :=
  (sg.vaddr.toNat + sg.memSize - 1) / 2 ^ pageBits

/-- The segment touches page `p`. -/
def coversPage (pageBits : Nat) (sg : Segment) (p : Nat) : Bool :=
  0 < sg.memSize && sg.firstPage pageBits ≤ p && p ≤ sg.lastPage pageBits

end Segment

namespace Image

/-- The byte at `a`, taken from the first segment that contains it, and zero when there is none. -/
def segByte : List Segment → UInt64 → UInt8
  | [], _ => 0
  | sg :: sgs, a => if sg.contains a then sg.byteAt a else segByte sgs a

/-- The permissions of page `p`, taken from the first segment that touches it, if any. -/
def segPerm (pageBits : Nat) : List Segment → Nat → Option Perm
  | [], _ => none
  | sg :: sgs, p => if sg.coversPage pageBits p then some sg.perm else segPerm pageBits sgs p

/-- The number of stack pages. -/
def stackPages (pageBits : Nat) (img : Image) : Nat :=
  (img.stackSize + 2 ^ pageBits - 1) / 2 ^ pageBits

/-- Page `p` is a stack page, one of the `stackPages` pages directly below `stackTop`. -/
def isStackPage (pageBits : Nat) (stackTop : UInt64) (img : Image) (p : Nat) : Bool :=
  stackTop.toNat / 2 ^ pageBits - img.stackPages pageBits ≤ p &&
    p < stackTop.toNat / 2 ^ pageBits

/-- The byte at `a` in the initial memory. -/
def byteAt (img : Image) (a : UInt64) : UInt8 := segByte img.segments a

/-- The permissions of page `p` in the initial memory, which are the segment's, else read-write on
stack pages, else unmapped. -/
def pagePerm (pageBits : Nat) (stackTop : UInt64) (img : Image) (p : Nat) : Perm :=
  match segPerm pageBits img.segments p with
  | some pm => pm
  | none => if img.isStackPage pageBits stackTop p then Perm.rw else Perm.none

/-- The initial memory. -/
def mem (pageBits : Nat) (stackTop : UInt64) (img : Image) : Memory where
  pageBits := pageBits
  bytes := img.byteAt
  perm := img.pagePerm pageBits stackTop

/-- The machine state at process entry. -/
def init {isa : Isa} (abi : Abi isa) (img : Image) : MState isa.Regs where
  regs := abi.entryRegs img.entry abi.stackTop
  mem := img.mem abi.pageBits abi.stackTop
  world := World.init

/-- The checks on one segment, which require it to be non-empty and page-aligned, its bytes to fit,
its permissions not to be both writable and executable, and its end to be at or below `limit`. -/
def segOk (pageBits : Nat) (limit : Nat) (sg : Segment) : Bool :=
  0 < sg.memSize && sg.bytes.length ≤ sg.memSize && sg.vaddr.toNat % 2 ^ pageBits == 0 &&
    !(sg.perm.w && sg.perm.x) && sg.vaddr.toNat + sg.memSize ≤ limit

/-- Segments are sorted by address and occupy disjoint pages. -/
def sortedDisjoint (pageBits : Nat) : List Segment → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => a.lastPage pageBits < b.firstPage pageBits &&
      sortedDisjoint pageBits (b :: rest)

/-- The validity check that writers perform before serialising. -/
def valid {isa : Isa} (abi : Abi isa) (img : Image) : Bool :=
  let P := 2 ^ abi.pageBits
  let top := abi.stackTop.toNat / P
  let n := img.stackPages abi.pageBits
  0 < img.stackSize && abi.stackTop.toNat % P == 0 && n ≤ top &&
    img.segments.all (segOk abi.pageBits ((top - n) * P)) &&
    sortedDisjoint abi.pageBits img.segments

theorem segPerm_mem {pageBits : Nat} : ∀ {sgs : List Segment} {p : Nat} {pm : Perm},
    segPerm pageBits sgs p = some pm → ∃ sg ∈ sgs, sg.perm = pm
  | [], _, _, h => by cases h
  | sg :: sgs, p, pm, h => by
    simp only [segPerm] at h
    split at h
    · cases h; exact ⟨sg, List.mem_cons_self, rfl⟩
    · obtain ⟨sg', hm, he⟩ := segPerm_mem h
      exact ⟨sg', List.mem_cons_of_mem _ hm, he⟩

/-- A valid image starts with W^X memory, in which no page is both writable and executable. -/
theorem init_wxorx {isa : Isa} (abi : Abi isa) (img : Image) (h : img.valid abi = true) :
    (img.init abi).mem.WxorX := by
  intro p ⟨hw, hx⟩
  change (img.pagePerm abi.pageBits abi.stackTop p).w = true at hw
  change (img.pagePerm abi.pageBits abi.stackTop p).x = true at hx
  unfold pagePerm at hw hx
  cases hpm : segPerm abi.pageBits img.segments p with
  | none =>
    rw [hpm] at hw hx
    by_cases hs : img.isStackPage abi.pageBits abi.stackTop p = true
    · simp [hs, Perm.rw] at hx
    · simp [hs, Perm.none] at hx
  | some pm =>
    rw [hpm] at hw hx
    obtain ⟨sg, hm, rfl⟩ := segPerm_mem hpm
    simp only [valid, Bool.and_eq_true, List.all_eq_true] at h
    have := h.1.2 sg hm
    simp only [segOk, Bool.and_eq_true, Bool.not_eq_true'] at this
    simp [hw, hx] at this

/-! ### Imports resolved and the system's memory -/

/-- The address of each function of `fs` in library `lib`, or `none` if one is missing. -/
def resolveAll (resolve : List UInt8 → List UInt8 → Option UInt64) (lib : List UInt8) :
    List (List UInt8) → Option (List UInt64)
  | [] => some []
  | f :: fs =>
    match resolve lib f, resolveAll resolve lib fs with
    | some a, some as => some (a :: as)
    | _, _ => none

theorem resolveAll_length (resolve : List UInt8 → List UInt8 → Option UInt64) (lib : List UInt8) :
    ∀ (fs : List (List UInt8)) (as : List UInt64), resolveAll resolve lib fs = some as →
    as.length = fs.length
  | [], as, h => by simp [resolveAll] at h; simp [← h]
  | f :: fs, as, h => by
    simp only [resolveAll] at h
    split at h
    · cases h; simp [resolveAll_length resolve lib fs _ ‹_›]
    · cases h

@[simp] theorem slots_length : ∀ as : List UInt64,
    (as.flatMap (fun a => natBytes 8 a.toNat)).length = 8 * as.length
  | [] => rfl
  | a :: as => by simp [List.flatMap_cons, slots_length as]; omega

/-- Byte `i` of slot `k` of the addresses written as 8-byte slots. -/
theorem flatMap_slot : ∀ (as : List UInt64) (k i : Nat), k < as.length → i < 8 →
    (as.flatMap (fun a => natBytes 8 a.toNat))[8 * k + i]? = (natBytes 8 as[k]!.toNat)[i]?
  | [], _, _, h, _ => by simp at h
  | a :: as, 0, i, _, hi => by
    simp [List.getElem?_append_left (show i < (natBytes 8 a.toNat).length by simpa using hi)]
  | a :: as, k + 1, i, hk, hi => by
    simp only [List.flatMap_cons, List.length_cons] at hk ⊢
    rw [List.getElem?_append_right (by simp; omega), natBytes_length,
      show 8 * (k + 1) + i - 8 = 8 * k + i by omega, flatMap_slot as k i (by omega) hi]
    simp

/-- The image with the system's segments `sys` after its own, and the entry `e`. -/
def withSystem (img : Image) (sys : List Segment) (e : UInt64) : Image :=
  { img with segments := img.segments ++ sys, entry := e }

/-- An address at or past the end `e` of segments, a page boundary, is in none of them and on a
page that none of them touches. -/
theorem segByte_past {pb : Nat} (a : UInt64) (e : Nat) (he : e % 2 ^ pb = 0) (ha : e ≤ a.toNat) :
    ∀ (l : List Segment), (∀ sg ∈ l, sg.vaddr.toNat + sg.memSize ≤ e) → ∀ r : List Segment,
    segByte (l ++ r) a = segByte r a ∧
      segPerm pb (l ++ r) (a.toNat / 2 ^ pb) = segPerm pb r (a.toNat / 2 ^ pb)
  | [], _, _ => ⟨rfl, rfl⟩
  | sg :: l, h, r => by
    have h1 := h sg List.mem_cons_self
    have ih := segByte_past a e he ha l (fun s hs => h s (List.mem_cons_of_mem _ hs)) r
    have hc : sg.contains a = false := by simp [Segment.contains]; omega
    have hp : sg.coversPage pb (a.toNat / 2 ^ pb) = false := by
      by_cases hm : sg.memSize = 0
      · simp [Segment.coversPage, hm]
      · have hP := Nat.two_pow_pos pb
        have hd : e / 2 ^ pb * 2 ^ pb = e := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero he)
        have h2 : (sg.vaddr.toNat + sg.memSize - 1) / 2 ^ pb < e / 2 ^ pb :=
          (Nat.div_lt_iff_lt_mul hP).mpr (by omega)
        have h3 : e / 2 ^ pb ≤ a.toNat / 2 ^ pb := Nat.div_le_div_right ha
        have : ¬ a.toNat / 2 ^ pb ≤ (sg.vaddr.toNat + sg.memSize - 1) / 2 ^ pb := by omega
        simp [Segment.coversPage, Segment.lastPage, this]
    simp only [List.cons_append, segByte, segPerm, hc, hp, ih]
    exact ⟨rfl, rfl⟩

end Image

/-! ### Segments extended with zeros

A writer that pads each segment's bytes with zeros, for example to whole pages, changes no byte
of memory, because `byteAt` reads past a segment's bytes as zero. The lemmas below say so for any
map on segments that only extends the bytes in this way. -/

/-- `sg'` is `sg` with its bytes extended by zeros, so the two have the same address, size in
memory and permissions, and every offset reads the same byte when a missing byte reads as zero. -/
structure Segment.Pads (sg' sg : Segment) : Prop where
  vaddr : sg'.vaddr = sg.vaddr
  memSize : sg'.memSize = sg.memSize
  perm : sg'.perm = sg.perm
  getD : ∀ i, sg'.bytes.getD i 0 = sg.bytes.getD i 0

theorem getD_append_replicate (l : List UInt8) (k i : Nat) :
    (l ++ List.replicate k 0)[i]?.getD 0 = l[i]?.getD 0 := by
  by_cases h : i < l.length
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_append_right (by omega), List.getElem?_eq_none (show l.length ≤ i by omega)]
    simp only [List.getElem?_replicate]
    split <;> rfl

theorem Segment.pads_append (sg : Segment) (k : Nat) :
    Segment.Pads { sg with bytes := sg.bytes ++ List.replicate k 0 } sg :=
  ⟨rfl, rfl, rfl, fun i => by simp only [List.getD_eq_getElem?_getD, getD_append_replicate]⟩

namespace Image

variable {f : Segment → Segment}

theorem segByte_map_pads (t : List Segment) : ∀ (sgs : List Segment),
    (∀ sg ∈ sgs, (f sg).Pads sg) → ∀ a, segByte (sgs.map f ++ t) a = segByte (sgs ++ t) a
  | [], _, _ => rfl
  | sg :: sgs, h, a => by
    have hp := h sg List.mem_cons_self
    simp only [List.map_cons, List.cons_append, segByte,
      segByte_map_pads t sgs (fun s hs => h s (List.mem_cons_of_mem _ hs)) a]
    simp only [Segment.contains, Segment.byteAt, hp.vaddr, hp.memSize, hp.getD]
    rfl

theorem segPerm_map_pads (pb : Nat) (t : List Segment) : ∀ (sgs : List Segment),
    (∀ sg ∈ sgs, (f sg).Pads sg) → ∀ p, segPerm pb (sgs.map f ++ t) p = segPerm pb (sgs ++ t) p
  | [], _, _ => rfl
  | sg :: sgs, h, p => by
    have hp := h sg List.mem_cons_self
    simp only [List.map_cons, List.cons_append, segPerm,
      segPerm_map_pads pb t sgs (fun s hs => h s (List.mem_cons_of_mem _ hs)) p]
    simp only [Segment.coversPage, Segment.firstPage, Segment.lastPage, hp.vaddr, hp.memSize,
      hp.perm]
    rfl

theorem sortedDisjoint_map_pads (pb : Nat) : ∀ (sgs : List Segment),
    (∀ sg ∈ sgs, (f sg).Pads sg) → sortedDisjoint pb (sgs.map f) = sortedDisjoint pb sgs
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: rest, h => by
    have ih := sortedDisjoint_map_pads pb (b :: rest)
      (fun s hs => h s (List.mem_cons_of_mem _ hs))
    have ha := h a List.mem_cons_self
    have hb := h b (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [List.map_cons] at ih ⊢
    simp only [sortedDisjoint, ih, Segment.firstPage, Segment.lastPage, ha.vaddr, ha.memSize,
      hb.vaddr]
    rfl

/-- Extending segments' bytes with zeros does not change the initial machine state, also when
other segments `t` follow them. -/
theorem init_map_pads {isa : Isa} (abi : Abi isa) (img : Image) (sgs t : List Segment)
    (h : ∀ sg ∈ sgs, (f sg).Pads sg) :
    ({ img with segments := sgs.map f ++ t } : Image).init abi =
      ({ img with segments := sgs ++ t } : Image).init abi := by
  have hb : ({ img with segments := sgs.map f ++ t } : Image).byteAt =
      ({ img with segments := sgs ++ t } : Image).byteAt := funext (segByte_map_pads t sgs h)
  have hp : pagePerm abi.pageBits abi.stackTop { img with segments := sgs.map f ++ t } =
      pagePerm abi.pageBits abi.stackTop { img with segments := sgs ++ t } := by
    funext p
    simp only [pagePerm, segPerm_map_pads _ t sgs h]
    rfl
  simp only [init, mem, hb, hp]

end Image

end Millipede
