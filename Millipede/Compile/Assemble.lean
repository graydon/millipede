module

public import Millipede.Compile.Asm
public import Millipede.Object.Obj

@[expose] public section

/-!
# The generic assembler

`assembleObj asm ex P` encodes every function of `P` into one `.text` section, in order and each
at the offset of its symbol, and every data item into one `.rodata` section. Each symbolic
instruction is assembled by the architecture's `Assembler.asmSI`, which knows the section offset
of the instruction and of every local label of its function. It returns the
instruction's bytes and the relocations for its references to symbols, which are other functions
and data items, and leaves their fields for the linker. It resolves references to local labels
itself as distances inside the section, or refuses them when they are out of reach. Every
function and data item gets a symbol at its offset. The zero-initialised regions, such as the data
region `mp_mem`, go into one `.bss` section, which has a size but no bytes, each at a multiple of
16 with a symbol at its offset. A symbol is global when its name is in the export list `ex` and
local otherwise, so the linker resolves a local symbol only for references from the same object.

`assemble asm P` assembles a whole program into one object whose only global symbol is that of
the entry function, which is where the linker starts execution. `assembleSplit asm P n grp`
assembles the functions of `P` into `n` objects, function `i` into object `grp i`, where the last
object also holds the data items and regions. Each object exports the symbols that another object
refers to, so a call between objects is a relocation against the callee's global symbol, and
every other symbol stays local. The objects of a split call one another with the compiler's
internal calling convention, so they only serve to test the linker and its proofs, and no driver
offers them.

`assembleObj` refuses, instead of emitting something else, when `asmSI` refuses an instruction
because a label is missing or out of reach or the encoder cannot encode it, when two symbols share
a name, and when a section reaches `2^31` bytes. `assembleSplit` also refuses a function that
`grp` puts in no object, `n = 0`, and a name that two objects define.

There are two instances. `X64.asm` handles variable-length instructions with rel32 fields, and
`Asm.wordAsm` handles fixed 4-byte instruction words with fixups, the shape of arm64. For every
assembler that satisfies `Assembler.Laws`, once the relocations are applied for any placement of
the sections, the `.text` bytes are exactly the resolved code of every function, so decoding the
section at a label's address yields the instruction.

See doc/design/compiler.md.
-/

namespace Millipede.Asm

/-- The section numbers of the object. -/
def textSec : Nat := 0
def rodataSec : Nat := 1
def bssSec : Nat := 2

/-- The per-architecture part of the assembler. -/
structure Assembler (A : Arch) where
  /-- Assembles one symbolic instruction placed at section offset `off`, with the local labels
  of its function at section offsets `lab l`. It gives the instruction's bytes, in which fields
  that name a symbol are left for the linker, and its relocations. -/
  asmSI : (Nat → Option Nat) → Nat → A.SInstr → Except String (List UInt8 × List Reloc)
  /-- The alignment of `.text` in the objects the assembler makes. It divides every instruction's
  size, so the code of objects placed one after another has no padding between them. -/
  align : Nat

variable {A : Arch} (asm : Assembler A)

/-- Assembles a sequence placed at section offset `off`, by structural recursion on the list. -/
def asmSeq (lab : Nat → Option Nat) : Nat → List A.SInstr → Except String (List UInt8 × List Reloc)
  | _, [] => .ok ([], [])
  | off, i :: is => do
    let (bs, rs) ← asm.asmSI lab off i
    let (bs', rs') ← asmSeq lab (off + A.size i) is
    pure (bs ++ bs', rs ++ rs')

/-- The section offsets of the labels of `f` placed at section offset `off`. -/
def fnLabels (f : Fn A) (off : Nat) (l : Nat) : Option Nat :=
  if l ≤ f.blocks.length then some (off + f.labelOff l) else none

/-- Assembles the functions from section offset `off`, giving bytes, relocations and symbols.
A function's symbol is global when its name is in `ex`. -/
def asmFns (ex : List String) : Nat → List (Fn A) →
    Except String (List UInt8 × List Reloc × List Symbol)
  | _, [] => .ok ([], [], [])
  | off, f :: fs => do
    let (bs, rs) ← asmSeq asm (fnLabels f off) off f.code
    let (bs', rs', ss') ← asmFns ex (off + bs.length) fs
    pure (bs ++ bs', rs ++ rs', ⟨f.name, textSec, off, ex.contains f.name⟩ :: ss')

/-! The labels of a function are looked up once for every reference to one, and `labelOff`
sums the sizes of the blocks before the label. The compiled assembler instead computes the
offsets of all labels of a function once, in an array, and a `@[csimp]` lemma proves it equal. -/

/-- The offsets of labels `l, l + 1, …` of blocks `bs`, the first at `off`, onto `acc`. -/
def labelOffs (A : Arch) : List (List A.SInstr) → Nat → Array Nat → Array Nat
  | [], off, acc => acc.push off
  | b :: bs, off, acc => labelOffs A bs (off + seqSize A b) (acc.push off)

theorem labelOffs_get (A : Arch) : ∀ (bs : List (List A.SInstr)) (off : Nat) (acc : Array Nat)
    (l : Nat), (labelOffs A bs off acc)[acc.size + l]? =
      if l ≤ bs.length then some (off + blocksOff A bs l) else none
  | [], off, acc, l => by
    cases l <;> simp [labelOffs, blocksOff]
  | b :: bs, off, acc, 0 => by
    have := labelOffs_get A bs (off + seqSize A b) (acc.push off) 0
    have h2 : ∀ (cs : List (List A.SInstr)) (o : Nat) (a : Array Nat) (k : Nat), k < a.size →
        (labelOffs A cs o a)[k]? = a[k]? := by
      intro cs; induction cs with
      | nil => intro o a k hk; simp [labelOffs, Array.getElem?_push, Nat.ne_of_lt hk]
      | cons c cs ih =>
        intro o a k hk
        rw [labelOffs, ih _ _ _ (by simp; omega)]
        simp [Array.getElem?_push, Nat.ne_of_lt hk]
    rw [Nat.add_zero, labelOffs, h2 _ _ _ _ (by simp)]
    simp [blocksOff]
  | b :: bs, off, acc, l + 1 => by
    have := labelOffs_get A bs (off + seqSize A b) (acc.push off) l
    rw [Array.size_push, show acc.size + 1 + l = acc.size + (l + 1) by omega] at this
    simp only [labelOffs, this, blocksOff, List.length_cons, Nat.add_le_add_iff_right]
    split <;> simp only [Option.some.injEq]; omega

/-- `fnLabels` with the offsets of the labels in the array `offs`. -/
def fnLabelsArr (offs : Array Nat) (off l : Nat) : Option Nat := offs[l]?.map (off + ·)

theorem fnLabelsArr_eq (f : Fn A) (off : Nat) :
    fnLabelsArr (labelOffs A f.blocks (seqSize A f.entry) #[]) off = fnLabels f off := by
  funext l
  have := labelOffs_get A f.blocks (seqSize A f.entry) #[] l
  simp only [List.size_toArray, List.length_nil, Nat.zero_add] at this
  simp only [fnLabelsArr, this, fnLabels, Fn.labelOff]
  split <;> simp only [Option.map_some, Option.map_none]

/-- `asmFns` with the offsets of the labels of each function computed once, which is what the
compiled code runs. -/
def asmFnsFast (ex : List String) : Nat → List (Fn A) →
    Except String (List UInt8 × List Reloc × List Symbol)
  | _, [] => .ok ([], [], [])
  | off, f :: fs => do
    let offs := labelOffs A f.blocks (seqSize A f.entry) #[]
    let (bs, rs) ← asmSeq asm (fnLabelsArr offs off) off f.code
    let (bs', rs', ss') ← asmFnsFast ex (off + bs.length) fs
    pure (bs ++ bs', rs ++ rs', ⟨f.name, textSec, off, ex.contains f.name⟩ :: ss')

theorem asmFnsFast_eq (ex : List String) :
    ∀ (off : Nat) (fs : List (Fn A)), asmFnsFast asm ex off fs = asmFns asm ex off fs
  | _, [] => rfl
  | off, f :: fs => by
    simp only [asmFnsFast, asmFns, fnLabelsArr_eq]
    congr; funext x; rw [asmFnsFast_eq]

@[csimp] theorem asmFns_eq_fast : @asmFns = @asmFnsFast := by
  funext A asm ex off fs; exact (asmFnsFast_eq asm ex off fs).symm

/-- Lays out the data items from section offset `off`, giving bytes and symbols. -/
def asmData (ex : List String) : Nat → List (String × List UInt8) → List UInt8 × List Symbol
  | _, [] => ([], [])
  | off, d :: ds =>
    let r := asmData ex (off + d.2.length) ds
    (d.2 ++ r.1, ⟨d.1, rodataSec, off, ex.contains d.1⟩ :: r.2)

/-- Lays out the zero-initialised regions from section offset `off`, each at a multiple of 16,
giving the section's size and the symbols. -/
def asmBss (ex : List String) : Nat → List (String × Nat) → Nat × List Symbol
  | off, [] => (off, [])
  | off, b :: bs =>
    let o := (off + 15) / 16 * 16
    let r := asmBss ex (o + b.2) bs
    (r.1, ⟨b.1, bssSec, o, ex.contains b.1⟩ :: r.2)

/-- Assembles `P` into one object, with a global symbol for each name in `ex` that `P` defines and
a local symbol for every other. -/
def assembleObj (ex : List String) (P : Prog A) : Except String Obj := do
  let (text, relocs, fsyms) ← asmFns asm ex 0 P.funs
  let (rodata, dsyms) := asmData ex 0 P.data
  let (bssSize, bsyms) := asmBss ex 0 P.bss
  let syms := fsyms ++ dsyms ++ bsyms
  if text.length < 2 ^ 31 ∧ rodata.length < 2 ^ 31 then
    if Link.namesNodup (syms.map (·.name)) then
      pure ⟨[⟨".text", .text, asm.align, text, 0⟩, ⟨".rodata", .rodata, 8, rodata, 0⟩,
        ⟨".bss", .bss, 16, [], bssSize⟩], syms, relocs⟩
    else .error "assemble: duplicate symbol"
  else .error "assemble: section too large"

/-- The name of the entry function of `P`, as a list of at most one name. -/
def Prog.entryName (P : Prog A) : List String := (P.funs[P.main]?.map (·.name)).toList

/-- The assembler of a whole program, whose object exports only the entry function. -/
def assemble (P : Prog A) : Except String Obj := assembleObj asm P.entryName P

/-! ## Splitting a program over several objects -/

/-- The functions numbered from `i` that `grp` puts in object `k`, in order. -/
def groupFns (grp : Nat → Nat) (k : Nat) : Nat → List (Fn A) → List (Fn A)
  | _, [] => []
  | i, f :: fs => if grp i = k then f :: groupFns grp k (i + 1) fs else groupFns grp k (i + 1) fs

/-- Part `k` of the `n` parts of `P`, which holds the functions that `grp` puts in object `k`, and
for the last part also the data items and regions. -/
def Prog.part (P : Prog A) (grp : Nat → Nat) (n k : Nat) : Prog A :=
  { funs := groupFns grp k 0 P.funs, data := if k + 1 = n then P.data else [], main := 0,
    bss := if k + 1 = n then P.bss else [] }

/-- The names that the relocations of `o` refer to and that `o` does not define. -/
def _root_.Millipede.Obj.externs (o : Obj) : List String :=
  (o.relocs.map (·.sym)).filter fun n => !(o.symbols.any (·.name == n))

/-- Assembles each part with the same exports, in order. -/
def assembleParts (ex : List String) : List (Prog A) → Except String (List Obj)
  | [] => .ok []
  | Q :: Qs => do
    let o ← assembleObj asm ex Q
    let os ← assembleParts ex Qs
    pure (o :: os)

/-- Assembles the functions of `P` into `n` objects, function `i` into object `grp i`, with the
data items and regions in the last object. The objects first assembled without exports give the
names that some object refers to and does not define, and each object then exports those of its
symbols, together with the entry function. Calls between objects use the compiler's internal
calling convention, so the objects serve only to test the linker. -/
def assembleSplit (P : Prog A) (n : Nat) (grp : Nat → Nat) : Except String (List Obj) := do
  if 0 < n ∧ (List.range P.funs.length).all (grp · < n) then
    let parts := (List.range n).map (P.part grp n)
    let raw ← assembleParts asm [] parts
    let objs ← assembleParts asm (P.entryName ++ raw.flatMap Obj.externs) parts
    if (objs.flatMap fun o => o.symbols.map (·.name)).Nodup then pure objs
    else .error "assemble: a name defined by two objects"
  else .error "assemble: no objects, or a function in no object"

end Millipede.Asm
