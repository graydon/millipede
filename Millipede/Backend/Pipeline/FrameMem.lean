module

public import Millipede.Backend.LinStep
public import Millipede.Backend.Pipeline.Opt
import Millipede.Compile.LinTicks

/-!
# Local frame store-load forwarding and address normalization

Within a straight-line basic block, frame allocations, pointer additions, loads, and stores follow
known offsets from the frame's data block. This pass tracks those frame offsets, known small
byte-width bounds, and the values last stored to or loaded from each frame offset.

- Every `load` from a known `(offset, width)` cell whose value is still live and fits the load
  width is rewritten to a `mov` of that value.
- Remaining `load` and `store` accesses through a derived frame pointer are rebased onto the
  block's `frameAddr 0` root so that downstream `DeadStore` recognizes aliased frame overwrites
  (such as unrolled `zeroBytes` initialization).
- Algebraic zero identities (`+ 0`, `- 0`, `| 0`, `^ 0`, `<< 0`, `>> 0`, `>>> 0`) and redundant
  low-byte/low-32 masks are simplified to `mov`.

The transformation preserves code length, labels, and ticks, and `rewriteCode_keeps` proves that
every step runs in lockstep with identical machine state (`vals`, `mem`, `world`, `cost`, `calls`).
-/

@[expose] public section

namespace Millipede.Backend.FrameMem

open Millipede.Lin
open Millipede.Flat (BinOp Width)

/-! ## Analysis state and rewriting -/

/-- The straight-line knowledge tracked before an instruction:
- `root?`: a slot currently holding `frameAddr 0`
- `addrs`: `(slot, offset)` pairs where `slot` holds `dataAddr + offset`
- `bound`: `(slot, bytes)` pairs where `slot.toNat < 2 ^ (8 * bytes)`
- `cells`: `((offset, w), op)` pairs where loading `w` at `dataAddr + offset` yields `op` -/
structure FrameState where
  /-- slot currently holding `frameAddr 0` -/
  root? : Option Nat := none
  /-- slots holding known offsets from `dataAddr` -/
  addrs : List (Nat × Nat) := []
  /-- slots bounded strictly below `2 ^ (8 * bytes)` -/
  bound : List (Nat × Nat) := []
  /-- cached frame cells `(offset, width) ↦ operand` -/
  cells : List ((Nat × Width) × Operand Nat) := []
  deriving Repr, Inhabited

/-- Look up the value for key `k` in an association list. -/
def lookupSlot {α : Type} (m : List (Nat × α)) (k : Nat) : Option α :=
  (m.find? (·.1 == k)).map (·.2)

/-- Look up a cached cell `(off, w)` in `cells`. -/
def lookupCell (m : List ((Nat × Width) × Operand Nat)) (k : Nat × Width) : Option (Operand Nat) :=
  (m.find? (·.1 == k)).map (·.2)

/-- Drop every fact mentioning slot `dst` as a holder or stored value. -/
def FrameState.kill (fs : FrameState) (dst : Nat) : FrameState :=
  { root? := if fs.root? == some dst then none else fs.root?
    addrs := fs.addrs.filter (·.1 != dst)
    bound := fs.bound.filter (·.1 != dst)
    cells := fs.cells.filter fun (_, op) => op != .loc dst }

/-- Minimum byte count that a constant `v` fits in, up to `width` bits. -/
def immBoundBytes (width v : Nat) : Nat :=
  let v' := v % 2 ^ width
  if v' < 2 ^ 8 ∧ 8 ≤ width then 1
  else if v' < 2 ^ 16 ∧ 16 ≤ width then 2
  else if v' < 2 ^ 32 ∧ 32 ≤ width then 4
  else (width + 7) / 8

/-- Byte-width bound known for an operand, if any. -/
def operandBound (width : Nat) (fs : FrameState) : Operand Nat → Option Nat
  | .imm v => some (immBoundBytes width v)
  | .loc s => lookupSlot fs.bound s

/-- Whether `mask` is an all-ones mask `2 ^ (8 * maskBytes) - 1` fitting `width` and covering `b`
bytes. -/
def maskCoversBound (width b mask : Nat) : Bool :=
  (mask == 255 && b ≤ 1 && 8 ≤ width) ||
  (mask == 65535 && b ≤ 2 && 16 ≤ width) ||
  (mask == 4294967295 && b ≤ 4 && 32 ≤ width)

/-- Operand returned when a `bin` instruction reduces directly to a `mov`. -/
def simplifyBin (width : Nat) (fs : FrameState) (op : BinOp)
    (lhs rhs : Operand Nat) : Option (Operand Nat) :=
  match op, lhs, rhs with
  | .add, x, .imm 0 | .add, .imm 0, x => some x
  | .sub, x, .imm 0 => some x
  | .bor, x, .imm 0 | .bor, .imm 0, x => some x
  | .bxor, x, .imm 0 | .bxor, .imm 0, x => some x
  | .shl, x, .imm 0 | .shr, x, .imm 0 | .sar, x, .imm 0 => some x
  | .band, .loc s, .imm m | .band, .imm m, .loc s =>
    match lookupSlot fs.bound s with
    | some b => if maskCoversBound width b m then some (.loc s) else none
    | none => none
  | _, _, _ => none

/-- Byte bound implied by the result of a `bin` operation, if any. -/
def binBound (width : Nat) (fs : FrameState) (op : BinOp) (lhs rhs : Operand Nat) :
    Option Nat :=
  match op with
  | .band =>
    match operandBound width fs lhs, operandBound width fs rhs with
    | some ba, some bb => some (min ba bb)
    | some ba, none => some ba
    | none, some bb => some bb
    | none, none => none
  | .bor | .bxor =>
    match operandBound width fs lhs, operandBound width fs rhs with
    | some ba, some bb => some (max ba bb)
    | _, _ => none
  | .shr =>
    match rhs with
    | .imm k => if 32 ≤ width ∧ width ≤ 64 ∧ k < width ∧ width - 32 ≤ k then some 4 else none
    | .loc _ => none
  | .eq | .ne | .ult | .ule | .slt | .sle =>
    if 8 ≤ width then some 1 else none
  | _ => none

/-- Whether two byte intervals `[off1, off1 + wA.bytes)` and `[off2, off2 + wB.bytes)` are
disjoint and fit below `2 ^ width` without wraparound aliasing. -/
def disjointRanges (width off1 : Nat) (wA : Width) (off2 : Nat) (wB : Width) : Bool :=
  off1 + wA.bytes < 2 ^ width &&
  off2 + wB.bytes < 2 ^ width &&
  (off1 + wA.bytes ≤ off2 || off2 + wB.bytes ≤ off1)

/-- Normalized operand safe to cache when writing `src` into width `w` at `width` bits. -/
def storableOperand (width : Nat) (fs : FrameState) (w : Width) :
    Operand Nat → Option (Operand Nat)
  | .imm v =>
    if 8 * w.bytes ≤ width then some (.imm (v % 2 ^ (8 * w.bytes)))
    else some (.imm v)
  | .loc s =>
    let fits : Bool := decide (width ≤ 8 * w.bytes) ||
      match lookupSlot fs.bound s with
      | some b => decide (b ≤ w.bytes)
      | none => false
    if fits then some (.loc s) else none

/-- Resolve `addr + offset` to a known frame offset when `addr` holds a tracked frame offset. -/
def resolveAddr (fs : FrameState) (addr : Operand Nat) (offset : Nat) : Option Nat :=
  match addr with
  | .loc s => (lookupSlot fs.addrs s).map (· + offset)
  | .imm _ => none

/-- Update `fs` after a `mov dst src`. -/
def stepMov (width : Nat) (fs : FrameState) (dst : Nat) (src : Operand Nat) : FrameState :=
  let addr? := match src with | .loc s => lookupSlot fs.addrs s | .imm _ => none
  let b? := operandBound width fs src
  let fs1 := fs.kill dst
  { root? := match addr? with | some 0 => fs1.root?.or (some dst) | _ => fs1.root?
    addrs := match addr? with | some off => (dst, off) :: fs1.addrs | none => fs1.addrs
    bound := match b? with | some b => (dst, b) :: fs1.bound | none => fs1.bound
    cells := fs1.cells }

/-- Resolve `lhs + rhs` when one operand is a tracked frame offset and the other is an
immediate. -/
def addAddr (fs : FrameState) (op : BinOp) (lhs rhs : Operand Nat) : Option Nat :=
  match op, lhs, rhs with
  | .add, .loc s, .imm k | .add, .imm k, .loc s => (lookupSlot fs.addrs s).map (· + k)
  | _, _, _ => none

/-- Rewrite one instruction under `fs` and produce the updated `FrameState`. -/
def stepInstr (width : Nat) (fs : FrameState) (instr : Instr Nat) : Instr Nat × FrameState :=
  match instr with
  | .tick _ => (instr, fs)
  | .frameAddr dst off =>
    let fs1 := fs.kill dst
    (instr, { root? := if off == 0 && fs1.root?.isNone then some dst else fs1.root?
              addrs := (dst, off) :: fs1.addrs
              bound := fs1.bound
              cells := fs1.cells })
  | .mov dst src => (instr, stepMov width fs dst src)
  | .bin dst op lhs rhs =>
    match simplifyBin width fs op lhs rhs with
    | some src => (.mov dst src, stepMov width fs dst src)
    | none =>
      let addr? := addAddr fs op lhs rhs
      let b? := binBound width fs op lhs rhs
      let fs1 := fs.kill dst
      (instr, { root? := match addr? with | some 0 => fs1.root?.or (some dst) | _ => fs1.root?
                addrs := match addr? with | some off => (dst, off) :: fs1.addrs | none => fs1.addrs
                bound := match b? with | some b => (dst, b) :: fs1.bound | none => fs1.bound
                cells := fs1.cells })
  | .load dst w addr offset =>
    match resolveAddr fs addr offset with
    | some totalOff =>
      match lookupCell fs.cells (totalOff, w) with
      | some valOp => (.mov dst valOp, stepMov width fs dst valOp)
      | none =>
        let instr' := match fs.root? with
          | some r => .load dst w (.loc r) totalOff
          | none => instr
        let fs1 := fs.kill dst
        let fs2 := { fs1 with
          bound := (dst, w.bytes) :: fs1.bound
          cells := ((totalOff, w), .loc dst) :: fs1.cells }
        (instr', fs2)
    | none =>
      let fs1 := fs.kill dst
      (instr, { fs1 with bound := (dst, w.bytes) :: fs1.bound })
  | .store w addr offset src =>
    match resolveAddr fs addr offset with
    | some totalOff =>
      let instr' := match fs.root? with
        | some r => .store w (.loc r) totalOff src
        | none => instr
      let cells1 :=
        if totalOff + w.bytes < 2 ^ width then
          fs.cells.filter fun (k, _) => disjointRanges width k.1 k.2 totalOff w
        else []
      let cells2 := match storableOperand width fs w src with
        | some valOp => ((totalOff, w), valOp) :: cells1
        | none => cells1
      (instr', { fs with cells := cells2 })
    | none => (instr, { fs with cells := [] })
  | .loadIdx dst w _ _ _ _ =>
    let fs1 := fs.kill dst
    (instr, { fs1 with bound := (dst, w.bytes) :: fs1.bound })
  | .storeIdx .. => (instr, { fs with cells := [] })
  | .label _ | .call .. | .syscall .. | .jmp _ | .jnz .. | .jcmp .. | .ret _ => (instr, {})

/-- Rewrite `code` from an initial `FrameState`. -/
def rewriteFrom (width : Nat) (fs : FrameState) : List (Instr Nat) → List (Instr Nat)
  | [] => []
  | instr :: rest =>
    let (instr', fs') := stepInstr width fs instr
    instr' :: rewriteFrom width fs' rest

/-- The `FrameState` computed before index `pc` of `code`. -/
def stateAt (width : Nat) (fs : FrameState) : List (Instr Nat) → Nat → FrameState
  | [], _ => fs
  | _, 0 => fs
  | instr :: rest, pc + 1 => stateAt width (stepInstr width fs instr).2 rest pc

/-- Rewrite a function's code. -/
def rewriteCode (width : Nat) (code : List (Instr Nat)) : List (Instr Nat) :=
  rewriteFrom width {} code

/-! ## Structural facts -/

theorem rewriteFrom_length (width : Nat) (fs : FrameState) (code : List (Instr Nat)) :
    (rewriteFrom width fs code).length = code.length := by
  induction code generalizing fs with
  | nil => rfl
  | cons _ _ ih => simp [rewriteFrom, ih]

theorem rewriteFrom_get (width : Nat) :
    ∀ (fs : FrameState) (code : List (Instr Nat)) (pc : Nat) (instr : Instr Nat),
      code[pc]? = some instr →
      (rewriteFrom width fs code)[pc]? = some (stepInstr width (stateAt width fs code pc) instr).1
  | _, [], _, _, h => by simp at h
  | fs, instr :: rest, 0, _, h => by cases h; rfl
  | fs, hd :: rest, pc + 1, instr, h => by
    simp only [rewriteFrom, stateAt, List.getElem?_cons_succ] at h ⊢
    exact rewriteFrom_get width (stepInstr width fs hd).2 rest pc instr h

theorem stateAt_succ (width : Nat) :
    ∀ (fs : FrameState) (code : List (Instr Nat)) (pc : Nat) (instr : Instr Nat),
      code[pc]? = some instr →
      stateAt width fs code (pc + 1) = (stepInstr width (stateAt width fs code pc) instr).2 := by
  intro fs code pc
  induction pc generalizing fs code with
  | zero =>
    intro instr h
    cases code with
    | nil => simp at h
    | cons hd rest =>
      cases h
      cases rest <;> rfl
  | succ pc ih =>
    intro instr h
    cases code with
    | nil => simp at h
    | cons hd rest =>
      simp only [List.getElem?_cons_succ] at h
      exact ih (stepInstr width fs hd).2 rest instr h

theorem labelOf_stepInstr (width : Nat) (fs : FrameState) (instr : Instr Nat) :
    labelOf (stepInstr width fs instr).1 = labelOf instr := by
  cases instr <;> simp only [stepInstr]
  all_goals try rfl
  · cases simplifyBin width fs _ _ _ <;> rfl
  · split
    · split
      · rfl
      · split <;> rfl
    · rfl
  · split
    · split <;> rfl
    · rfl

theorem rewriteFrom_labels (width : Nat) (fs : FrameState) (code : List (Instr Nat)) :
    (rewriteFrom width fs code).map labelOf = code.map labelOf := by
  induction code generalizing fs with
  | nil => rfl
  | cons instr rest ih => simp [rewriteFrom, labelOf_stepInstr, ih]

theorem findLabel_rewrite (width : Nat) (code : List (Instr Nat)) (l : Nat) :
    findLabel (rewriteCode width code) l = findLabel code l := by
  unfold rewriteCode
  exact (findLabel_congr (rewriteFrom_labels width {} code).symm l).symm

/-! ## Arithmetic and memory lemmas -/

/-- `effectiveAddr` on `dataAddr + baseOff` plus `offset` equals `dataAddr + (baseOff + offset)`
modulo `2 ^ width`. -/
theorem effectiveAddr_frame {width : Nat} (dataAddr baseOff offset : Nat) :
    effectiveAddr (BitVec.ofNat width (dataAddr + baseOff)) offset =
      (BitVec.ofNat width (dataAddr + (baseOff + offset))).toNat := by
  simp only [effectiveAddr, ← BitVec.ofNat_add, Nat.add_assoc]

/-- Two modulo-shifted small offsets collide only if the underlying offsets are equal when both fit
below `2 ^ width`. -/
theorem disjoint_bytes_ne {width dataAddr off1 : Nat} {wA : Width} {off2 : Nat} {wB : Width}
    (disj : disjointRanges width off1 wA off2 wB = true) {i j : Nat}
    (hi : i < wA.bytes) (hj : j < wB.bytes) :
    (BitVec.ofNat width (dataAddr + off1)).toNat + i ≠
      (BitVec.ofNat width (dataAddr + off2)).toNat + j := by
  simp only [disjointRanges, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at disj
  obtain ⟨⟨lt1, lt2⟩, apart⟩ := disj
  intro heq
  have hmod : BitVec.ofNat width (dataAddr + off1 + i) = BitVec.ofNat width (dataAddr + off2 + j) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    have h1 : (dataAddr + off1 + i) % 2 ^ width = ((dataAddr + off1) % 2 ^ width + i) % 2 ^ width := by
      simp [Nat.add_mod]
    have h2 : (dataAddr + off2 + j) % 2 ^ width = ((dataAddr + off2) % 2 ^ width + j) % 2 ^ width := by
      simp [Nat.add_mod]
    rw [h1, h2]
    have hm1 : (BitVec.ofNat width (dataAddr + off1)).toNat = (dataAddr + off1) % 2 ^ width :=
      BitVec.toNat_ofNat _ _
    have hm2 : (BitVec.ofNat width (dataAddr + off2)).toNat = (dataAddr + off2) % 2 ^ width :=
      BitVec.toNat_ofNat _ _
    rw [← hm1, ← hm2, heq]
  have ha : BitVec.ofNat width dataAddr + BitVec.ofNat width (off1 + i) =
      BitVec.ofNat width dataAddr + BitVec.ofNat width (off2 + j) := by
    rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, ← Nat.add_assoc, ← Nat.add_assoc]
    exact hmod
  have hsub : BitVec.ofNat width (off1 + i) = BitVec.ofNat width (off2 + j) := by
    have hc := congrArg (· - BitVec.ofNat width dataAddr) ha
    simpa [BitVec.add_comm] using hc
  have ht := congrArg BitVec.toNat hsub
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off1 + i < 2 ^ width),
    Nat.mod_eq_of_lt (by omega : off2 + j < 2 ^ width)] at ht
  omega

private theorem mem_writeNat_bytes (mem : Memory) (addr count value a : Nat) :
    (mem.writeNat addr count value).bytes a =
      if addr ≤ a ∧ a < addr + count then UInt8.ofNat (value / 256 ^ (a - addr))
      else mem.bytes a := by
  simp only [Memory.writeNat, Memory.writeBytes,
    show (Memory.natBytes value count).length = count by simp [Memory.natBytes]]
  split
  · simp [Memory.natBytes, List.getD_eq_getElem?_getD, show a - addr < count by omega]
  · rfl

private theorem mem_writeNat_bytes_apart (mem : Memory) {addr count : Nat} (value : Nat) {a : Nat}
    (apart : a < addr ∨ addr + count ≤ a) : (mem.writeNat addr count value).bytes a = mem.bytes a :=
  (mem_writeNat_bytes mem addr count value a).trans (ite_eq_right_iff.mpr (by omega))

private theorem mem_readNat_succ (mem : Memory) (addr count : Nat) :
    mem.readNat addr (count + 1) = mem.readNat (addr + 1) count * 256 + (mem.bytes addr).toNat := by
  simp only [Memory.readNat, List.range_succ_eq_map, List.foldr_cons, List.foldr_map, Nat.add_zero]
  congr 2
  simp only [Nat.succ_eq_add_one, Nat.add_comm _ 1, Nat.add_assoc, Nat.add_left_comm addr 1]

private theorem mem_readNat_congr {mem mem' : Memory} {addr count : Nat}
    (same : ∀ i, i < count → mem'.bytes (addr + i) = mem.bytes (addr + i)) :
    mem'.readNat addr count = mem.readNat addr count := by
  induction count generalizing addr with
  | zero => rfl
  | succ _ ih =>
    rw [mem_readNat_succ, mem_readNat_succ, ih (fun i lt => by
      have := same (i + 1) (by omega); rwa [Nat.add_assoc, Nat.add_comm 1 i]),
      show mem'.bytes addr = mem.bytes addr from same 0 (by omega)]

private theorem mem_access_of_regions {mem mem' : Memory} (regions : mem'.regions = mem.regions)
    (addr count : Nat) : mem'.readable addr count = mem.readable addr count ∧
      mem'.writable addr count = mem.writable addr count := by
  simp [Memory.readable, Memory.writable, regions]

private theorem mem_readNat_of_bytes (mem : Memory) (addr count value : Nat)
    (holds : ∀ i, i < count → mem.bytes (addr + i) = UInt8.ofNat (value / 256 ^ i)) :
    mem.readNat addr count = value % 256 ^ count := by
  induction count generalizing addr value with
  | zero => simp [Memory.readNat, Nat.mod_one]
  | succ count ih =>
    rw [mem_readNat_succ, ih (addr + 1) (value / 256) (fun i lt => by
        have := holds (i + 1) (by omega)
        rw [Nat.add_assoc, Nat.add_comm 1 i, this, Nat.pow_succ', Nat.div_div_eq_div_mul]),
      show mem.bytes addr = _ from holds 0 (by omega), Nat.pow_succ', Nat.mod_mul]
    simp
    omega

/-- Generic width read-back after `writeNat`. -/
theorem loadWord_writeNat_gen {width : Nat} {mem : Memory} {addr count value : Nat}
    (writable : mem.writable addr count = true) :
    loadWord width (mem.writeNat addr count value) count addr =
      some (BitVec.ofNat width (value % 2 ^ (8 * count))) := by
  have hpow : 256 ^ count = 2 ^ (8 * count) := by
    rw [show (256 : Nat) = 2 ^ 8 by rfl, ← Nat.pow_mul]
  have read : (mem.writeNat addr count value).readNat addr count = value % 2 ^ (8 * count) := by
    rw [mem_readNat_of_bytes _ addr count value fun i lt => by
      rw [mem_writeNat_bytes]; simp [lt]]
    rw [hpow]
  have readable := (mem_access_of_regions (mem := mem) (mem' := mem.writeNat addr count value)
    rfl addr count).1
  simp [loadWord, readable, Memory.readable_of_writable writable, read]

theorem lookupSlot_mem {α : Type} : ∀ {m : List (Nat × α)} {k : Nat} {v : α},
    lookupSlot m k = some v → (k, v) ∈ m
  | [], _, _, h => by simp [lookupSlot] at h
  | (k', v') :: rest, k, v, h => by
    simp only [lookupSlot, List.find?] at h
    split at h
    · rename_i heq
      simp only [beq_iff_eq] at heq
      simp only [Option.map_some, Option.some.injEq] at h
      subst heq h
      exact List.Mem.head _
    · exact List.Mem.tail _ (lookupSlot_mem h)

theorem lookupCell_mem : ∀ {m : List ((Nat × Width) × Operand Nat)} {k : Nat × Width} {v : Operand Nat},
    lookupCell m k = some v → (k, v) ∈ m
  | [], _, _, h => by simp [lookupCell] at h
  | (k', v') :: rest, k, v, h => by
    simp only [lookupCell, List.find?] at h
    split at h
    · rename_i heq
      simp only [beq_iff_eq] at heq
      simp only [Option.map_some, Option.some.injEq] at h
      subst heq h
      exact List.Mem.head _
    · exact List.Mem.tail _ (lookupCell_mem h)

/-- `storableOperand` yields a value preserved by `storeWord` and `loadWord`. -/
theorem loadWord_storable {width : Nat} {mem : Memory} {addr : Nat} {w : Width}
    {fs : FrameState} {vals : Nat → Word width} {src valOp : Operand Nat}
    (bound : ∀ p ∈ fs.bound, (vals p.1).toNat < 2 ^ (8 * p.2))
    (writable : mem.writable addr w.bytes = true)
    (hst : storableOperand width fs w src = some valOp) :
    loadWord width (mem.writeNat addr w.bytes (Operand.eval vals src).toNat) w.bytes addr =
      some (Operand.eval vals valOp) := by
  rw [loadWord_writeNat_gen writable]
  congr 1
  cases src with
  | imm v =>
    simp only [storableOperand, Operand.eval] at hst ⊢
    by_cases hle : 8 * w.bytes ≤ width
    · simp only [hle, ↓reduceIte, Option.some.injEq] at hst
      subst hst
      have hpow : 2 ^ (8 * w.bytes) ∣ 2 ^ width := Nat.pow_dvd_pow 2 hle
      have hlt : v % 2 ^ (8 * w.bytes) < 2 ^ width :=
        Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by omega) hle)
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat]
      rw [Nat.mod_mod_of_dvd v hpow, Nat.mod_eq_of_lt hlt]
    · simp only [hle, ↓reduceIte, Option.some.injEq] at hst
      subst hst
      have hlt : (BitVec.ofNat width v).toNat < 2 ^ (8 * w.bytes) :=
        Nat.lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by omega) (by omega))
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat] at hlt ⊢
      rw [Nat.mod_eq_of_lt hlt, Nat.mod_mod]
  | loc s =>
    simp only [storableOperand] at hst
    by_cases hfits : (decide (width ≤ 8 * w.bytes) ||
        match lookupSlot fs.bound s with
        | some b => decide (b ≤ w.bytes)
        | none => false) = true
    · simp only [hfits, ↓reduceIte, Option.some.injEq] at hst
      subst hst
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hfits
      have hlt : (vals s).toNat < 2 ^ (8 * w.bytes) := by
        rcases hfits with hwidth | hb
        · exact Nat.lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by omega) hwidth)
        · cases hs : lookupSlot fs.bound s with
          | none => simp [hs] at hb
          | some b =>
            simp only [hs, decide_eq_true_eq] at hb
            exact Nat.lt_of_lt_of_le (bound _ (lookupSlot_mem hs))
              (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left 8 hb))
      simp [Operand.eval, Nat.mod_eq_of_lt hlt]
    · simp [hfits] at hst

/-! ## Simulation invariant and soundness -/

/-- The invariant that `FrameState` accurately describes `state`. -/
structure FrameHold (width : Nat) (setting : Setting Nat width)
    (state : State Nat width) (fs : FrameState) : Prop where
  /-- `root?` holds `dataAddr` -/
  root : ∀ r, fs.root? = some r → state.vals r = BitVec.ofNat width setting.dataAddr
  /-- each pair in `addrs` holds `dataAddr + off` -/
  addrs : ∀ p ∈ fs.addrs, state.vals p.1 = BitVec.ofNat width (setting.dataAddr + p.2)
  /-- each pair in `bound` fits below `2 ^ (8 * bytes)` -/
  bound : ∀ p ∈ fs.bound, (state.vals p.1).toNat < 2 ^ (8 * p.2)
  /-- each cell in `cells` reads back as its stored operand -/
  cells : ∀ c ∈ fs.cells,
    loadWord width state.mem c.1.2.bytes (BitVec.ofNat width (setting.dataAddr + c.1.1)).toNat =
      some (Operand.eval state.vals c.2)

theorem FrameHold.empty {width : Nat} (setting : Setting Nat width) (state : State Nat width) :
    FrameHold width setting state {} where
  root _ h := by cases h
  addrs _ h := by cases h
  bound _ h := by cases h
  cells _ h := by cases h

/-! ## Duplicate lookupSlot_mem/lookupCell_mem removal -/

theorem FrameHold.kill {width : Nat} {setting : Setting Nat width} {state : State Nat width}
    {fs : FrameState} (hold : FrameHold width setting state fs) (dst : Nat) (val : Word width) :
    FrameHold width setting { state with vals := setVal state.vals dst val } (fs.kill dst) where
  root r hr := by
    simp only [FrameState.kill] at hr
    split at hr
    · cases hr
    · rename_i hne
      have hd : r ≠ dst := by rintro rfl; exact hne (by simp [hr])
      simp [setVal, hd, hold.root r hr]
  addrs p hp := by
    simp only [FrameState.kill, List.mem_filter, bne_iff_ne, ne_eq] at hp
    simp [setVal, hp.2, hold.addrs p hp.1]
  bound p hp := by
    simp only [FrameState.kill, List.mem_filter, bne_iff_ne, ne_eq] at hp
    simp [setVal, hp.2, hold.bound p hp.1]
  cells c hc := by
    simp only [FrameState.kill, List.mem_filter, bne_iff_ne, ne_eq] at hc
    rw [hold.cells c hc.1]
    congr 1
    cases hc2 : c.2 with
    | imm v => rfl
    | loc s =>
      have hs : s ≠ dst := fun h => hc.2 (by simp [hc2, h])
      simp [Operand.eval, setVal, hs]

theorem FrameHold.nextPc {width : Nat} {setting : Setting Nat width} {state : State Nat width}
    {fs : FrameState} (hold : FrameHold width setting state fs) (pc' cost' : Nat) :
    FrameHold width setting { state with pc := pc', cost := cost' } fs where
  root := hold.root
  addrs := hold.addrs
  bound := hold.bound
  cells := hold.cells

theorem operandBound_lt {width : Nat} {setting : Setting Nat width} {state : State Nat width}
    {fs : FrameState} (hold : FrameHold width setting state fs) {op : Operand Nat} {b : Nat}
    (hb : operandBound width fs op = some b) : (Operand.eval state.vals op).toNat < 2 ^ (8 * b) := by
  cases op with
  | loc s => exact hold.bound _ (lookupSlot_mem hb)
  | imm v =>
    simp only [operandBound, immBoundBytes] at hb
    simp only [Operand.eval, BitVec.toNat_ofNat]
    split at hb
    · rename_i h1; cases hb; exact h1.1
    · split at hb
      · rename_i h2; cases hb; exact h2.1
      · split at hb
        · rename_i h3; cases hb; exact h3.1
        · cases hb
          have := Nat.mod_lt v (Nat.two_pow_pos width)
          exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))

theorem maskCoversBound_eq {width b mask : Nat} (hm : maskCoversBound width b mask = true)
    {x : Word width} (hx : x.toNat < 2 ^ (8 * b)) : x &&& BitVec.ofNat width mask = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  simp only [maskCoversBound, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hm
  rcases hm with (⟨⟨rfl, hb⟩, hw⟩ | ⟨⟨rfl, hb⟩, hw⟩) | ⟨⟨rfl, hb⟩, hw⟩
  · have hlt : x.toNat < 2 ^ 8 := Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega))
    have hmod : 255 % 2 ^ width = 2 ^ 8 - 1 := Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by omega)
      (Nat.pow_le_pow_right (by omega) hw))
    rw [hmod, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt]
  · have hlt : x.toNat < 2 ^ 16 := Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega))
    have hmod : 65535 % 2 ^ width = 2 ^ 16 - 1 := Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by omega)
      (Nat.pow_le_pow_right (by omega) hw))
    rw [hmod, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt]
  · have hlt : x.toNat < 2 ^ 32 := Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega))
    have hmod : 4294967295 % 2 ^ width = 2 ^ 32 - 1 :=
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by omega) hw))
    rw [hmod, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt]

theorem simplifyBin_eval {width : Nat} {setting : Setting Nat width} {state : State Nat width}
    {fs : FrameState} (hold : FrameHold width setting state fs) {op : BinOp}
    {lhs rhs src : Operand Nat} (hsim : simplifyBin width fs op lhs rhs = some src) :
    op.eval (Operand.eval state.vals lhs) (Operand.eval state.vals rhs) =
      Operand.eval state.vals src := by
  cases op <;> simp only [simplifyBin] at hsim
  all_goals try cases hsim
  · rcases lhs with ls | lv <;> rcases rhs with rs | rv
    · cases hsim
    · cases rv with | zero => cases hsim; simp [BinOp.eval, Operand.eval] | succ _ => cases hsim
    · cases lv with | zero => cases hsim; simp [BinOp.eval, Operand.eval] | succ _ => cases hsim
    · cases rv with
      | zero => cases hsim; simp [BinOp.eval, Operand.eval]
      | succ _ => cases lv with | zero => cases hsim; simp [BinOp.eval, Operand.eval] | succ _ => cases hsim
  · rcases rhs with rs | rv
    · cases hsim
    · cases rv with | zero => cases hsim; simp [BinOp.eval, Operand.eval] | succ _ => cases hsim
  · rcases lhs with ls | lv <;> rcases rhs with rs | rv
    · cases hsim
    · cases hl : lookupSlot fs.bound ls with
      | none => simp [hl] at hsim
      | some b =>
        simp only [hl] at hsim
        split at hsim
        · rename_i hm; cases hsim
          exact maskCoversBound_eq hm (hold.bound _ (lookupSlot_mem hl))
        · cases hsim
    · cases hr : lookupSlot fs.bound rs with
      | none => simp [hr] at hsim
      | some b =>
        simp only [hr] at hsim
        split at hsim
        · rename_i hm; cases hsim
          rw [BinOp.eval, BitVec.and_comm]
          exact maskCoversBound_eq hm (hold.bound _ (lookupSlot_mem hr))
        · cases hsim
    · cases hsim
  · rcases lhs with ls | lv <;> rcases rhs with rs | rv
    · cases hsim
    · cases rv with | zero => cases hsim; simp [BinOp.eval, Operand.eval] | succ _ => cases hsim
    · cases lv with | zero => cases hsim; simp [BinOp.eval, Operand.eval] | succ _ => cases hsim
    · cases rv with
      | zero => cases hsim; simp [BinOp.eval, Operand.eval]
      | succ _ => cases lv with | zero => cases hsim; simp [BinOp.eval, Operand.eval] | succ _ => cases hsim
  · rcases lhs with ls | lv <;> rcases rhs with rs | rv
    · cases hsim
    · cases rv with | zero => cases hsim; simp [BinOp.eval, Operand.eval] | succ _ => cases hsim
    · cases lv with | zero => cases hsim; simp [BinOp.eval, Operand.eval] | succ _ => cases hsim
    · cases rv with
      | zero => cases hsim; simp [BinOp.eval, Operand.eval]
      | succ _ => cases lv with | zero => cases hsim; simp [BinOp.eval, Operand.eval] | succ _ => cases hsim
  · rcases rhs with rs | rv
    · cases hsim
    · cases rv with | zero => cases hsim; simp [BinOp.eval, Operand.eval] | succ _ => cases hsim
  · rcases rhs with rs | rv
    · cases hsim
    · cases rv with | zero => cases hsim; simp [BinOp.eval, Operand.eval] | succ _ => cases hsim
  · rcases rhs with rs | rv
    · cases hsim
    · cases rv with | zero => cases hsim; simp [BinOp.eval, Operand.eval] | succ _ => cases hsim

theorem binBound_lt {width : Nat} {setting : Setting Nat width} {state : State Nat width}
    {fs : FrameState} (hold : FrameHold width setting state fs) {op : BinOp}
    {lhs rhs : Operand Nat} {b : Nat} (hb : binBound width fs op lhs rhs = some b) :
    (op.eval (Operand.eval state.vals lhs) (Operand.eval state.vals rhs)).toNat < 2 ^ (8 * b) := by
  have cmp_prop : ∀ p : Prop, ∀ [Decidable p],
      ((if p then (1 : Word width) else 0).toNat) < 2 ^ (8 * 1) := by
    intro p _
    by_cases hp : p <;> simp [hp]
    exact Nat.lt_of_le_of_lt (Nat.mod_le 1 _) (by omega)
  have cmp_bool : ∀ c : Bool,
      ((if c then (1 : Word width) else 0).toNat) < 2 ^ (8 * 1) := by
    intro c
    cases c <;> simp
    exact Nat.lt_of_le_of_lt (Nat.mod_le 1 _) (by omega)
  cases op <;> simp only [binBound] at hb
  all_goals try cases hb
  · -- band
    simp only [BinOp.eval]
    rw [BitVec.toNat_and]
    cases ha : operandBound width fs lhs <;> cases hbb : operandBound width fs rhs <;>
      simp only [ha, hbb] at hb
    · cases hb
    · cases hb; exact Nat.lt_of_le_of_lt Nat.and_le_right (operandBound_lt hold hbb)
    · cases hb; exact Nat.lt_of_le_of_lt Nat.and_le_left (operandBound_lt hold ha)
    · cases hb
      rename_i ba bb
      by_cases hle : ba ≤ bb
      · rw [Nat.min_eq_left hle]; exact Nat.lt_of_le_of_lt Nat.and_le_left (operandBound_lt hold ha)
      · rw [Nat.min_eq_right (by omega)]; exact Nat.lt_of_le_of_lt Nat.and_le_right (operandBound_lt hold hbb)
  · -- bor
    cases ha : operandBound width fs lhs <;> cases hbb : operandBound width fs rhs <;>
      simp only [ha, hbb] at hb
    · cases hb
    · cases hb
    · cases hb
    · cases hb
      rename_i ba bb
      have h1 := Nat.lt_of_lt_of_le (operandBound_lt hold ha)
        (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left 8 (Nat.le_max_left ba bb)))
      have h2 := Nat.lt_of_lt_of_le (operandBound_lt hold hbb)
        (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left 8 (Nat.le_max_right ba bb)))
      simp only [BinOp.eval, BitVec.toNat_or]
      exact Nat.or_lt_two_pow h1 h2
  · -- bxor
    cases ha : operandBound width fs lhs <;> cases hbb : operandBound width fs rhs <;>
      simp only [ha, hbb] at hb
    · cases hb
    · cases hb
    · cases hb
    · cases hb
      rename_i ba bb
      have h1 := Nat.lt_of_lt_of_le (operandBound_lt hold ha)
        (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left 8 (Nat.le_max_left ba bb)))
      have h2 := Nat.lt_of_lt_of_le (operandBound_lt hold hbb)
        (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left 8 (Nat.le_max_right ba bb)))
      simp only [BinOp.eval, BitVec.toNat_xor]
      exact Nat.xor_lt_two_pow h1 h2
  · -- shr
    cases rhs with
    | loc _ => cases hb
    | imm k =>
      dsimp only at hb
      by_cases hcond : 32 ≤ width ∧ width ≤ 64 ∧ k < width ∧ width - 32 ≤ k
      · simp only [hcond] at hb
        obtain rfl : 4 = b := Option.some.inj hb
        obtain ⟨hw32, hw64, hklt, hkge⟩ := hcond
        simp only [BinOp.eval, Operand.eval, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
        have hk2 : k < 2 ^ width := Nat.lt_trans hklt Nat.lt_two_pow_self
        have hkmod : (k % 2 ^ width) % width = k := by rw [Nat.mod_eq_of_lt hk2, Nat.mod_eq_of_lt hklt]
        rw [hkmod, Nat.shiftRight_eq_div_pow]
        have hx := (Operand.eval state.vals lhs).isLt
        have hdiv : (Operand.eval state.vals lhs).toNat / 2 ^ k < 2 ^ (width - k) := by
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k), ← Nat.pow_add, Nat.sub_add_cancel (by omega)]
          exact hx
        exact Nat.lt_of_lt_of_le hdiv (Nat.pow_le_pow_right (by omega) (by omega))
      · simp only [hcond, ↓reduceIte] at hb; cases hb
  · split at hb <;> cases hb; simp only [BinOp.eval]; exact cmp_prop _
  · split at hb <;> cases hb
    simp only [BinOp.eval]
    by_cases he : Operand.eval state.vals lhs = Operand.eval state.vals rhs <;> simp [he]
    exact Nat.lt_of_le_of_lt (Nat.mod_le 1 _) (by omega)
  · split at hb <;> cases hb; simp only [BinOp.eval]; exact cmp_prop _
  · split at hb <;> cases hb; simp only [BinOp.eval]; exact cmp_prop _
  · split at hb <;> cases hb; simp only [BinOp.eval]; exact cmp_bool _
  · split at hb <;> cases hb; simp only [BinOp.eval]; exact cmp_bool _

theorem resolveAddr_eq {width : Nat} {setting : Setting Nat width} {state : State Nat width}
    {fs : FrameState} (hold : FrameHold width setting state fs) {addr : Operand Nat}
    {offset totalOff : Nat} (h : resolveAddr fs addr offset = some totalOff) :
    effectiveAddr (Operand.eval state.vals addr) offset =
      (BitVec.ofNat width (setting.dataAddr + totalOff)).toNat := by
  cases addr with
  | imm _ => simp [resolveAddr] at h
  | loc s =>
    simp only [resolveAddr, Option.map_eq_some_iff] at h
    obtain ⟨baseOff, hlook, rfl⟩ := h
    have hs := hold.addrs _ (lookupSlot_mem hlook)
    simp only [Operand.eval, hs]
    exact effectiveAddr_frame setting.dataAddr baseOff offset

theorem stepMov_hold {width : Nat} {setting : Setting Nat width} {state : State Nat width}
    {fs : FrameState} (hold : FrameHold width setting state fs) (dst : Nat) (src : Operand Nat)
    (pc' : Nat) :
    FrameHold width setting
      { state with pc := pc', vals := setVal state.vals dst (Operand.eval state.vals src) }
      (stepMov width fs dst src) := by
  have hk := (hold.kill dst (Operand.eval state.vals src)).nextPc pc' state.cost
  have hs_addr : ∀ off, (match src with | .loc s => lookupSlot fs.addrs s | .imm _ => none) =
      some off → Operand.eval state.vals src = BitVec.ofNat width (setting.dataAddr + off) := by
    intro off ha
    cases src with
    | imm _ => cases ha
    | loc s => exact hold.addrs _ (lookupSlot_mem ha)
  refine { root := ?_, addrs := ?_, bound := ?_, cells := hk.cells }
  · intro r hr
    simp only [stepMov] at hr
    split at hr
    · rename_i h0
      cases hroot : (fs.kill dst).root? with
      | some r' =>
        simp only [hroot, Option.or, Option.some.injEq] at hr
        subst hr
        exact hk.root r' hroot
      | none =>
        simp only [hroot, Option.or, Option.some.injEq] at hr
        subst hr
        simp only [setVal, ↓reduceIte]
        simpa using hs_addr 0 h0
    · exact hk.root r hr
  · intro p hp
    simp only [stepMov] at hp
    split at hp
    · rename_i off hoff
      rcases List.mem_cons.mp hp with rfl | hp'
      · simp [setVal, hs_addr off hoff]
      · exact hk.addrs p hp'
    · exact hk.addrs p hp
  · intro p hp
    simp only [stepMov] at hp
    split at hp
    · rename_i b hb
      rcases List.mem_cons.mp hp with rfl | hp'
      · simp only [setVal, ↓reduceIte]
        exact operandBound_lt hold hb
      · exact hk.bound p hp'
    · exact hk.bound p hp

/-- Reading `count` bytes yields a number below `2 ^ (8 * count)`. -/
theorem readNat_lt_two_pow (mem : Memory) (addr count : Nat) :
    mem.readNat addr count < 2 ^ (8 * count) := by
  have hpow : 256 ^ count = 2 ^ (8 * count) := by
    rw [show (256 : Nat) = 2 ^ 8 by rfl, ← Nat.pow_mul]
  rw [← hpow]
  clear hpow
  induction count generalizing addr with
  | zero => simp [Memory.readNat]
  | succ n ih =>
    rw [mem_readNat_succ, Nat.pow_succ']
    have ih1 : mem.readNat (addr + 1) n + 1 ≤ 256 ^ n := ih (addr + 1)
    have hb : (mem.bytes addr).toNat < 256 := UInt8.toNat_lt (mem.bytes addr)
    calc mem.readNat (addr + 1) n * 256 + (mem.bytes addr).toNat
      _ < (mem.readNat (addr + 1) n + 1) * 256 := by omega
      _ ≤ 256 ^ n * 256 := Nat.mul_le_mul_right 256 ih1
      _ = 256 * 256 ^ n := Nat.mul_comm _ _

/-- A loaded word fits in `w.bytes` bytes. -/
theorem loadWord_toNat_lt {width : Nat} {mem : Memory} {w : Width} {addr : Nat} {value : Word width}
    (hload : loadWord width mem w.bytes addr = some value) : value.toNat < 2 ^ (8 * w.bytes) := by
  simp only [loadWord] at hload
  split at hload
  · cases hload
    rw [BitVec.toNat_ofNat]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (readNat_lt_two_pow mem addr w.bytes)
  · cases hload

/-- One instruction rewritten at `fs` takes the exact same `step` when `FrameHold` holds, and
either jumps to a label or leaves `FrameHold` for the updated `FrameState`. -/
theorem step_stepInstr {width : Nat} (setting : Setting Nat width)
    (code : List (Instr Nat)) (state : State Nat width) (fs : FrameState)
    (hold : FrameHold width setting state fs) {instr : Instr Nat}
    (hget : code[state.pc]? = some instr)
    (hget' : (rewriteCode width code)[state.pc]? = some (stepInstr width fs instr).1) :
    step setting (rewriteCode width code) state = step setting code state ∧
      ∀ next, step setting code state = some (.running next) →
        ((∃ l, code[next.pc]? = some (.label l)) ∨
          (next.pc = state.pc + 1 ∧ FrameHold width setting next (stepInstr width fs instr).2)) := by
  have hlabels : ∀ l, findLabel (rewriteCode width code) l = findLabel code l :=
    findLabel_rewrite width code
  cases instr with
  | tick n =>
    simp only [stepInstr] at hget' ⊢
    rw [step_tick setting hget, step_tick setting hget']
    refine ⟨rfl, fun next hnext => ?_⟩
    cases hnext
    exact .inr ⟨rfl, hold.nextPc (state.pc + 1) (state.cost + n)⟩
  | label l =>
    simp only [stepInstr] at hget' ⊢
    rw [step_label setting hget, step_label setting hget']
    refine ⟨rfl, fun next hnext => ?_⟩
    cases hnext
    exact .inr ⟨rfl, FrameHold.empty setting _⟩
  | mov dst src =>
    simp only [stepInstr] at hget' ⊢
    rw [step_mov setting hget, step_mov setting hget']
    refine ⟨rfl, fun next hnext => ?_⟩
    cases hnext
    exact .inr ⟨rfl, stepMov_hold hold dst src (state.pc + 1)⟩
  | frameAddr dst off =>
    simp only [stepInstr] at hget' ⊢
    rw [step_frameAddr setting hget, step_frameAddr setting hget']
    refine ⟨rfl, fun next hnext => ?_⟩
    cases hnext
    refine .inr ⟨rfl, ?_⟩
    have hk := (hold.kill dst (BitVec.ofNat width (setting.dataAddr + off))).nextPc (state.pc + 1)
      state.cost
    refine { root := ?_, addrs := ?_, bound := hk.bound, cells := hk.cells }
    · intro r hr
      simp only at hr
      split at hr
      · rename_i hcond
        simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hcond
        cases hr; simp [setVal, hcond.1]
      · exact hk.root r hr
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · simp [setVal]
      · exact hk.addrs p hp'
  | bin dst op lhs rhs =>
    simp only [stepInstr] at hget' ⊢
    cases hsim : simplifyBin width fs op lhs rhs with
    | some src =>
      simp only [hsim] at hget' ⊢
      rw [step_bin setting hget, step_mov setting hget', simplifyBin_eval hold hsim]
      refine ⟨rfl, fun next hnext => ?_⟩
      cases hnext
      exact .inr ⟨rfl, stepMov_hold hold dst src (state.pc + 1)⟩
    | none =>
      simp only [hsim] at hget' ⊢
      rw [step_bin setting hget, step_bin setting hget']
      refine ⟨rfl, fun next hnext => ?_⟩
      cases hnext
      refine .inr ⟨rfl, ?_⟩
      let val := op.eval (Operand.eval state.vals lhs) (Operand.eval state.vals rhs)
      have hk := (hold.kill dst val).nextPc (state.pc + 1) state.cost
      have haddr : ∀ off, addAddr fs op lhs rhs = some off →
          val = BitVec.ofNat width (setting.dataAddr + off) := by
        intro off ha
        cases op <;> try cases ha
        rcases lhs with ls | lv <;> rcases rhs with rs | rv
        · cases ha
        · simp only [addAddr, Option.map_eq_some_iff] at ha
          obtain ⟨baseOff, hlook, rfl⟩ := ha
          simp only [val, BinOp.eval, Operand.eval, hold.addrs _ (lookupSlot_mem hlook),
            ← BitVec.ofNat_add, Nat.add_assoc]
        · simp only [addAddr, Option.map_eq_some_iff] at ha
          obtain ⟨baseOff, hlook, rfl⟩ := ha
          simp only [val, BinOp.eval, Operand.eval, hold.addrs _ (lookupSlot_mem hlook)]
          rw [BitVec.add_comm, ← BitVec.ofNat_add, Nat.add_assoc]
        · cases ha
      refine { root := ?_, addrs := ?_, bound := ?_, cells := hk.cells }
      · intro r hr
        dsimp only at hr
        cases h0 : addAddr fs op lhs rhs with
        | none => simp only [h0] at hr; exact hk.root r hr
        | some off =>
          simp only [h0] at hr
          cases off with
          | succ _ => exact hk.root r hr
          | zero =>
            cases hroot : (fs.kill dst).root? with
            | some r' =>
              simp only [hroot, Option.or, Option.some.injEq] at hr
              subst hr; exact hk.root r' hroot
            | none =>
              simp only [hroot, Option.or, Option.some.injEq] at hr
              subst hr; simp only [setVal, ↓reduceIte]; simpa using haddr 0 h0
      · intro p hp
        dsimp only at hp
        cases hoff : addAddr fs op lhs rhs with
        | none => simp only [hoff] at hp; exact hk.addrs p hp
        | some off =>
          simp only [hoff] at hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · simp only [setVal, ↓reduceIte]; exact haddr off hoff
          · exact hk.addrs p hp'
      · intro p hp
        dsimp only at hp
        cases hb : binBound width fs op lhs rhs with
        | none => simp only [hb] at hp; exact hk.bound p hp
        | some b =>
          simp only [hb] at hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · simp only [setVal, ↓reduceIte]; exact binBound_lt hold hb
          · exact hk.bound p hp'
  | load dst w addr offset =>
    simp only [stepInstr] at hget' ⊢
    cases hres : resolveAddr fs addr offset with
    | none =>
      simp only [hres] at hget' ⊢
      rw [step_load setting hget, step_load setting hget']
      refine ⟨rfl, fun next hnext => ?_⟩
      simp only [Option.map_eq_some_iff] at hnext
      obtain ⟨value, hload, hnext'⟩ := hnext
      simp only [Lin.State.next, Config.running.injEq] at hnext'
      subst hnext'
      refine .inr ⟨rfl, ?_⟩
      have hk := (hold.kill dst value).nextPc (state.pc + 1) state.cost
      refine { root := hk.root, addrs := hk.addrs, bound := ?_, cells := hk.cells }
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · simp only [setVal, ↓reduceIte]; exact loadWord_toNat_lt hload
      · exact hk.bound p hp'
    | some totalOff =>
      simp only [hres] at hget' ⊢
      cases hcell : lookupCell fs.cells (totalOff, w) with
      | some valOp =>
        simp only [hcell] at hget' ⊢
        have hread : loadWord width state.mem w.bytes (effectiveAddr (Operand.eval state.vals addr) offset) =
            some (Operand.eval state.vals valOp) := by
          rw [resolveAddr_eq hold hres]
          exact hold.cells _ (lookupCell_mem hcell)
        rw [step_load setting hget, step_mov setting hget', hread]
        refine ⟨rfl, fun next hnext => ?_⟩
        simp only [Option.map_some, Option.some.injEq, Lin.State.next, Config.running.injEq] at hnext
        subst hnext
        exact .inr ⟨rfl, stepMov_hold hold dst valOp (state.pc + 1)⟩
      | none =>
        simp only [hcell] at hget' ⊢
        have hstep : step setting (rewriteCode width code) state = step setting code state := by
          cases hroot : fs.root? with
          | none => simp only [hroot] at hget'; rw [step_load setting hget, step_load setting hget']
          | some r =>
            simp only [hroot] at hget'
            rw [step_load setting hget, step_load setting hget']
            have hr := hold.root r hroot
            have haddr : effectiveAddr (Operand.eval state.vals (.loc r)) totalOff =
                effectiveAddr (Operand.eval state.vals addr) offset := by
              rw [resolveAddr_eq hold hres]
              simp only [Operand.eval, hr, effectiveAddr, ← BitVec.ofNat_add]
            rw [haddr]
        refine ⟨hstep, fun next hnext => ?_⟩
        rw [step_load setting hget] at hnext
        simp only [Option.map_eq_some_iff] at hnext
        obtain ⟨value, hload, hnext'⟩ := hnext
        simp only [Lin.State.next, Config.running.injEq] at hnext'
        subst hnext'
        refine .inr ⟨rfl, ?_⟩
        have hk := (hold.kill dst value).nextPc (state.pc + 1) state.cost
        refine { root := hk.root, addrs := hk.addrs, bound := ?_, cells := ?_ }
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · simp only [setVal, ↓reduceIte]; exact loadWord_toNat_lt hload
          · exact hk.bound p hp'
        · intro c hc
          rcases List.mem_cons.mp hc with rfl | hc'
          · rw [← resolveAddr_eq hold hres]
            simpa [Operand.eval, setVal] using hload
          · exact hk.cells c hc'
  | store w addr offset src =>
    simp only [stepInstr] at hget' ⊢
    cases hres : resolveAddr fs addr offset with
    | none =>
      simp only [hres] at hget' ⊢
      rw [step_store setting hget, step_store setting hget']
      refine ⟨rfl, fun next hnext => ?_⟩
      simp only [Option.map_eq_some_iff] at hnext
      obtain ⟨mem', _, hnext'⟩ := hnext
      cases hnext'
      exact .inr ⟨rfl, FrameHold.mk hold.root hold.addrs hold.bound fun _ h => by cases h⟩
    | some totalOff =>
      simp only [hres] at hget' ⊢
      have hstep : step setting (rewriteCode width code) state = step setting code state := by
        cases hroot : fs.root? with
        | none => simp only [hroot] at hget'; rw [step_store setting hget, step_store setting hget']
        | some r =>
          simp only [hroot] at hget'
          rw [step_store setting hget, step_store setting hget']
          have hr := hold.root r hroot
          have haddr : effectiveAddr (Operand.eval state.vals (.loc r)) totalOff =
              effectiveAddr (Operand.eval state.vals addr) offset := by
            rw [resolveAddr_eq hold hres]
            simp only [Operand.eval, hr, effectiveAddr, ← BitVec.ofNat_add]
          rw [haddr]
      refine ⟨hstep, fun next hnext => ?_⟩
      rw [step_store setting hget] at hnext
      simp only [Option.map_eq_some_iff] at hnext
      obtain ⟨mem', hstore, hnext'⟩ := hnext
      cases hnext'
      rw [resolveAddr_eq hold hres] at hstore
      simp only [storeWord] at hstore
      split at hstore
      · rename_i hwrit
        cases hstore
        refine .inr ⟨rfl, ?_⟩
        refine { root := hold.root, addrs := hold.addrs, bound := hold.bound, cells := ?_ }
        intro c hc
        let cells1 := if totalOff + w.bytes < 2 ^ width then
          fs.cells.filter fun (k, _) => disjointRanges width k.1 k.2 totalOff w else []
        have from_cells1 : c ∈ cells1 →
            loadWord width (state.mem.writeNat (BitVec.ofNat width (setting.dataAddr + totalOff)).toNat
              w.bytes (Operand.eval state.vals src).toNat) c.1.2.bytes
              (BitVec.ofNat width (setting.dataAddr + c.1.1)).toNat =
              some (Operand.eval state.vals c.2) := by
          intro hc1
          simp only [cells1] at hc1
          split at hc1
          · obtain ⟨hcold, hdisj⟩ := List.mem_filter.mp hc1
            have hprev := hold.cells c hcold
            have hreg : (state.mem.writeNat (BitVec.ofNat width (setting.dataAddr + totalOff)).toNat
              w.bytes (Operand.eval state.vals src).toNat).regions = state.mem.regions := rfl
            have hbytes : ∀ i, i < c.1.2.bytes →
                (state.mem.writeNat (BitVec.ofNat width (setting.dataAddr + totalOff)).toNat
                  w.bytes (Operand.eval state.vals src).toNat).bytes
                  ((BitVec.ofNat width (setting.dataAddr + c.1.1)).toNat + i) =
                state.mem.bytes ((BitVec.ofNat width (setting.dataAddr + c.1.1)).toNat + i) := by
              intro i hi
              apply mem_writeNat_bytes_apart
              have hne : ∀ j, j < w.bytes →
                  (BitVec.ofNat width (setting.dataAddr + c.1.1)).toNat + i ≠
                    (BitVec.ofNat width (setting.dataAddr + totalOff)).toNat + j :=
                fun j hj => disjoint_bytes_ne hdisj hi hj
              by_cases hlt : (BitVec.ofNat width (setting.dataAddr + c.1.1)).toNat + i <
                  (BitVec.ofNat width (setting.dataAddr + totalOff)).toNat
              · exact .inl hlt
              · right
                by_cases hge : (BitVec.ofNat width (setting.dataAddr + totalOff)).toNat + w.bytes ≤
                    (BitVec.ofNat width (setting.dataAddr + c.1.1)).toNat + i
                · exact hge
                · exact False.elim (hne ((BitVec.ofNat width (setting.dataAddr + c.1.1)).toNat + i -
                    (BitVec.ofNat width (setting.dataAddr + totalOff)).toNat) (by omega) (by omega))
            rw [← hprev]
            dsimp only [loadWord]
            rw [(mem_access_of_regions hreg _ _).1, mem_readNat_congr hbytes]
          · cases hc1
        cases hst : storableOperand width fs w src with
        | none => simp only [hst] at hc; simpa using from_cells1 hc
        | some valOp =>
          simp only [hst] at hc
          rcases List.mem_cons.mp hc with rfl | hc1
          · simpa using loadWord_storable hold.bound hwrit hst
          · simpa using from_cells1 hc1
      · cases hstore
  | loadIdx dst w b idx sc off =>
    simp only [stepInstr] at hget' ⊢
    rw [step_loadIdx setting hget, step_loadIdx setting hget']
    refine ⟨rfl, fun next hnext => ?_⟩
    simp only [Option.map_eq_some_iff] at hnext
    obtain ⟨value, hload, hnext'⟩ := hnext
    simp only [Lin.State.next, Config.running.injEq] at hnext'
    subst hnext'
    refine .inr ⟨rfl, ?_⟩
    have hk := (hold.kill dst value).nextPc (state.pc + 1) state.cost
    refine { root := hk.root, addrs := hk.addrs, bound := ?_, cells := hk.cells }
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · simp only [setVal, ↓reduceIte]; exact loadWord_toNat_lt hload
    · exact hk.bound p hp'
  | storeIdx w b idx sc off src =>
    simp only [stepInstr] at hget' ⊢
    rw [step_storeIdx setting hget, step_storeIdx setting hget']
    refine ⟨rfl, fun next hnext => ?_⟩
    simp only [Option.map_eq_some_iff] at hnext
    obtain ⟨mem', _, hnext'⟩ := hnext
    cases hnext'
    exact .inr ⟨rfl, FrameHold.mk hold.root hold.addrs hold.bound fun _ h => by cases h⟩
  | call sym args dsts cCall =>
    simp only [stepInstr] at hget' ⊢
    rw [step_call setting hget, step_call setting hget']
    refine ⟨rfl, fun next hnext => ?_⟩
    exact .inr ⟨by
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hnext
      obtain ⟨_, _, _, _, hnext⟩ := hnext
      cases hnext; rfl, FrameHold.empty setting _⟩
  | syscall args dst =>
    simp only [stepInstr] at hget' ⊢
    rw [step_syscall setting hget, step_syscall setting hget']
    refine ⟨rfl, fun next hnext => ?_⟩
    exact .inr ⟨by
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hnext
      obtain ⟨_, _, _, _, hnext⟩ := hnext
      cases hnext; rfl, FrameHold.empty setting _⟩
  | jmp l =>
    simp only [stepInstr] at hget' ⊢
    rw [step_jmp setting hget, step_jmp setting hget']
    refine ⟨by simp only [Lin.State.jump, hlabels l], fun next hnext => .inl ⟨l, ?_⟩⟩
    simp only [Lin.State.jump, Option.map_eq_some_iff] at hnext
    obtain ⟨target, found, hcfg⟩ := hnext
    cases hcfg
    exact findLabel_get found
  | jnz cond l =>
    simp only [stepInstr] at hget' ⊢
    rw [step_jnz setting hget, step_jnz setting hget']
    refine ⟨by simp only [Lin.State.jump, hlabels l], fun next hnext => ?_⟩
    split at hnext
    · refine .inl ⟨l, ?_⟩
      simp only [Lin.State.jump, Option.map_eq_some_iff] at hnext
      obtain ⟨target, found, hcfg⟩ := hnext
      cases hcfg
      exact findLabel_get found
    · cases hnext; exact .inr ⟨rfl, FrameHold.empty setting _⟩
  | jcmp cmp lhs rhs l =>
    simp only [stepInstr] at hget' ⊢
    rw [step_jcmp setting hget, step_jcmp setting hget']
    refine ⟨by simp only [Lin.State.jump, hlabels l], fun next hnext => ?_⟩
    split at hnext
    · refine .inl ⟨l, ?_⟩
      simp only [Lin.State.jump, Option.map_eq_some_iff] at hnext
      obtain ⟨target, found, hcfg⟩ := hnext
      cases hcfg
      exact findLabel_get found
    · cases hnext; exact .inr ⟨rfl, FrameHold.empty setting _⟩
  | ret vals =>
    simp only [stepInstr] at hget' ⊢
    rw [step_ret setting hget, step_ret setting hget']
    exact ⟨rfl, fun _ h => by cases h⟩

/-- The active `FrameState` before `pc`, resetting to empty at any label. -/
def activeState (width : Nat) (code : List (Instr Nat)) (pc : Nat) : FrameState :=
  match code[pc]? with
  | some (.label _) => {}
  | _ => stateAt width {} code pc

theorem runSteps_rewriteCode {width : Nat} (setting : Setting Nat width)
    (code : List (Instr Nat)) :
    ∀ (steps : Nat) (state : State Nat width) (cfg : Config Nat width),
      FrameHold width setting state (activeState width code state.pc) →
      runSteps setting code steps (.running state) = some cfg →
      runSteps setting (rewriteCode width code) steps (.running state) = some cfg
  | 0, _, _, _, hrun => hrun
  | steps + 1, state, cfg, hold, hrun => by
    simp only [runSteps] at hrun ⊢
    cases hget : code[state.pc]? with
    | none => simp [step, hget] at hrun
    | some instr =>
      have hget' := rewriteFrom_get width {} code state.pc instr hget
      change (rewriteCode width code)[state.pc]? = _ at hget'
      have hstepnext :
          step setting (rewriteCode width code) state = step setting code state ∧
            ∀ next, step setting code state = some (.running next) →
              FrameHold width setting next (activeState width code next.pc) := by
        cases instr with
        | label l =>
          have hget'' : (rewriteCode width code)[state.pc]? = some (stepInstr width {} (.label l)).1 := hget'
          obtain ⟨hs, hn⟩ := step_stepInstr setting code state {} (FrameHold.empty setting state) hget hget''
          refine ⟨hs, fun next hst => ?_⟩
          rcases hn next hst with ⟨l', hl'⟩ | ⟨hpc, _⟩
          · simp [activeState, hl']; exact FrameHold.empty setting next
          · simp only [activeState]
            cases code[next.pc]? with
            | none => rw [hpc, stateAt_succ width {} code state.pc (.label l) hget]; exact FrameHold.empty setting next
            | some ni => cases ni <;> first | exact FrameHold.empty setting next |
                (rw [hpc, stateAt_succ width {} code state.pc (.label l) hget]; exact FrameHold.empty setting next)
        | _ =>
          have hfs : FrameHold width setting state (stateAt width {} code state.pc) := by
            simp only [activeState, hget] at hold; exact hold
          obtain ⟨hs, hn⟩ := step_stepInstr setting code state (stateAt width {} code state.pc) hfs hget hget'
          refine ⟨hs, fun next hst => ?_⟩
          rcases hn next hst with ⟨l', hl'⟩ | ⟨hpc, hhold⟩
          · simp [activeState, hl']; exact FrameHold.empty setting next
          · have hhold' : FrameHold width setting next (stateAt width {} code next.pc) := by
              rw [hpc, stateAt_succ width {} code state.pc _ hget]; exact hhold
            simp only [activeState]
            cases code[next.pc]? with
            | none => exact hhold'
            | some ni => cases ni <;> first | exact FrameHold.empty setting next | exact hhold'
      rw [hstepnext.1]
      cases hst : step setting code state with
      | none => simp [hst] at hrun
      | some cfg1 =>
        cases cfg1 with
        | returned res => simpa [hst] using hrun
        | running next =>
          simp only [hst] at hrun ⊢
          exact runSteps_rewriteCode setting code steps next cfg (hstepnext.2 next hst) hrun

/-- **Frame memory forwarding and address normalization preserves function behavior.** -/
theorem rewriteCode_keeps (width : Nat) (fn : Fn Nat) :
    Opt.Keeps width fn (Opt.withCode fn (rewriteCode width fn.code)) := by
  intro setting call out ⟨⟨steps, hrun⟩, hres⟩
  refine ⟨⟨steps, ?_⟩, hres⟩
  simp only [Fn.run, Fn.entry] at hrun ⊢
  cases hentry : enterFrame call.mem setting.dataAddr fn.dataBytes <;>
    simp only [hentry, Option.bind_none, Option.bind_some, reduceCtorEq] at hrun ⊢
  cases hvals : setVals (setting.junk 0) fn.params call.args <;>
    simp only [hvals, Option.map_none, Option.map_some, Option.bind_none, Option.bind_some,
      reduceCtorEq] at hrun ⊢
  obtain ⟨cfg, hcfg, hleave⟩ := Option.map_eq_some_iff.mp hrun
  refine Option.map_eq_some_iff.mpr ⟨cfg, ?_, hleave⟩
  apply runSteps_rewriteCode setting fn.code steps _ cfg _ hcfg
  have hinit : activeState width fn.code 0 = {} := by
    simp only [activeState]
    cases fn.code with
    | nil => rfl
    | cons ins _ => cases ins <;> rfl
  rw [hinit]
  exact FrameHold.empty setting _

/-- The verified frame memory pass. -/
def pass (width : Nat) : Opt.Pass width where
  name := "frame mem"
  run := fun fn => rewriteCode width fn.code
  trust := .proved fun fn => rewriteCode_keeps width fn

end Millipede.Backend.FrameMem
