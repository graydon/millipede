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

namespace Millipede.Backend.FrameMem

open Millipede.Lin
open Millipede.Flat (BinOp Width)

/-! ## Analysis state and rewriting -/

/-- The straight-line knowledge tracked before an instruction:
- `addrs`: `(slot, offset)` pairs where `slot` holds `dataAddr + offset`
- `bound`: `(slot, bytes)` pairs where `slot.toNat < 2 ^ (8 * bytes)`
- `cells`: `((offset, w), op)` pairs where loading `w` at `dataAddr + offset` yields `op`
- `ptrOffs`: `(slot, base, offset)` triples where `slot` holds `base + offset` -/
public structure FrameState where
  /-- slots holding known offsets from `dataAddr` -/
  addrs : List (Nat × Nat) := []
  /-- slots bounded strictly below `2 ^ (8 * bytes)` -/
  bound : List (Nat × Nat) := []
  /-- cached frame cells `(offset, width) ↦ operand` -/
  cells : List ((Nat × Width) × Operand Nat) := []
  /-- slots holding known constant offsets from another base slot -/
  ptrOffs : List (Nat × Nat × Nat) := []
  deriving Repr, Inhabited

/-- Maximum constant displacement when rebasing a non-frame pointer access, fitting in a single
instruction displacement on all targets. -/
@[expose]
public def rebaseLimit : Nat :=
  2048

/-- Maximum number of tracked base-pointer offsets per block. -/
@[expose]
public def ptrOffLimit : Nat :=
  32

/-- Look up the value for key `k` in an association list. -/
@[expose]
public def lookupSlot {α : Type} (m : List (Nat × α)) (k : Nat) : Option α :=
  (m.find? (·.1 == k)).map (·.2)

/-- Look up a cached cell `(off, w)` in `cells`. -/
@[expose]
public def lookupCell (m : List ((Nat × Width) × Operand Nat)) (k : Nat × Width) :
    Option (Operand Nat) :=
  (m.find? (·.1 == k)).map (·.2)

/-- Drop every fact mentioning slot `dst` as a holder, base pointer, or stored value. -/
@[expose]
public def FrameState.kill (fs : FrameState) (dst : Nat) : FrameState :=
  { addrs := fs.addrs.filter (·.1 != dst)
    bound := fs.bound.filter (·.1 != dst)
    cells := fs.cells.filter fun (_, op) => op != .loc dst
    ptrOffs := fs.ptrOffs.filter fun p => p.1 != dst && p.2.1 != dst }

/-- Minimum byte count that a constant `v` fits in, up to `width` bits. -/
@[expose]
public def immBoundBytes (width v : Nat) : Nat :=
  let v' := v % 2 ^ width
  if v' < 2 ^ 8 ∧ 8 ≤ width then 1
  else
    if v' < 2 ^ 16 ∧ 16 ≤ width then 2 else if v' < 2 ^ 32 ∧ 32 ≤ width then 4 else (width + 7) / 8

/-- Byte-width bound known for an operand, if any. -/
@[expose]
public def operandBound (width : Nat) (fs : FrameState) : Operand Nat → Option Nat
  | .imm v => some (immBoundBytes width v)
  | .loc s => lookupSlot fs.bound s

/-- Whether `mask` is an all-ones mask `2 ^ (8 * maskBytes) - 1` fitting `width` and covering `b`
bytes. -/
@[expose]
public def maskCoversBound (width b mask : Nat) : Bool :=
  (mask == 255 && b ≤ 1 && 8 ≤ width) || (mask == 65535 && b ≤ 2 && 16 ≤ width) ||
    (mask == 4294967295 && b ≤ 4 && 32 ≤ width)

/-- Operand returned when a `bin` instruction reduces directly to a `mov`. -/
@[expose]
public def simplifyBin (width : Nat) (fs : FrameState) (op : BinOp) (lhs rhs : Operand Nat) :
    Option (Operand Nat) :=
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
@[expose]
public def binBound (width : Nat) (fs : FrameState) (op : BinOp) (lhs rhs : Operand Nat) :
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
  | .eq | .ne | .ult | .ule | .slt | .sle => if 8 ≤ width then some 1 else none
  | _ => none

/-- Whether two byte intervals `[off1, off1 + wA.bytes)` and `[off2, off2 + wB.bytes)` are
disjoint and fit below `2 ^ width` without wraparound aliasing. -/
@[expose]
public def disjointRanges (width off1 : Nat) (wA : Width) (off2 : Nat) (wB : Width) : Bool :=
  off1 + wA.bytes < 2 ^ width && off2 + wB.bytes < 2 ^ width &&
    (off1 + wA.bytes ≤ off2 || off2 + wB.bytes ≤ off1)

/-- Normalized operand safe to cache when writing `src` into width `w` at `width` bits. -/
@[expose]
public def storableOperand (width : Nat) (fs : FrameState) (w : Width) :
    Operand Nat → Option (Operand Nat)
  | .imm v => if 8 * w.bytes ≤ width then some (.imm (v % 2 ^ (8 * w.bytes))) else some (.imm v)
  | .loc s =>
    let fits : Bool :=
      decide (width ≤ 8 * w.bytes) ||
        match lookupSlot fs.bound s with
        | some b => decide (b ≤ w.bytes)
        | none => false
    if fits then some (.loc s) else none

/-- Resolve `addr + offset` to a known frame offset when `addr` holds a tracked frame offset. -/
@[expose]
public def resolveAddr (fs : FrameState) (addr : Operand Nat) (offset : Nat) : Option Nat :=
  match addr with
  | .loc s => (lookupSlot fs.addrs s).map (· + offset)
  | .imm _ => none

/-- Rebase a non-frame access `addr + offset` onto an earlier base slot when `addr` holds
`base + off` and `off + offset < rebaseLimit`. -/
@[expose]
public def rebasePtr (fs : FrameState) (addr : Operand Nat) (offset : Nat) :
    Option (Operand Nat × Nat) :=
  match addr with
  | .loc s =>
    match lookupSlot fs.ptrOffs s with
    | some (base, off) =>
      if off + offset < rebaseLimit then some (.loc base, off + offset) else none
    | none => none
  | .imm _ => none

/-- Base-pointer offset `(base, off + k)` when `dst` is set to `s + k`. -/
@[expose]
public def shiftPtrOff (fs : FrameState) (dst s k : Nat) : Option (Nat × Nat) :=
  match lookupSlot fs.ptrOffs s with
  | some (base, off) => if base != dst then some (base, off + k) else none
  | none => if s != dst then some (s, k) else none

/-- Base-pointer offset established by `mov dst src`. -/
@[expose]
public def movPtrOff (fs : FrameState) (dst : Nat) : Operand Nat → Option (Nat × Nat)
  | .loc s => shiftPtrOff fs dst s 0
  | .imm _ => none

/-- Base-pointer offset established by `bin dst .add lhs rhs` when one side is an immediate. -/
@[expose]
public def addPtrOff (fs : FrameState) (dst : Nat) (op : BinOp) (lhs rhs : Operand Nat) :
    Option (Nat × Nat) :=
  match op, lhs, rhs with
  | .add, .loc s, .imm k | .add, .imm k, .loc s => shiftPtrOff fs dst s k
  | _, _, _ => none

/-- Rebase a frame access at `totalOff` onto the earliest live frame pointer that fits. -/
@[expose]
public def rebaseFrame (fs : FrameState) (totalOff : Nat) : Option (Nat × Nat) :=
  match
    fs.addrs.reverse.find? fun (_, baseOff) =>
      baseOff ≤ totalOff && (baseOff == 0 || totalOff - baseOff < rebaseLimit) with
  | some (r, baseOff) => some (r, totalOff - baseOff)
  | none => none

/-- Kill `dst` and record any new frame offset, byte bound, and base-pointer offset for `dst`. -/
@[expose]
public def FrameState.setReg (fs : FrameState) (dst : Nat) (addr? bound? : Option Nat)
    (ptr? : Option (Nat × Nat)) : FrameState :=
  let fs1 := fs.kill dst
  { addrs :=
      match addr? with
      | some off => (dst, off) :: fs1.addrs
      | none => fs1.addrs
    bound :=
      match bound? with
      | some b => (dst, b) :: fs1.bound
      | none => fs1.bound
    cells := fs1.cells
    ptrOffs :=
      match ptr? with
      | some (base, off) => ((dst, base, off) :: fs1.ptrOffs).take ptrOffLimit
      | none => fs1.ptrOffs }

/-- Update `fs` after a `mov dst src`. -/
@[expose]
public def stepMov (width : Nat) (fs : FrameState) (dst : Nat) (src : Operand Nat) : FrameState :=
  let addr? :=
    match src with
    | .loc s => lookupSlot fs.addrs s
    | .imm _ => none
  fs.setReg dst addr? (operandBound width fs src) (movPtrOff fs dst src)

/-- Resolve `lhs + rhs` when one operand is a tracked frame offset and the other is an
immediate. -/
@[expose]
public def addAddr (fs : FrameState) (op : BinOp) (lhs rhs : Operand Nat) : Option Nat :=
  match op, lhs, rhs with
  | .add, .loc s, .imm k | .add, .imm k, .loc s => (lookupSlot fs.addrs s).map (· + k)
  | _, _, _ => none

/-- Rewrite one instruction under `fs` and produce the updated `FrameState`. -/
@[expose]
public def stepInstr (width : Nat) (fs : FrameState) (instr : Instr Nat) : Instr Nat × FrameState :=
  match instr with
  | .tick _ => (instr, fs)
  | .frameAddr dst off =>
    match fs.addrs.find? (·.2 == off) with
    | some (s, _) => (.mov dst (.loc s), stepMov width fs dst (.loc s))
    | none => (instr, fs.setReg dst (some off) none none)
  | .mov dst src => (instr, stepMov width fs dst src)
  | .bin dst op lhs rhs =>
    match simplifyBin width fs op lhs rhs with
    | some src => (.mov dst src, stepMov width fs dst src)
    | none =>
      (instr,
        fs.setReg dst (addAddr fs op lhs rhs) (binBound width fs op lhs rhs)
          (addPtrOff fs dst op lhs rhs))
  | .load dst w addr offset =>
    match resolveAddr fs addr offset with
    | some totalOff =>
      match lookupCell fs.cells (totalOff, w) with
      | some valOp => (.mov dst valOp, stepMov width fs dst valOp)
      | none =>
        let instr' :=
          match rebaseFrame fs totalOff with
          | some (r, disp) => .load dst w (.loc r) disp
          | none => instr
        let fs2 := fs.setReg dst none (some w.bytes) none
        (instr', { fs2 with cells := ((totalOff, w), .loc dst) :: fs2.cells })
    | none =>
      let instr' :=
        match rebasePtr fs addr offset with
        | some (baseOp, totalOff) => .load dst w baseOp totalOff
        | none => instr
      (instr', fs.setReg dst none (some w.bytes) none)
  | .store w addr offset src =>
    match resolveAddr fs addr offset with
    | some totalOff =>
      let instr' :=
        match rebaseFrame fs totalOff with
        | some (r, disp) => .store w (.loc r) disp src
        | none => instr
      let cells1 :=
        if totalOff + w.bytes < 2 ^ width then
          fs.cells.filter fun (k, _) => disjointRanges width k.1 k.2 totalOff w
        else []
      let cells2 :=
        match storableOperand width fs w src with
        | some valOp => ((totalOff, w), valOp) :: cells1
        | none => cells1
      (instr', { fs with cells := cells2 })
    | none =>
      let instr' :=
        match rebasePtr fs addr offset with
        | some (baseOp, totalOff) => .store w baseOp totalOff src
        | none => instr
      (instr', { fs with cells := [] })
  | .loadIdx dst w _ _ _ _ => (instr, fs.setReg dst none (some w.bytes) none)
  | .storeIdx .. => (instr, { fs with cells := [] })
  | .label _ | .call .. | .syscall .. | .jmp _ | .jnz .. | .jcmp .. | .ret _ => (instr, {})

/-- Rewrite a function's code. -/
@[expose]
public def rewriteCode (width : Nat) (code : List (Instr Nat)) : List (Instr Nat) :=
  Opt.forwardRewrite (stepInstr width) {} code

/-! ## Structural facts -/

/-- `stepInstr` preserves `labelOf` on every instruction. -/
public theorem labelOf_stepInstr (width : Nat) (fs : FrameState) (instr : Instr Nat) :
    labelOf (stepInstr width fs instr).1 = labelOf instr := by
  cases instr <;> simp only [stepInstr] <;>
    repeat
      (first
        | rfl
        | split)

/-- `rewriteCode` preserves `findLabel` for every label. -/
private theorem findLabel_rewrite (width : Nat) (code : List (Instr Nat)) (l : Nat) :
    findLabel (rewriteCode width code) l = findLabel code l :=
  findLabel_congr (Opt.forwardRewrite_labels (stepInstr width) (labelOf_stepInstr width) {} code) l

/-! ## Arithmetic and memory lemmas -/

/-- `effectiveAddr` on `dataAddr + baseOff` plus `offset` equals `dataAddr + (baseOff + offset)`
modulo `2 ^ width`. -/
private theorem effectiveAddr_frame {width : Nat} (dataAddr baseOff offset : Nat) :
    effectiveAddr (BitVec.ofNat width (dataAddr + baseOff)) offset =
      (BitVec.ofNat width (dataAddr + (baseOff + offset))).toNat := by
  simp only [effectiveAddr, ← BitVec.ofNat_add, Nat.add_assoc]

/-- Two modulo-shifted small offsets collide only if the underlying offsets are equal when both fit
below `2 ^ width`. -/
private theorem disjoint_bytes_ne {width dataAddr off1 off2 i j : Nat} {wA wB : Width}
    (disj : disjointRanges width off1 wA off2 wB = true) (hi : i < wA.bytes) (hj : j < wB.bytes) :
    (BitVec.ofNat width (dataAddr + off1)).toNat + i ≠
      (BitVec.ofNat width (dataAddr + off2)).toNat + j := by
  simp only [disjointRanges, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at disj
  obtain ⟨⟨lt1, lt2⟩, apart⟩ := disj
  intro heq
  have hbv :
    BitVec.ofNat width (dataAddr + (off1 + i)) = BitVec.ofNat width (dataAddr + (off2 + j)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, ← Nat.add_assoc]
    rw [Nat.add_mod (dataAddr + off1) i, Nat.add_mod (dataAddr + off2) j,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ width), Nat.mod_eq_of_lt (by omega : j < 2 ^ width)]
    simp only [BitVec.toNat_ofNat] at heq
    rw [heq]
  rw [@BitVec.ofNat_add width dataAddr (off1 + i),
    @BitVec.ofNat_add width dataAddr (off2 + j)] at hbv
  have hsub : BitVec.ofNat width (off1 + i) = BitVec.ofNat width (off2 + j) := by
    simpa [BitVec.add_comm] using congrArg (· - BitVec.ofNat width dataAddr) hbv
  have ht := congrArg BitVec.toNat hsub
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off1 + i < 2 ^ width),
    Nat.mod_eq_of_lt (by omega : off2 + j < 2 ^ width)] at ht
  omega

/-- A key-value pair returned by an association list lookup belongs to the list. -/
private theorem lookupAssoc_mem {α β : Type} [BEq α] [LawfulBEq α] {m : List (α × β)} {pair : α × β}
    (h : (m.find? (·.1 == pair.1)).map (·.2) = some pair.2) : pair ∈ m := by
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨entry, hf, hv⟩ := h
  cases entry with
  | mk k' v' =>
    have hk : k' = pair.1 := by simpa using List.find?_some hf
    have hp : (k', v') = pair := Prod.ext hk hv
    rw [← hp]
    exact List.mem_of_find?_eq_some hf

/-- A pair returned by `lookupSlot` belongs to the slot association list. -/
private theorem lookupSlot_mem {α : Type} {m : List (Nat × α)} {k : Nat} {v : α}
    (h : lookupSlot m k = some v) : (k, v) ∈ m :=
  lookupAssoc_mem (pair := (k, v)) h

/-- A pair returned by `lookupCell` belongs to the cell association list. -/
private theorem lookupCell_mem {m : List ((Nat × Width) × Operand Nat)} {k : Nat × Width}
    {v : Operand Nat} (h : lookupCell m k = some v) : (k, v) ∈ m :=
  lookupAssoc_mem (pair := (k, v)) h

/-- Inputs for proving that a storable operand reads back identically after `writeNat`. This is
data. -/
private structure StoreReadCtx (width : Nat) where
  /-- memory before the store -/
  mem : Memory
  /-- target byte address of the store -/
  addr : Nat
  /-- store access width -/
  w : Width
  /-- current frame analysis state -/
  fs : FrameState
  /-- slot valuation -/
  vals : Nat → Word width
  /-- source operand being stored -/
  src : Operand Nat
  /-- cached operand produced by `storableOperand` -/
  valOp : Operand Nat

/-- `storableOperand` yields a value preserved by `storeWord` and `loadWord`. -/
private theorem loadWord_storable {width : Nat} (ctx : StoreReadCtx width)
    (bound : ∀ p ∈ ctx.fs.bound, (ctx.vals p.1).toNat < 2 ^ (8 * p.2))
    (writable : ctx.mem.writable ctx.addr ctx.w.bytes = true)
    (hst : storableOperand width ctx.fs ctx.w ctx.src = some ctx.valOp) :
    loadWord width (ctx.mem.writeNat ctx.addr ctx.w.bytes (Operand.eval ctx.vals ctx.src).toNat)
        ctx.w.bytes ctx.addr =
      some (Operand.eval ctx.vals ctx.valOp) := by
  rw [Memory.loadWord_writeNat writable]
  congr 1
  cases hsrc : ctx.src with
  | imm v =>
    rw [hsrc] at hst
    simp only [storableOperand, Operand.eval] at hst ⊢
    apply BitVec.eq_of_toNat_eq
    by_cases hle : 8 * ctx.w.bytes ≤ width <;>
      simp only [hle, ↓reduceIte, Option.some.injEq] at hst <;>
      rw [← hst] <;>
      simp only [BitVec.toNat_ofNat]
    · rw [Nat.mod_mod_of_dvd v (Nat.pow_dvd_pow 2 hle),
        Nat.mod_eq_of_lt
          (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
            (Nat.pow_le_pow_right (by omega) hle))]
    · have hlt : v % 2 ^ width < 2 ^ (8 * ctx.w.bytes) :=
        Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos width))
          (Nat.pow_le_pow_right (by omega) (by omega))
      rw [Nat.mod_eq_of_lt hlt, Nat.mod_mod]
  | loc s =>
    rw [hsrc] at hst
    simp only [storableOperand] at hst
    by_cases hfits :
      (decide (width ≤ 8 * ctx.w.bytes) ||
          match lookupSlot ctx.fs.bound s with
          | some b => decide (b ≤ ctx.w.bytes)
          | none => false) =
        true
    · simp only [hfits, ↓reduceIte, Option.some.injEq] at hst
      rw [← hst]
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hfits
      have hlt : (ctx.vals s).toNat < 2 ^ (8 * ctx.w.bytes) := by
        rcases hfits with hwidth | hb
        · exact Nat.lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by omega) hwidth)
        · cases hs : lookupSlot ctx.fs.bound s <;>
            simp only [hs, decide_eq_true_eq, Bool.false_eq_true] at hb
          exact
            Nat.lt_of_lt_of_le (bound _ (lookupSlot_mem hs))
              (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left 8 hb))
      simp [Operand.eval, Nat.mod_eq_of_lt hlt]
    · simp [hfits] at hst

/-! ## Simulation invariant and soundness -/

/-- The invariant that `FrameState` accurately describes `state`. This is proof-only evidence. -/
public structure FrameHold (width : Nat) (setting : Setting Nat width) (state : State Nat width)
    (fs : FrameState) : Prop where
  /-- each pair in `addrs` holds `dataAddr + off` -/
  addrs : ∀ p ∈ fs.addrs, state.vals p.1 = BitVec.ofNat width (setting.dataAddr + p.2)
  /-- each pair in `bound` fits below `2 ^ (8 * bytes)` -/
  bound : ∀ p ∈ fs.bound, (state.vals p.1).toNat < 2 ^ (8 * p.2)
  /-- each cell in `cells` reads back as its stored operand -/
  cells :
    ∀ c ∈ fs.cells,
      loadWord width state.mem c.1.2.bytes (BitVec.ofNat width (setting.dataAddr + c.1.1)).toNat =
        some (Operand.eval state.vals c.2)
  /-- each triple in `ptrOffs` holds `base + off` -/
  ptrOffs : ∀ p ∈ fs.ptrOffs, state.vals p.1 = state.vals p.2.1 + BitVec.ofNat width p.2.2

/-- A machine state paired with a valid `FrameState`. This is a mix: `setting`, `state`, and `fs`
are data, and `hold` is a proof of `FrameHold`. -/
private structure FrameCtx (width : Nat) where
  /-- execution setting -/
  setting : Setting Nat width
  /-- current machine state -/
  state : State Nat width
  /-- tracked frame knowledge -/
  fs : FrameState
  /-- `fs` accurately describes `state` -/
  hold : FrameHold width setting state fs

/-- The empty `FrameState` satisfies `FrameHold` at every machine state. -/
public theorem FrameHold.empty {width : Nat} (setting : Setting Nat width)
    (state : State Nat width) : FrameHold width setting state {} :=
  ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩

/-- Writing `dst` preserves `FrameHold` after killing all facts mentioning `dst`. -/
private theorem FrameCtx.kill {width : Nat} (ctx : FrameCtx width) (dst : Nat) (val : Word width) :
    FrameHold width ctx.setting { ctx.state with vals := setVal ctx.state.vals dst val }
      (ctx.fs.kill dst) :=
  { addrs := fun p hp => by
      simp only [FrameState.kill, List.mem_filter, bne_iff_ne, ne_eq] at hp
      simp [setVal, hp.2, ctx.hold.addrs p hp.1]
    bound := fun p hp => by
      simp only [FrameState.kill, List.mem_filter, bne_iff_ne, ne_eq] at hp
      simp [setVal, hp.2, ctx.hold.bound p hp.1]
    cells := fun c hc => by
      simp only [FrameState.kill, List.mem_filter, bne_iff_ne, ne_eq] at hc
      rw [ctx.hold.cells c hc.1]
      congr 1
      cases hc2 : c.2 with
      | imm _ => rfl
      | loc s => simp [Operand.eval, setVal, show s ≠ dst from fun h => hc.2 (by simp [hc2, h])]
    ptrOffs := fun p hp => by
      simp only [FrameState.kill, List.mem_filter, Bool.and_eq_true, bne_iff_ne] at hp
      simp [setVal, hp.2.1, hp.2.2, ctx.hold.ptrOffs p hp.1] }

/-- Advancing `pc` and `cost` without touching `vals` or `mem` preserves `FrameHold`. -/
private theorem FrameHold.nextPc {width : Nat} {setting : Setting Nat width}
    {state : State Nat width} {fs : FrameState} (hold : FrameHold width setting state fs)
    (pc' cost' : Nat) :
    FrameHold width setting
      { state with
        pc := pc', cost := cost' }
      fs :=
  ⟨hold.addrs, hold.bound, hold.cells, hold.ptrOffs⟩

/-- Any byte bound returned by `operandBound` strictly bounds the evaluated operand. -/
private theorem FrameCtx.operandBound_lt {width : Nat} (ctx : FrameCtx width) {op : Operand Nat}
    {b : Nat} (hb : operandBound width ctx.fs op = some b) :
    (Operand.eval ctx.state.vals op).toNat < 2 ^ (8 * b) := by
  cases op with
  | loc _ => exact ctx.hold.bound _ (lookupSlot_mem hb)
  | imm v =>
    simp only [operandBound, immBoundBytes] at hb
    simp only [Operand.eval, BitVec.toNat_ofNat]
    split at hb
    · rename_i h1
      cases hb
      exact h1.1
    split at hb
    · rename_i h2
      cases hb
      exact h2.1
    split at hb
    · rename_i h3
      cases hb
      exact h3.1
    cases hb
    exact
      Nat.lt_of_lt_of_le (Nat.mod_lt v (Nat.two_pow_pos width))
        (Nat.pow_le_pow_right (by omega) (by omega))

/-- Masking a value strictly below `2 ^ (8 * b)` by a covering all-ones mask is the identity. -/
private theorem maskCoversBound_eq {width b mask : Nat} (hm : maskCoversBound width b mask = true)
    {x : Word width} (hx : x.toNat < 2 ^ (8 * b)) : x &&& BitVec.ofNat width mask = x := by
  have mk : ∀ k, mask = 2 ^ k - 1 → b * 8 ≤ k → k ≤ width → x &&& BitVec.ofNat width mask = x := by
    intro k hm' hbk hkw
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat, hm']
    have hlt : x.toNat < 2 ^ k := Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega))
    have hmod : (2 ^ k - 1) % 2 ^ width = 2 ^ k - 1 :=
      Nat.mod_eq_of_lt
        (Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos k) (by omega))
          (Nat.pow_le_pow_right (by omega) hkw))
    rw [hmod, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt]
  simp only [maskCoversBound, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hm
  rcases hm with (⟨⟨rfl, _⟩, _⟩ | ⟨⟨rfl, _⟩, _⟩) | ⟨⟨rfl, _⟩, _⟩
  · exact mk 8 rfl (by omega) (by omega)
  · exact mk 16 rfl (by omega) (by omega)
  · exact mk 32 rfl (by omega) (by omega)

/-- When `simplifyBin` simplifies a binary operation to `src`, evaluating `src` gives the same
word under `FrameCtx`. -/
private theorem FrameCtx.simplifyBin_eval {width : Nat} (ctx : FrameCtx width) {op : BinOp}
    {lhs rhs src : Operand Nat} (hsim : simplifyBin width ctx.fs op lhs rhs = some src) :
    op.eval (Operand.eval ctx.state.vals lhs) (Operand.eval ctx.state.vals rhs) =
      Operand.eval ctx.state.vals src := by
  have hband :
    ∀ {s m},
      (match lookupSlot ctx.fs.bound s with
          | some b => if maskCoversBound width b m then some (Operand.loc s) else none
          | none => none) =
          some src →
        Operand.eval ctx.state.vals (.loc s) &&& Operand.eval ctx.state.vals (.imm m) =
          Operand.eval ctx.state.vals src := by
    intro s m hm
    cases hl : lookupSlot ctx.fs.bound s with
    | none => simp [hl] at hm
    | some b =>
      simp only [hl] at hm
      split at hm <;> cases hm
      exact maskCoversBound_eq ‹_› (ctx.hold.bound _ (lookupSlot_mem hl))
  dsimp only [simplifyBin] at hsim
  split at hsim
  all_goals try (cases hsim <;> simp [BinOp.eval, Operand.eval] <;> done)
  · exact hband hsim
  · rw [BinOp.eval, BitVec.and_comm]
    exact hband hsim

/-- Shifting right by at least `width - 32` bits leaves a result that fits in 4 bytes. -/
private theorem shr_bound_4 {width k : Nat} (x : Word width) (hklt : k < width)
    (hkge : width - 32 ≤ k) : (BinOp.shr.eval x (BitVec.ofNat width k)).toNat < 2 ^ (8 * 4) := by
  have hkmod : (k % 2 ^ width) % width = k := by
    rw [Nat.mod_eq_of_lt (Nat.lt_trans hklt Nat.lt_two_pow_self), Nat.mod_eq_of_lt hklt]
  simp only [BinOp.eval, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, hkmod,
    Nat.shiftRight_eq_div_pow]
  have hdiv : x.toNat / 2 ^ k < 2 ^ (width - k) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k), ← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    exact x.isLt
  exact Nat.lt_of_lt_of_le hdiv (Nat.pow_le_pow_right (by omega) (by omega))

/-- Any byte bound returned by `binBound` strictly bounds the result of the binary operation. -/
private theorem FrameCtx.binBound_lt {width : Nat} (ctx : FrameCtx width) {op : BinOp}
    {lhs rhs : Operand Nat} {b : Nat} (hb : binBound width ctx.fs op lhs rhs = some b) :
    (op.eval (Operand.eval ctx.state.vals lhs) (Operand.eval ctx.state.vals rhs)).toNat <
      2 ^ (8 * b) := by
  have zero_lt : (0 : Word width).toNat < 2 ^ (8 * 1) := by simp
  have one_lt : (1 : Word width).toNat < 2 ^ (8 * 1) := by
    simp
    exact Nat.lt_of_le_of_lt (Nat.mod_le 1 _) (by omega)
  have hbw :
    ∀ ba bb,
      operandBound width ctx.fs lhs = some ba →
        operandBound width ctx.fs rhs = some bb →
        (Operand.eval ctx.state.vals lhs).toNat < 2 ^ (8 * max ba bb) ∧
          (Operand.eval ctx.state.vals rhs).toNat < 2 ^ (8 * max ba bb) :=
    fun ba bb ha hbb =>
    ⟨Nat.lt_of_lt_of_le (ctx.operandBound_lt ha)
        (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left 8 (Nat.le_max_left ba bb))),
      Nat.lt_of_lt_of_le (ctx.operandBound_lt hbb)
        (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left 8 (Nat.le_max_right ba bb)))⟩
  cases op <;> simp only [binBound] at hb <;> try cases hb
  · simp only [BinOp.eval, BitVec.toNat_and]
    cases ha : operandBound width ctx.fs lhs <;> cases hbb : operandBound width ctx.fs rhs <;>
      simp only [ha, hbb] at hb <;>
      try cases hb
    · exact Nat.lt_of_le_of_lt Nat.and_le_right (ctx.operandBound_lt hbb)
    · exact Nat.lt_of_le_of_lt Nat.and_le_left (ctx.operandBound_lt ha)
    · rename_i ba bb
      by_cases hle : ba ≤ bb
      · rw [Nat.min_eq_left hle]
        exact Nat.lt_of_le_of_lt Nat.and_le_left (ctx.operandBound_lt ha)
      · rw [Nat.min_eq_right (by omega)]
        exact Nat.lt_of_le_of_lt Nat.and_le_right (ctx.operandBound_lt hbb)
  · cases ha : operandBound width ctx.fs lhs <;> cases hbb : operandBound width ctx.fs rhs <;>
      simp only [ha, hbb] at hb <;>
      try cases hb
    obtain ⟨h1, h2⟩ := hbw _ _ ha hbb
    simp only [BinOp.eval, BitVec.toNat_or]
    exact Nat.or_lt_two_pow h1 h2
  · cases ha : operandBound width ctx.fs lhs <;> cases hbb : operandBound width ctx.fs rhs <;>
      simp only [ha, hbb] at hb <;>
      try cases hb
    obtain ⟨h1, h2⟩ := hbw _ _ ha hbb
    simp only [BinOp.eval, BitVec.toNat_xor]
    exact Nat.xor_lt_two_pow h1 h2
  · cases rhs with
    | loc _ => cases hb
    | imm k =>
      dsimp only at hb
      split at hb <;> cases hb
      exact shr_bound_4 (Operand.eval ctx.state.vals lhs) (by omega) (by omega)
  all_goals
    split at hb <;> cases hb
    simp only [BinOp.eval]
    split <;>
      first
      | exact one_lt
      | exact zero_lt

/-- When `resolveAddr` resolves `addr + offset` to `totalOff`, `effectiveAddr` equals
`dataAddr + totalOff` modulo `2 ^ width`. -/
private theorem FrameCtx.resolveAddr_eq {width : Nat} (ctx : FrameCtx width) {addr : Operand Nat}
    {offset totalOff : Nat} (h : resolveAddr ctx.fs addr offset = some totalOff) :
    effectiveAddr (Operand.eval ctx.state.vals addr) offset =
      (BitVec.ofNat width (ctx.setting.dataAddr + totalOff)).toNat := by
  cases addr with
  | imm _ => simp [resolveAddr] at h
  | loc s =>
    simp only [resolveAddr, Option.map_eq_some_iff] at h
    obtain ⟨baseOff, hlook, rfl⟩ := h
    have hs := ctx.hold.addrs _ (lookupSlot_mem hlook)
    simp only [Operand.eval, hs]
    exact effectiveAddr_frame ctx.setting.dataAddr baseOff offset

/-- Rebasing a non-frame pointer access preserves its effective address. -/
private theorem FrameCtx.rebasePtr_effectiveAddr {width : Nat} (ctx : FrameCtx width)
    {addr baseOp : Operand Nat} {offset totalOff : Nat}
    (h : rebasePtr ctx.fs addr offset = some (baseOp, totalOff)) :
    effectiveAddr (Operand.eval ctx.state.vals baseOp) totalOff =
      effectiveAddr (Operand.eval ctx.state.vals addr) offset := by
  cases addr with
  | imm _ => simp [rebasePtr] at h
  | loc s =>
    simp only [rebasePtr] at h
    cases hl : lookupSlot ctx.fs.ptrOffs s with
    | none => simp [hl] at h
    | some p =>
      rcases p with ⟨base, off⟩
      simp only [hl] at h
      split at h <;> cases h
      have hs := ctx.hold.ptrOffs _ (lookupSlot_mem hl)
      simp only [Operand.eval, hs, effectiveAddr, BitVec.add_assoc, ← BitVec.ofNat_add]

/-- Parameters describing a single slot update to `FrameState.setReg`. This is data. -/
private structure RegUpdate (width : Nat) where
  /-- destination slot being written -/
  dst : Nat
  /-- new word stored in `dst` -/
  val : Word width
  /-- next program counter -/
  pc' : Nat
  /-- next cost counter -/
  cost' : Nat
  /-- optional frame offset to record for `dst` -/
  addr? : Option Nat
  /-- optional byte bound to record for `dst` -/
  bound? : Option Nat
  /-- optional base-pointer offset to record for `dst` -/
  ptr? : Option (Nat × Nat)

/-- Evidence that the facts recorded by `upd` match `upd.val` in `ctx`. This is proof-only
evidence. -/
private structure RegUpdateOk {width : Nat} (ctx : FrameCtx width) (upd : RegUpdate width) :
    Prop where
  /-- any recorded frame offset matches `upd.val` -/
  addrOk : ∀ off, upd.addr? = some off → upd.val = BitVec.ofNat width (ctx.setting.dataAddr + off)
  /-- any recorded byte bound bounds `upd.val` -/
  boundOk : ∀ b, upd.bound? = some b → upd.val.toNat < 2 ^ (8 * b)
  /-- any recorded base-pointer offset avoids `upd.dst` and matches `upd.val` -/
  ptrOk :
    ∀ base off,
      upd.ptr? = some (base, off) →
        base ≠ upd.dst ∧ upd.val = ctx.state.vals base + BitVec.ofNat width off

/-- Updating a slot with verified frame offset, byte bound, and base-pointer facts preserves
`FrameHold`. -/
private theorem FrameCtx.setReg {width : Nat} (ctx : FrameCtx width) (upd : RegUpdate width)
    (ok : RegUpdateOk ctx upd) :
    FrameHold width ctx.setting
      { ctx.state with
        pc := upd.pc', cost := upd.cost', vals := setVal ctx.state.vals upd.dst upd.val }
      (ctx.fs.setReg upd.dst upd.addr? upd.bound? upd.ptr?) := by
  have hk := (ctx.kill upd.dst upd.val).nextPc upd.pc' upd.cost'
  refine ⟨fun p hp => ?_, fun p hp => ?_, hk.cells, fun p hp => ?_⟩
  · cases ha : upd.addr? <;> simp only [FrameState.setReg, ha] at hp
    · exact hk.addrs p hp
    · rcases List.mem_cons.mp hp with rfl | hp'
      · simp [setVal, ok.addrOk _ ha]
      · exact hk.addrs p hp'
  · cases hb : upd.bound? <;> simp only [FrameState.setReg, hb] at hp
    · exact hk.bound p hp
    · rcases List.mem_cons.mp hp with rfl | hp'
      · simp [setVal, ok.boundOk _ hb]
      · exact hk.bound p hp'
  · cases hpt : upd.ptr? <;> simp only [FrameState.setReg, hpt] at hp
    · exact hk.ptrOffs p hp
    · rcases List.mem_cons.mp (List.mem_of_mem_take hp) with rfl | hp'
      · obtain ⟨hne, heq⟩ := ok.ptrOk _ _ hpt
        simp [setVal, hne, heq]
      · exact hk.ptrOffs p hp'

/-- Shifting a tracked base-pointer offset produces a valid base-pointer offset for `s + k`. -/
private theorem FrameCtx.shiftPtrOff_hold {width : Nat} (ctx : FrameCtx width)
    {dst s k base off : Nat} (h : shiftPtrOff ctx.fs dst s k = some (base, off)) :
    base ≠ dst ∧
      ctx.state.vals s + BitVec.ofNat width k = ctx.state.vals base + BitVec.ofNat width off := by
  simp only [shiftPtrOff] at h
  cases hl : lookupSlot ctx.fs.ptrOffs s with
  | some p =>
    rcases p with ⟨b, o⟩
    simp only [hl, bne_iff_ne] at h
    split at h <;> cases h
    exact
      ⟨‹_›, by rw [ctx.hold.ptrOffs _ (lookupSlot_mem hl), BitVec.add_assoc, ← BitVec.ofNat_add]⟩
  | none =>
    simp only [hl, bne_iff_ne] at h
    split at h <;> cases h
    exact ⟨‹_›, rfl⟩

/-- `addPtrOff` produces a valid base-pointer offset for `op.eval lhs rhs`. -/
private theorem FrameCtx.addPtrOff_hold {width : Nat} (ctx : FrameCtx width) {dst base off : Nat}
    {op : BinOp} {lhs rhs : Operand Nat} (h : addPtrOff ctx.fs dst op lhs rhs = some (base, off)) :
    base ≠ dst ∧
      op.eval (Operand.eval ctx.state.vals lhs) (Operand.eval ctx.state.vals rhs) =
        ctx.state.vals base + BitVec.ofNat width off := by
  cases op <;> try cases h
  rcases lhs with s | k <;> rcases rhs with r | m <;> simp only [addPtrOff] at h <;> try cases h
  · exact ctx.shiftPtrOff_hold h
  · obtain ⟨hne, heq⟩ := ctx.shiftPtrOff_hold h
    exact ⟨hne, by simpa [BinOp.eval, Operand.eval, BitVec.add_comm] using heq⟩

/-- Executing a `mov` preserves `FrameHold` for `stepMov`. -/
private theorem FrameCtx.stepMov_hold {width : Nat} (ctx : FrameCtx width) (dst : Nat)
    (src : Operand Nat) (pc' : Nat) :
    FrameHold width ctx.setting
      { ctx.state with
        pc := pc', vals := setVal ctx.state.vals dst (Operand.eval ctx.state.vals src) }
      (stepMov width ctx.fs dst src) := by
  refine
    ctx.setReg
      ⟨dst, Operand.eval ctx.state.vals src, pc', ctx.state.cost,
        (match src with
        | .loc s => lookupSlot ctx.fs.addrs s
        | .imm _ => none),
        operandBound width ctx.fs src, movPtrOff ctx.fs dst src⟩
      ⟨fun off ha => ?_, fun _ hb => ctx.operandBound_lt hb, fun base off hp => ?_⟩
  · cases src with
    | imm _ => cases ha
    | loc s => exact ctx.hold.addrs _ (lookupSlot_mem ha)
  · cases src with
    | imm _ => cases hp
    | loc s =>
      obtain ⟨hne, heq⟩ := ctx.shiftPtrOff_hold hp
      exact ⟨hne, by simpa [Operand.eval] using heq⟩

/-- A loaded word fits in `w.bytes` bytes. -/
public theorem loadWord_toNat_lt {width : Nat} {mem : Memory} {w : Width} {addr : Nat}
    {value : Word width} (hload : loadWord width mem w.bytes addr = some value) :
    value.toNat < 2 ^ (8 * w.bytes) :=
  loadWord_toNat_lt_bytes hload

/-- Rebasing a frame pointer access onto `rebaseFrame` preserves its effective address. -/
private theorem FrameCtx.rebase_effectiveAddr {width : Nat} (ctx : FrameCtx width)
    {addr : Operand Nat} {offset totalOff r disp : Nat}
    (hres : resolveAddr ctx.fs addr offset = some totalOff)
    (hroot : rebaseFrame ctx.fs totalOff = some (r, disp)) :
    effectiveAddr (Operand.eval ctx.state.vals (.loc r)) disp =
      effectiveAddr (Operand.eval ctx.state.vals addr) offset := by
  rw [ctx.resolveAddr_eq hres]
  simp only [rebaseFrame] at hroot
  cases hf :
    ctx.fs.addrs.reverse.find?
      (fun p => p.2 ≤ totalOff && (p.2 == 0 || totalOff - p.2 < rebaseLimit)) with
  | none => simp [hf] at hroot
  | some pair =>
    simp only [hf, Option.some.injEq, Prod.mk.injEq] at hroot
    obtain ⟨rfl, rfl⟩ := hroot
    have hmem : pair ∈ ctx.fs.addrs := List.mem_reverse.mp (List.mem_of_find?_eq_some hf)
    have hcond := List.find?_some hf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    simp only [Operand.eval, ctx.hold.addrs pair hmem, effectiveAddr, ← BitVec.ofNat_add,
      Nat.add_assoc, Nat.add_sub_cancel' hcond.1]

/-- Cached frame cells that are disjoint from a store, plus the newly stored cell, remain valid
after `writeNat`. -/
private theorem FrameCtx.cells_after_store {width : Nat} (ctx : FrameCtx width) {totalOff : Nat}
    {w : Width} {src : Operand Nat}
    (hwrit :
      ctx.state.mem.writable (BitVec.ofNat width (ctx.setting.dataAddr + totalOff)).toNat w.bytes =
        true) :
    let cells1 :=
      if totalOff + w.bytes < 2 ^ width then
        ctx.fs.cells.filter fun (k, _) => disjointRanges width k.1 k.2 totalOff w
      else []
    let cells2 :=
      match storableOperand width ctx.fs w src with
      | some valOp => ((totalOff, w), valOp) :: cells1
      | none => cells1
    ∀ c ∈ cells2,
      loadWord width
          (ctx.state.mem.writeNat (BitVec.ofNat width (ctx.setting.dataAddr + totalOff)).toNat
            w.bytes (Operand.eval ctx.state.vals src).toNat)
          c.1.2.bytes (BitVec.ofNat width (ctx.setting.dataAddr + c.1.1)).toNat =
        some (Operand.eval ctx.state.vals c.2) := by
  intro cells1 cells2 c hc
  by_cases hnew :
    ∃ valOp, storableOperand width ctx.fs w src = some valOp ∧ c = ((totalOff, w), valOp)
  · rcases hnew with ⟨valOp, hst, rfl⟩
    let sctx : StoreReadCtx width :=
      { mem := ctx.state.mem, addr := (BitVec.ofNat width (ctx.setting.dataAddr + totalOff)).toNat,
        w, fs := ctx.fs, vals := ctx.state.vals, src, valOp }
    simpa [sctx] using loadWord_storable sctx ctx.hold.bound hwrit hst
  · have hc1 : c ∈ cells1 := by
      cases hst : storableOperand width ctx.fs w src <;> simp only [cells2, hst] at hc
      · exact hc
      · exact (List.mem_cons.mp hc).resolve_left fun eq => hnew ⟨_, hst, eq⟩
    simp only [cells1] at hc1
    split at hc1
    · obtain ⟨hcold, hdisj⟩ := List.mem_filter.mp hc1
      let a1 := (BitVec.ofNat width (ctx.setting.dataAddr + c.1.1)).toNat
      let a2 := (BitVec.ofNat width (ctx.setting.dataAddr + totalOff)).toNat
      have hbytes :
        ∀ i,
          i < c.1.2.bytes →
            (ctx.state.mem.writeNat a2 w.bytes (Operand.eval ctx.state.vals src).toNat).bytes
                (a1 + i) =
              ctx.state.mem.bytes (a1 + i) :=
        fun i hi => by
        apply Memory.writeNat_bytes_apart
        have hne := fun (j : Nat) (hj : j < w.bytes) =>
          disjoint_bytes_ne (dataAddr := ctx.setting.dataAddr) hdisj hi hj
        rcases Nat.lt_or_ge (a1 + i) a2 with h | h
        · exact .inl h
        · exact .inr (Nat.le_of_not_lt fun hlt => hne (a1 + i - a2) (by omega) (by omega))
      rw [← ctx.hold.cells c hcold]
      dsimp only [loadWord]
      rw [show (ctx.state.mem.writeNat a2 w.bytes _).readable _ _ = ctx.state.mem.readable _ _ from
          rfl,
        Memory.readNat_congr hbytes]
    · cases hc1

/-- Updating `dst` with a loaded word bounded by `w.bytes` preserves `FrameHold`. -/
private theorem FrameCtx.setRegLoad {width : Nat} (ctx : FrameCtx width) (dst : Nat) {w : Width}
    {value : Word width} (hlt : value.toNat < 2 ^ (8 * w.bytes)) :
    FrameHold width ctx.setting
      { ctx.state with
        pc := ctx.state.pc + 1, vals := setVal ctx.state.vals dst value }
      (ctx.fs.setReg dst none (some w.bytes) none) := by
  refine
    ctx.setReg ⟨dst, value, ctx.state.pc + 1, ctx.state.cost, none, some w.bytes, none⟩
      ⟨(fun _ h => nomatch h), (fun _ hb => ?_), (fun _ _ h => nomatch h)⟩
  cases hb
  exact hlt

/-- Context for proving one rewritten instruction preserves `step` and `FrameHold`. This is a mix:
`ctx`, `code`, and `instr` are data, while `atOld` and `atNew` are proofs. -/
private structure FrameStep (width : Nat) where
  /-- valid frame state before the instruction -/
  ctx : FrameCtx width
  /-- original code list -/
  code : List (Instr Nat)
  /-- instruction at `ctx.state.pc` -/
  instr : Instr Nat
  /-- `instr` sits at `ctx.state.pc` in `code` -/
  atOld : code[ctx.state.pc]? = some instr
  /-- the rewritten instruction sits at `ctx.state.pc` in `rewriteCode width code` -/
  atNew : (rewriteCode width code)[ctx.state.pc]? = some (stepInstr width ctx.fs instr).1

/-- Rewriting a `load` instruction preserves step behavior and `FrameHold`. -/
private theorem stepLoad_hold {width : Nat} (st : FrameStep width) {dst offset : Nat} {w : Width}
    {addr : Operand Nat} (hInstr : st.instr = .load dst w addr offset) :
    Opt.StepPreserves (FrameHold width st.ctx.setting) st.ctx.setting st.code
      (rewriteCode width st.code) st.ctx.state (stepInstr width st.ctx.fs st.instr).2 := by
  have hget := st.atOld
  have hget' := st.atNew
  rw [hInstr] at hget hget' ⊢
  simp only [Opt.StepPreserves, stepInstr] at hget' ⊢
  cases hres : resolveAddr st.ctx.fs addr offset <;> simp only [hres] at hget' ⊢
  · have hstep :
      step st.ctx.setting (rewriteCode width st.code) st.ctx.state =
        step st.ctx.setting st.code st.ctx.state := by
      cases hrb : rebasePtr st.ctx.fs addr offset <;> simp only [hrb] at hget'
      · rw [step_load st.ctx.setting hget, step_load st.ctx.setting hget']
      · rw [step_load st.ctx.setting hget, step_load st.ctx.setting hget',
          st.ctx.rebasePtr_effectiveAddr hrb]
    refine ⟨hstep, fun next h => ?_⟩
    rw [step_load st.ctx.setting hget] at h
    obtain ⟨_, hload, hnext'⟩ := Option.map_eq_some_iff.mp h
    cases hnext'
    exact .inr ⟨rfl, st.ctx.setRegLoad dst (loadWord_toNat_lt hload)⟩
  · rename_i totalOff
    cases hcell : lookupCell st.ctx.fs.cells (totalOff, w) <;> simp only [hcell] at hget' ⊢
    · have hstep :
        step st.ctx.setting (rewriteCode width st.code) st.ctx.state =
          step st.ctx.setting st.code st.ctx.state := by
        cases hroot : rebaseFrame st.ctx.fs totalOff <;> simp only [hroot] at hget'
        · rw [step_load st.ctx.setting hget, step_load st.ctx.setting hget']
        · rw [step_load st.ctx.setting hget, step_load st.ctx.setting hget',
            st.ctx.rebase_effectiveAddr hres hroot]
      refine ⟨hstep, fun next hnext => ?_⟩
      rw [step_load st.ctx.setting hget] at hnext
      obtain ⟨_, hload, hnext'⟩ := Option.map_eq_some_iff.mp hnext
      cases hnext'
      have hk := st.ctx.setRegLoad dst (loadWord_toNat_lt hload)
      refine .inr ⟨rfl, hk.addrs, hk.bound, fun c hc => ?_, hk.ptrOffs⟩
      rcases List.mem_cons.mp hc with rfl | hc'
      · rw [← st.ctx.resolveAddr_eq hres]
        simpa [Operand.eval, setVal] using hload
      · exact hk.cells c hc'
    · rename_i valOp
      rw [step_load st.ctx.setting hget, step_mov st.ctx.setting hget', st.ctx.resolveAddr_eq hres,
        st.ctx.hold.cells _ (lookupCell_mem hcell)]
      refine ⟨rfl, fun _ h => ?_⟩
      cases h
      exact .inr ⟨rfl, st.ctx.stepMov_hold dst valOp (st.ctx.state.pc + 1)⟩

/-- Rewriting a `store` instruction preserves step behavior and `FrameHold`. -/
private theorem stepStore_hold {width : Nat} (st : FrameStep width) {offset : Nat} {w : Width}
    {addr src : Operand Nat} (hInstr : st.instr = .store w addr offset src) :
    Opt.StepPreserves (FrameHold width st.ctx.setting) st.ctx.setting st.code
      (rewriteCode width st.code) st.ctx.state (stepInstr width st.ctx.fs st.instr).2 := by
  have hget := st.atOld
  have hget' := st.atNew
  rw [hInstr] at hget hget' ⊢
  simp only [Opt.StepPreserves, stepInstr] at hget' ⊢
  cases hres : resolveAddr st.ctx.fs addr offset <;> simp only [hres] at hget' ⊢
  · have hstep :
      step st.ctx.setting (rewriteCode width st.code) st.ctx.state =
        step st.ctx.setting st.code st.ctx.state := by
      cases hrb : rebasePtr st.ctx.fs addr offset <;> simp only [hrb] at hget'
      · rw [step_store st.ctx.setting hget, step_store st.ctx.setting hget']
      · rw [step_store st.ctx.setting hget, step_store st.ctx.setting hget',
          st.ctx.rebasePtr_effectiveAddr hrb]
    refine ⟨hstep, fun next h => ?_⟩
    rw [step_store st.ctx.setting hget] at h
    obtain ⟨_, _, hnext'⟩ := Option.map_eq_some_iff.mp h
    cases hnext'
    exact
      .inr
        ⟨rfl, st.ctx.hold.addrs, st.ctx.hold.bound, (fun _ hm => nomatch hm), st.ctx.hold.ptrOffs⟩
  · rename_i totalOff
    have hstep :
      step st.ctx.setting (rewriteCode width st.code) st.ctx.state =
        step st.ctx.setting st.code st.ctx.state := by
      cases hroot : rebaseFrame st.ctx.fs totalOff <;> simp only [hroot] at hget'
      · rw [step_store st.ctx.setting hget, step_store st.ctx.setting hget']
      · rw [step_store st.ctx.setting hget, step_store st.ctx.setting hget',
          st.ctx.rebase_effectiveAddr hres hroot]
    refine ⟨hstep, fun next hnext => ?_⟩
    rw [step_store st.ctx.setting hget] at hnext
    obtain ⟨_, hstore, hnext'⟩ := Option.map_eq_some_iff.mp hnext
    cases hnext'
    rw [st.ctx.resolveAddr_eq hres] at hstore
    simp only [storeWord] at hstore
    split at hstore <;> cases hstore
    exact
      .inr
        ⟨rfl, st.ctx.hold.addrs, st.ctx.hold.bound, st.ctx.cells_after_store ‹_›,
          st.ctx.hold.ptrOffs⟩

/-- Rewriting a `bin` instruction preserves step behavior and `FrameHold`. -/
private theorem stepBin_hold {width : Nat} (st : FrameStep width) {dst : Nat} {op : BinOp}
    {lhs rhs : Operand Nat} (hInstr : st.instr = .bin dst op lhs rhs) :
    Opt.StepPreserves (FrameHold width st.ctx.setting) st.ctx.setting st.code
      (rewriteCode width st.code) st.ctx.state (stepInstr width st.ctx.fs st.instr).2 := by
  have hget := st.atOld
  have hget' := st.atNew
  rw [hInstr] at hget hget' ⊢
  simp only [Opt.StepPreserves, stepInstr] at hget' ⊢
  cases hsim : simplifyBin width st.ctx.fs op lhs rhs <;> simp only [hsim] at hget' ⊢
  · rw [step_bin st.ctx.setting hget, step_bin st.ctx.setting hget']
    refine ⟨rfl, fun _ hnext => ?_⟩
    cases hnext
    refine
      .inr
        ⟨rfl,
          st.ctx.setReg
            ⟨dst, op.eval (Operand.eval st.ctx.state.vals lhs) (Operand.eval st.ctx.state.vals rhs),
              st.ctx.state.pc + 1, st.ctx.state.cost, addAddr st.ctx.fs op lhs rhs,
              binBound width st.ctx.fs op lhs rhs, addPtrOff st.ctx.fs dst op lhs rhs⟩
            ⟨fun off ha => ?_, fun _ hb => st.ctx.binBound_lt hb, fun _ _ hp =>
              st.ctx.addPtrOff_hold hp⟩⟩
    cases op <;> try cases ha
    rcases lhs with ls | _ <;> rcases rhs with rs | _ <;> try cases ha
    · obtain ⟨_, hl, rfl⟩ := Option.map_eq_some_iff.mp ha
      simp [BinOp.eval, Operand.eval, st.ctx.hold.addrs _ (lookupSlot_mem hl), ← BitVec.ofNat_add,
        Nat.add_assoc]
    · obtain ⟨_, hl, rfl⟩ := Option.map_eq_some_iff.mp ha
      simp only [BinOp.eval, Operand.eval, st.ctx.hold.addrs _ (lookupSlot_mem hl),
        ← BitVec.ofNat_add]
      congr 1
      omega
  · rename_i src
    rw [step_bin st.ctx.setting hget, step_mov st.ctx.setting hget', st.ctx.simplifyBin_eval hsim]
    refine ⟨rfl, fun _ h => ?_⟩
    cases h
    exact .inr ⟨rfl, st.ctx.stepMov_hold dst src (st.ctx.state.pc + 1)⟩

/-- Rewriting a `frameAddr` instruction preserves the step and updates `FrameHold`. -/
private theorem stepFrameAddr_hold {width : Nat} (st : FrameStep width) {dst off : Nat}
    (hi : st.instr = .frameAddr dst off) :
    Opt.StepPreserves (FrameHold width st.ctx.setting) st.ctx.setting st.code
      (rewriteCode width st.code) st.ctx.state (stepInstr width st.ctx.fs st.instr).2 := by
  have hget := st.atOld
  have hget' := st.atNew
  rw [hi] at hget hget' ⊢
  have hlabels := findLabel_rewrite width st.code
  let sp : Opt.StepPair width := ⟨st.ctx.setting, st.code, rewriteCode width st.code, st.ctx.state⟩
  simp only [Opt.StepPreserves, stepInstr] at hget' ⊢
  cases hfind : st.ctx.fs.addrs.find? (·.2 == off) <;> simp only [hfind] at hget' ⊢
  · exact
      Opt.step_unchanged_keep sp (Opt.SameStep.of_gets hlabels hget hget') fun next _ h => by
        rw [step_frameAddr st.ctx.setting hget] at h
        cases h
        refine
          st.ctx.setReg
            ⟨dst, BitVec.ofNat width (st.ctx.setting.dataAddr + off), st.ctx.state.pc + 1,
              st.ctx.state.cost, some off, none, none⟩
            ⟨(fun _ ha => ?_), (fun _ h => nomatch h), (fun _ _ h => nomatch h)⟩
        cases ha
        rfl
  · rename_i p
    have hpoff : p.2 = off := by simpa using List.find?_some hfind
    have hs : st.ctx.state.vals p.1 = BitVec.ofNat width (st.ctx.setting.dataAddr + off) := by
      rw [← hpoff]
      exact st.ctx.hold.addrs p (List.mem_of_find?_eq_some hfind)
    rw [step_frameAddr st.ctx.setting hget, step_mov st.ctx.setting hget', Operand.eval, hs]
    refine ⟨rfl, fun _ h => ?_⟩
    cases h
    exact
      .inr
        ⟨rfl, by
          simpa [Operand.eval, hs] using st.ctx.stepMov_hold dst (.loc p.1) (st.ctx.state.pc + 1)⟩

/-- One instruction rewritten at `st.ctx.fs` takes the exact same `step` when `FrameHold` holds,
and either jumps to a label or leaves `FrameHold` for the updated `FrameState`. -/
private theorem step_stepInstr {width : Nat} (st : FrameStep width) :
    Opt.StepPreserves (FrameHold width st.ctx.setting) st.ctx.setting st.code
      (rewriteCode width st.code) st.ctx.state (stepInstr width st.ctx.fs st.instr).2 := by
  have hlabels : ∀ l, findLabel (rewriteCode width st.code) l = findLabel st.code l :=
    findLabel_rewrite width st.code
  have hget := st.atOld
  have hget' := st.atNew
  let sp : Opt.StepPair width := ⟨st.ctx.setting, st.code, rewriteCode width st.code, st.ctx.state⟩
  cases hI : st.instr with
  | tick n =>
    rw [hI] at hget hget'
    exact
      Opt.step_unchanged_keep sp (Opt.SameStep.of_gets hlabels hget hget') fun next _ h => by
        rw [step_tick st.ctx.setting hget] at h
        cases h
        exact st.ctx.hold.nextPc (st.ctx.state.pc + 1) (st.ctx.state.cost + n)
  | mov dst src =>
    rw [hI] at hget hget'
    simp only [Opt.StepPreserves, stepInstr] at hget' ⊢
    rw [step_mov st.ctx.setting hget, step_mov st.ctx.setting hget']
    refine ⟨rfl, fun _ h => ?_⟩
    cases h
    exact .inr ⟨rfl, st.ctx.stepMov_hold dst src (st.ctx.state.pc + 1)⟩
  | frameAddr dst off =>
    rw [← hI]
    exact stepFrameAddr_hold st hI
  | bin dst op lhs rhs =>
    rw [← hI]
    exact stepBin_hold st hI
  | load dst w addr offset =>
    rw [← hI]
    exact stepLoad_hold st hI
  | store w addr offset src =>
    rw [← hI]
    exact stepStore_hold st hI
  | loadIdx dst w a i sc o =>
    rw [hI] at hget hget'
    exact
      Opt.step_unchanged_keep sp (Opt.SameStep.of_gets hlabels hget hget') fun next _ h => by
        rw [step_loadIdx st.ctx.setting hget] at h
        obtain ⟨value, hload, h⟩ := Option.map_eq_some_iff.mp h
        cases h
        exact st.ctx.setRegLoad dst (loadWord_toNat_lt hload)
  | storeIdx w a i sc o s =>
    rw [hI] at hget hget'
    exact
      Opt.step_unchanged_keep sp (Opt.SameStep.of_gets hlabels hget hget') fun next _ h => by
        rw [step_storeIdx st.ctx.setting hget] at h
        obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
        cases h
        exact ⟨st.ctx.hold.addrs, st.ctx.hold.bound, (fun _ hm => nomatch hm), st.ctx.hold.ptrOffs⟩
  | label _
  | call d f a r
  | syscall _ _
  | jmp _
  | jnz _ _
  | jcmp c a b l
  | ret _ =>
    rw [hI] at hget hget'
    exact
      Opt.step_unchanged_empty sp (Opt.SameStep.of_gets hlabels hget hget') fun _ =>
        FrameHold.empty st.ctx.setting _

/-- Forward simulation bundle for `FrameMem.stepInstr`. -/
private def frameSim (width : Nat) : Opt.ForwardSim width FrameState where
  pass := { empty := {}, stepInstr := stepInstr width }
  Hold := FrameHold width
  holdEmpty := FrameHold.empty
  labelReset := fun _ _ => rfl

/-- Frame memory forwarding and address normalization preserves function behavior. -/
public theorem rewriteCode_keeps (width : Nat) (fn : Fn Nat) :
    Opt.Keeps width fn (Opt.withCode fn (rewriteCode width fn.code)) :=
  Opt.forwardRewrite_keeps (frameSim width)
    (fun setting code st fs instr hold hget hget' =>
      step_stepInstr ⟨⟨setting, st, fs, hold⟩, code, instr, hget, hget'⟩)
    fn

/-- The verified frame memory pass. -/
@[expose]
public def pass (width : Nat) : Opt.Pass width where
  name := "frame mem"
  run := fun fn => rewriteCode width fn.code
  trust := .proved fun fn => rewriteCode_keeps width fn

end Millipede.Backend.FrameMem
