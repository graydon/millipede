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
public abbrev lookupSlot {α : Type} (m : List (Nat × α)) (k : Nat) : Option α :=
  Opt.FactMap.lookup m k

/-- Look up a cached cell `(off, w)` in `cells`. -/
public abbrev lookupCell (m : List ((Nat × Width) × Operand Nat)) (k : Nat × Width) :
    Option (Operand Nat) :=
  Opt.FactMap.lookup m k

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
private theorem labelOf_stepInstr (width : Nat) (fs : FrameState) (instr : Instr Nat) :
    labelOf (stepInstr width fs instr).1 = labelOf instr := by
  cases instr <;> simp only [stepInstr] <;>
    repeat
      (first
        | rfl
        | split)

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
    simp only [BitVec.toNat_ofNat, ← Nat.add_assoc] at heq ⊢
    rw [Nat.add_mod (dataAddr + off1) i, Nat.add_mod (dataAddr + off2) j,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ width), Nat.mod_eq_of_lt (by omega : j < 2 ^ width), heq]
  rw [@BitVec.ofNat_add width dataAddr (off1 + i),
    @BitVec.ofNat_add width dataAddr (off2 + j)] at hbv
  have ht :=
    congrArg BitVec.toNat
      (by simpa [BitVec.add_comm] using congrArg (· - BitVec.ofNat width dataAddr) hbv :
        BitVec.ofNat width (off1 + i) = BitVec.ofNat width (off2 + j))
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off1 + i < 2 ^ width),
    Nat.mod_eq_of_lt (by omega : off2 + j < 2 ^ width)] at ht
  omega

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

/-- `storableOperand` yields a value preserved by `storeWord` and `loadWord`. -/
private theorem FrameCtx.loadWord_storable {width : Nat} (ctx : FrameCtx width) {addr : Nat}
    {w : Width} {src valOp : Operand Nat} :
    ctx.state.mem.writable addr w.bytes = true →
      storableOperand width ctx.fs w src = some valOp →
      loadWord width (ctx.state.mem.writeNat addr w.bytes (Operand.eval ctx.state.vals src).toNat)
          w.bytes addr =
        some (Operand.eval ctx.state.vals valOp) := by
  intro writable hst
  rw [Memory.loadWord_writeNat writable]
  congr 1
  cases src with
  | imm v =>
    simp only [storableOperand, Operand.eval] at hst ⊢
    apply BitVec.eq_of_toNat_eq
    by_cases hle : 8 * w.bytes ≤ width <;> simp only [hle, ↓reduceIte, Option.some.injEq] at hst <;>
      rw [← hst] <;>
      simp only [BitVec.toNat_ofNat]
    · rw [Nat.mod_mod_of_dvd v (Nat.pow_dvd_pow 2 hle),
        Nat.mod_eq_of_lt
          (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
            (Nat.pow_le_pow_right (by omega) hle))]
    · rw [Nat.mod_eq_of_lt
          (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos width))
            (Nat.pow_le_pow_right (by omega) (by omega))),
        Nat.mod_mod]
  | loc s =>
    simp only [storableOperand] at hst
    have hlt :
      ∀ b,
        b ≤ w.bytes →
          (ctx.state.vals s).toNat < 2 ^ (8 * b) → (ctx.state.vals s).toNat < 2 ^ (8 * w.bytes) :=
      fun _ hb hx =>
      Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left 8 hb))
    cases hs : lookupSlot ctx.fs.bound s <;> simp only [hs] at hst <;> (split at hst <;> cases hst)
    · rename_i hw
      simp only [Bool.or_false, decide_eq_true_eq] at hw
      simp [Operand.eval,
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by omega) hw))]
    · rename_i b hfits
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hfits
      simp [Operand.eval,
        Nat.mod_eq_of_lt
            (hfits.elim
              (fun hw => Nat.lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by omega) hw))
              fun hb => hlt b hb (ctx.hold.bound _ (Opt.FactMap.lookup_mem hs)))]

/-- The empty `FrameState` satisfies `FrameHold` at every machine state. -/
private theorem FrameHold.empty {width : Nat} (setting : Setting Nat width)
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
      rw [ctx.hold.cells c hc.1, Opt.FactMap.eval_setVal_ne ctx.state.vals val hc.2]
    ptrOffs := fun p hp => by
      simp only [FrameState.kill, List.mem_filter, Bool.and_eq_true, bne_iff_ne] at hp
      simp [setVal, hp.2.1, hp.2.2, ctx.hold.ptrOffs p hp.1] }

/-- Any byte bound returned by `operandBound` strictly bounds the evaluated operand. -/
private theorem FrameCtx.operandBound_lt {width : Nat} (ctx : FrameCtx width) {op : Operand Nat}
    {b : Nat} (hb : operandBound width ctx.fs op = some b) :
    (Operand.eval ctx.state.vals op).toNat < 2 ^ (8 * b) := by
  cases op with
  | loc _ => exact ctx.hold.bound _ (Opt.FactMap.lookup_mem hb)
  | imm v =>
    simp only [operandBound, immBoundBytes, Operand.eval, BitVec.toNat_ofNat] at hb ⊢
    repeat
      ( split at hb
        · rename_i hlt
          cases hb
          exact hlt.1)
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
      exact maskCoversBound_eq ‹_› (ctx.hold.bound _ (Opt.FactMap.lookup_mem hl))
  dsimp only [simplifyBin] at hsim
  split at hsim
  all_goals try (cases hsim <;> simp [BinOp.eval, Operand.eval] <;> done)
  · exact hband hsim
  · rw [BinOp.eval, BitVec.and_comm]
    exact hband hsim

/-- Shifting right by at least `width - 32` bits leaves a result that fits in 4 bytes. -/
public theorem shr_bound_4 {width k : Nat} (x : Word width) (hklt : k < width)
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
  have one_lt : (1 : Word width).toNat < 2 ^ (8 * 1) := by
    simp
    exact Nat.lt_of_le_of_lt (Nat.mod_le 1 _) (by omega)
  cases op <;> simp only [binBound] at hb <;> try cases hb
  · simp only [BinOp.eval, BitVec.toNat_and]
    cases ha : operandBound width ctx.fs lhs <;> cases hbb : operandBound width ctx.fs rhs <;>
      simp only [ha, hbb] at hb <;>
      try cases hb
    · exact Nat.lt_of_le_of_lt Nat.and_le_right (ctx.operandBound_lt hbb)
    · exact Nat.lt_of_le_of_lt Nat.and_le_left (ctx.operandBound_lt ha)
    · rename_i ba bb
      rcases Nat.le_total ba bb with hle | hle
      · rw [Nat.min_eq_left hle]
        exact Nat.lt_of_le_of_lt Nat.and_le_left (ctx.operandBound_lt ha)
      · rw [Nat.min_eq_right hle]
        exact Nat.lt_of_le_of_lt Nat.and_le_right (ctx.operandBound_lt hbb)
  case bor |
    bxor =>
    cases ha : operandBound width ctx.fs lhs <;> cases hbb : operandBound width ctx.fs rhs <;>
      simp only [ha, hbb] at hb <;> try cases hb
    rename_i ba bb
    have h1 :=
      Nat.lt_of_lt_of_le (ctx.operandBound_lt ha)
        (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left 8 (Nat.le_max_left ba bb)))
    have h2 :=
      Nat.lt_of_lt_of_le (ctx.operandBound_lt hbb)
        (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left 8 (Nat.le_max_right ba bb)))
    first
    | exact Nat.or_lt_two_pow h1 h2
    | exact Nat.xor_lt_two_pow h1 h2
  case shr =>
    cases rhs with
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
      | simp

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
    have hs := ctx.hold.addrs _ (Opt.FactMap.lookup_mem hlook)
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
      have hs := ctx.hold.ptrOffs _ (Opt.FactMap.lookup_mem hl)
      simp only [Operand.eval, hs, effectiveAddr, BitVec.add_assoc, ← BitVec.ofNat_add]

/-- Verified slot update bundle for `FrameState.setReg`. This is a mix: `dst`, `val`, `addr?`,
`bound?`, and `ptr?` are data, while `addrOk`, `boundOk`, and `ptrOk` are proofs. -/
private structure RegUpdate {width : Nat} (ctx : FrameCtx width) where
  /-- destination slot being written -/
  dst : Nat
  /-- new word stored in `dst` -/
  val : Word width
  /-- optional frame offset to record for `dst` -/
  addr? : Option Nat := none
  /-- optional byte bound to record for `dst` -/
  bound? : Option Nat := none
  /-- optional base-pointer offset to record for `dst` -/
  ptr? : Option (Nat × Nat) := none
  /-- any recorded frame offset matches `val` -/
  addrOk : ∀ off, addr? = some off → val = BitVec.ofNat width (ctx.setting.dataAddr + off)
  /-- any recorded byte bound bounds `val` -/
  boundOk : ∀ b, bound? = some b → val.toNat < 2 ^ (8 * b)
  /-- any recorded base-pointer offset avoids `dst` and matches `val` -/
  ptrOk :
    ∀ base off,
      ptr? = some (base, off) → base ≠ dst ∧ val = ctx.state.vals base + BitVec.ofNat width off

/-- Updating a slot with verified frame offset, byte bound, and base-pointer facts preserves
`FrameHold`. -/
private theorem FrameCtx.setReg {width : Nat} (ctx : FrameCtx width) (upd : RegUpdate ctx) :
    FrameHold width ctx.setting
      { ctx.state with
        pc := ctx.state.pc + 1, vals := setVal ctx.state.vals upd.dst upd.val }
      (ctx.fs.setReg upd.dst upd.addr? upd.bound? upd.ptr?) := by
  have hk := ctx.kill upd.dst upd.val
  refine ⟨?_, ?_, hk.cells, ?_⟩
  · cases ha : upd.addr? <;> simp only [FrameState.setReg]
    · exact hk.addrs
    · exact Opt.FactMap.hold_cons (by simp [setVal, upd.addrOk _ ha]) hk.addrs
  · cases hb : upd.bound? <;> simp only [FrameState.setReg]
    · exact hk.bound
    · exact Opt.FactMap.hold_cons (by simp [setVal, upd.boundOk _ hb]) hk.bound
  · cases hpt : upd.ptr? <;> simp only [FrameState.setReg]
    · exact hk.ptrOffs
    · rename_i p
      obtain ⟨hne, heq⟩ := upd.ptrOk p.1 p.2 hpt
      exact Opt.FactMap.hold_cons_take (by simp [setVal, hne, heq]) hk.ptrOffs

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
      ⟨‹_›, by
        rw [ctx.hold.ptrOffs _ (Opt.FactMap.lookup_mem hl), BitVec.add_assoc, ← BitVec.ofNat_add]⟩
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
    (src : Operand Nat) :
    FrameHold width ctx.setting
      { ctx.state with
        pc := ctx.state.pc + 1,
        vals := setVal ctx.state.vals dst (Operand.eval ctx.state.vals src) }
      (stepMov width ctx.fs dst src) :=
  ctx.setReg
    { dst, val := Operand.eval ctx.state.vals src
      addr? :=
        match src with
        | .loc s => lookupSlot ctx.fs.addrs s
        | .imm _ => none
      bound? := operandBound width ctx.fs src
      ptr? := movPtrOff ctx.fs dst src
      addrOk := fun _ ha => by
        cases src with
        | imm _ => cases ha
        | loc s => exact ctx.hold.addrs _ (Opt.FactMap.lookup_mem ha)
      boundOk := fun _ hb => ctx.operandBound_lt hb
      ptrOk := fun _ _ hp => by
        cases src with
        | imm _ => cases hp
        | loc s =>
          obtain ⟨hne, heq⟩ := ctx.shiftPtrOff_hold hp
          exact ⟨hne, by simpa [Operand.eval] using heq⟩ }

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
  unfold rebaseFrame at hroot
  split at hroot <;> cases hroot
  rename_i baseOff hf
  have hcond := List.find?_some hf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
  simp only [Operand.eval,
    ctx.hold.addrs (r, baseOff) (List.mem_reverse.mp (List.mem_of_find?_eq_some hf)), effectiveAddr,
    ← BitVec.ofNat_add, Nat.add_assoc, Nat.add_sub_cancel' hcond.1]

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
  have hTail :
    c ∈ cells1 →
      loadWord width
          (ctx.state.mem.writeNat (BitVec.ofNat width (ctx.setting.dataAddr + totalOff)).toNat
            w.bytes (Operand.eval ctx.state.vals src).toNat)
          c.1.2.bytes (BitVec.ofNat width (ctx.setting.dataAddr + c.1.1)).toNat =
        some (Operand.eval ctx.state.vals c.2) :=
    fun hc1 => by
    simp only [cells1] at hc1
    split at hc1 <;> try cases hc1
    obtain ⟨hcold, hdisj⟩ := List.mem_filter.mp hc1
    let a1 := (BitVec.ofNat width (ctx.setting.dataAddr + c.1.1)).toNat
    let a2 := (BitVec.ofNat width (ctx.setting.dataAddr + totalOff)).toNat
    rw [← ctx.hold.cells c hcold]
    dsimp only [loadWord]
    rw [show (ctx.state.mem.writeNat a2 w.bytes _).readable _ _ = ctx.state.mem.readable _ _ from
        rfl,
      Memory.readNat_congr fun i hi => by
        apply Memory.writeNat_bytes_apart
        exact
          (Nat.lt_or_ge (a1 + i) a2).imp_right fun h =>
            Nat.le_of_not_lt fun hlt =>
              disjoint_bytes_ne (dataAddr := ctx.setting.dataAddr) hdisj hi (j := a1 + i - a2)
                (by omega) (by omega)]
  cases hst : storableOperand width ctx.fs w src <;> simp only [cells2, hst] at hc
  · exact hTail hc
  · exact
      (List.mem_cons.mp hc).elim
        (fun e => by simpa [e] using ctx.loadWord_storable (src := src) hwrit hst) hTail

/-- Updating `dst` with a loaded word bounded by `w.bytes` preserves `FrameHold`. -/
private theorem FrameCtx.setRegLoad {width : Nat} (ctx : FrameCtx width) (dst : Nat) {w : Width}
    {value : Word width} (hlt : value.toNat < 2 ^ (8 * w.bytes)) :
    FrameHold width ctx.setting
      { ctx.state with
        pc := ctx.state.pc + 1, vals := setVal ctx.state.vals dst value }
      (ctx.fs.setReg dst none (some w.bytes) none) :=
  ctx.setReg
    { dst, val := value, bound? := some w.bytes, addrOk := fun _ h => (by cases h),
      ptrOk := fun _ _ h => (by cases h),
      boundOk := fun _ hb => by
        cases hb
        exact hlt }

/-- Block domain for `FrameMem.stepInstr`. -/
private def frameDom (width : Nat) : Opt.BlockDomain width FrameState where
  empty := {}
  stepInstr := stepInstr width
  Hold := FrameHold width
  holdEmpty := FrameHold.empty
  labelOf_step := labelOf_stepInstr width
  labelReset := fun _ _ => rfl

/-- Rewriting a `load` instruction preserves step behavior and `FrameHold`. -/
private theorem stepLoad_hold {width : Nat} (bs : Opt.BlockStep (frameDom width)) {dst offset : Nat}
    {w : Width} {addr : Operand Nat} (hInstr : bs.instr = .load dst w addr offset) :
    bs.Preserves := by
  let ctx : FrameCtx width := ⟨bs.setting, bs.state, bs.abs, bs.hold⟩
  have hget := bs.oldAt hInstr
  have hget' := bs.newAt hInstr
  rw [show (frameDom width).stepInstr = stepInstr width from rfl] at hget'
  simp only [stepInstr] at hget'
  cases hres : resolveAddr bs.abs addr offset <;> simp only [hres] at hget'
  · refine bs.ofStep ?_ fun next h => ?_
    · cases hrb : rebasePtr bs.abs addr offset <;> simp only [hrb] at hget' <;>
        rw [step_load bs.setting hget, step_load bs.setting hget']
      rw [ctx.rebasePtr_effectiveAddr hrb]
    · rw [step_load bs.setting hget] at h
      obtain ⟨_, hload, hnext'⟩ := Option.map_eq_some_iff.mp h
      cases hnext'
      exact
        ⟨rfl, by
          simpa only [frameDom, hInstr, stepInstr, hres] using
            ctx.setRegLoad dst (loadWord_toNat_lt hload)⟩
  · rename_i totalOff
    cases hcell : lookupCell bs.abs.cells (totalOff, w) <;> simp only [hcell] at hget'
    · refine bs.ofStep ?_ fun next hnext => ?_
      · cases hroot : rebaseFrame bs.abs totalOff <;> simp only [hroot] at hget' <;>
          rw [step_load bs.setting hget, step_load bs.setting hget']
        rw [ctx.rebase_effectiveAddr hres hroot]
      · rw [step_load bs.setting hget] at hnext
        obtain ⟨_, hload, hnext'⟩ := Option.map_eq_some_iff.mp hnext
        cases hnext'
        have hk := ctx.setRegLoad dst (loadWord_toNat_lt hload)
        refine ⟨rfl, ?_⟩
        simp only [frameDom, hInstr, stepInstr, hres, hcell]
        exact
          ⟨hk.addrs, hk.bound,
            Opt.FactMap.hold_cons
              (by
                rw [← ctx.resolveAddr_eq hres]
                simpa [Operand.eval, setVal] using hload)
              hk.cells,
            hk.ptrOffs⟩
    · rename_i valOp
      refine
        bs.ofSetVal
          (by
            rw [step_load bs.setting hget, ctx.resolveAddr_eq hres,
              bs.hold.cells _ (Opt.FactMap.lookup_mem hcell)]
            rfl)
          (step_mov bs.setting hget') ?_
      simpa only [frameDom, hInstr, stepInstr, hres, hcell] using ctx.stepMov_hold dst valOp

/-- Rewriting a `store` instruction preserves step behavior and `FrameHold`. -/
private theorem stepStore_hold {width : Nat} (bs : Opt.BlockStep (frameDom width)) {offset : Nat}
    {w : Width} {addr src : Operand Nat} (hInstr : bs.instr = .store w addr offset src) :
    bs.Preserves := by
  let ctx : FrameCtx width := ⟨bs.setting, bs.state, bs.abs, bs.hold⟩
  have hget := bs.oldAt hInstr
  have hget' := bs.newAt hInstr
  rw [show (frameDom width).stepInstr = stepInstr width from rfl] at hget'
  simp only [stepInstr] at hget'
  cases hres : resolveAddr bs.abs addr offset <;> simp only [hres] at hget'
  · refine bs.ofStep ?_ fun next h => ?_
    · cases hrb : rebasePtr bs.abs addr offset <;> simp only [hrb] at hget' <;>
        rw [step_store bs.setting hget, step_store bs.setting hget']
      rw [ctx.rebasePtr_effectiveAddr hrb]
    · rw [step_store bs.setting hget] at h
      obtain ⟨_, _, hnext'⟩ := Option.map_eq_some_iff.mp h
      cases hnext'
      exact
        ⟨rfl, by
          simp only [frameDom, hInstr, stepInstr, hres]
          exact ⟨bs.hold.addrs, bs.hold.bound, (fun _ hm => nomatch hm), bs.hold.ptrOffs⟩⟩
  · rename_i totalOff
    refine bs.ofStep ?_ fun next hnext => ?_
    · cases hroot : rebaseFrame bs.abs totalOff <;> simp only [hroot] at hget' <;>
        rw [step_store bs.setting hget, step_store bs.setting hget']
      rw [ctx.rebase_effectiveAddr hres hroot]
    · rw [step_store bs.setting hget] at hnext
      obtain ⟨_, hstore, hnext'⟩ := Option.map_eq_some_iff.mp hnext
      cases hnext'
      rw [ctx.resolveAddr_eq hres] at hstore
      simp only [storeWord] at hstore
      split at hstore <;> cases hstore
      exact
        ⟨rfl, by
          simp only [frameDom, hInstr, stepInstr, hres]
          exact ⟨bs.hold.addrs, bs.hold.bound, ctx.cells_after_store ‹_›, bs.hold.ptrOffs⟩⟩

/-- Rewriting a `bin` instruction preserves step behavior and `FrameHold`. -/
private theorem stepBin_hold {width : Nat} (bs : Opt.BlockStep (frameDom width)) {dst : Nat}
    {op : BinOp} {lhs rhs : Operand Nat} (hInstr : bs.instr = .bin dst op lhs rhs) :
    bs.Preserves := by
  let ctx : FrameCtx width := ⟨bs.setting, bs.state, bs.abs, bs.hold⟩
  have hget := bs.oldAt hInstr
  have hget' := bs.newAt hInstr
  rw [show (frameDom width).stepInstr = stepInstr width from rfl] at hget'
  simp only [stepInstr] at hget'
  cases hsim : simplifyBin width bs.abs op lhs rhs <;> simp only [hsim] at hget'
  · refine bs.ofSetVal (step_bin bs.setting hget) (step_bin bs.setting hget') ?_
    simp only [frameDom, hInstr, stepInstr, hsim]
    refine
      ctx.setReg
        { dst, val := op.eval (Operand.eval bs.state.vals lhs) (Operand.eval bs.state.vals rhs)
          addr? := addAddr bs.abs op lhs rhs
          bound? := binBound width bs.abs op lhs rhs
          ptr? := addPtrOff bs.abs dst op lhs rhs
          addrOk := fun _ ha => by
            cases op <;> try cases ha
            rcases lhs with ls | _ <;> rcases rhs with rs | _ <;> try cases ha
            · obtain ⟨_, hl, rfl⟩ := Option.map_eq_some_iff.mp ha
              simp [ctx, BinOp.eval, Operand.eval, bs.hold.addrs _ (Opt.FactMap.lookup_mem hl),
                ← BitVec.ofNat_add, Nat.add_assoc]
            · obtain ⟨_, hl, rfl⟩ := Option.map_eq_some_iff.mp ha
              simp only [ctx, BinOp.eval, Operand.eval, bs.hold.addrs _ (Opt.FactMap.lookup_mem hl),
                ← BitVec.ofNat_add]
              congr 1
              omega
          boundOk := fun _ hb => ctx.binBound_lt hb
          ptrOk := fun _ _ hp => ctx.addPtrOff_hold hp }
  · rename_i src
    refine
      bs.ofSetVal (step_bin bs.setting hget)
        (by rw [step_mov bs.setting hget', ← ctx.simplifyBin_eval hsim]) ?_
    simp only [frameDom, hInstr, stepInstr, hsim]
    simpa only [ctx, ctx.simplifyBin_eval hsim] using ctx.stepMov_hold dst src

/-- Rewriting a `frameAddr` instruction preserves the step and updates `FrameHold`. -/
private theorem stepFrameAddr_hold {width : Nat} (bs : Opt.BlockStep (frameDom width))
    {dst off : Nat} (hi : bs.instr = .frameAddr dst off) : bs.Preserves := by
  let ctx : FrameCtx width := ⟨bs.setting, bs.state, bs.abs, bs.hold⟩
  have hget := bs.oldAt hi
  have hget' := bs.newAt hi
  rw [show (frameDom width).stepInstr = stepInstr width from rfl] at hget'
  simp only [stepInstr] at hget'
  cases hfind : bs.abs.addrs.find? (·.2 == off) <;> simp only [hfind] at hget'
  · refine bs.ofSetVal (step_frameAddr bs.setting hget) (step_frameAddr bs.setting hget') ?_
    simp only [frameDom, hi, stepInstr, hfind]
    exact
      ctx.setReg
        { dst, val := BitVec.ofNat width (bs.setting.dataAddr + off), addr? := some off,
          boundOk := fun _ h => (by cases h), ptrOk := fun _ _ h => (by cases h),
          addrOk := fun _ ha => by
            cases ha
            rfl }
  · rename_i p
    have hs : bs.state.vals p.1 = BitVec.ofNat width (bs.setting.dataAddr + off) := by
      simpa [show p.2 = off by simpa using List.find?_some hfind] using
        bs.hold.addrs p (List.mem_of_find?_eq_some hfind)
    refine
      bs.ofSetVal (step_frameAddr bs.setting hget)
        (by rw [step_mov bs.setting hget', Operand.eval, hs]) ?_
    simp only [frameDom, hi, stepInstr, hfind]
    simpa [ctx, Operand.eval, hs] using ctx.stepMov_hold dst (.loc p.1)

/-- One instruction rewritten at `bs.abs` takes the exact same `step` when `FrameHold` holds, and
either jumps to a label or leaves `FrameHold` for the updated `FrameState`. -/
private theorem step_stepInstr {width : Nat} (bs : Opt.BlockStep (frameDom width)) :
    bs.Preserves := by
  let ctx : FrameCtx width := ⟨bs.setting, bs.state, bs.abs, bs.hold⟩
  cases hI : bs.instr
  case tick n =>
    refine bs.unchanged (by simp [frameDom, hI, stepInstr]) fun _ _ h => ?_
    rw [step_tick bs.setting (bs.oldAt hI)] at h
    cases h
    simpa only [frameDom, hI, stepInstr] using
      (⟨bs.hold.addrs, bs.hold.bound, bs.hold.cells, bs.hold.ptrOffs⟩ :
        FrameHold width bs.setting
          { bs.state with
            pc := bs.state.pc + 1, cost := bs.state.cost + n }
          bs.abs)
  case mov dst
    src =>
    refine bs.ofSetVal (step_mov bs.setting (bs.oldAt hI)) (step_mov bs.setting (bs.newAt hI)) ?_
    simpa only [frameDom, hI, stepInstr] using ctx.stepMov_hold dst src
  case frameAddr dst off => exact stepFrameAddr_hold bs hI
  case bin dst op lhs rhs => exact stepBin_hold bs hI
  case load dst w addr offset => exact stepLoad_hold bs hI
  case store w addr offset src => exact stepStore_hold bs hI
  case loadIdx dst w a i sc
    o =>
    refine bs.unchanged (by simp [frameDom, hI, stepInstr]) fun _ _ h => ?_
    rw [step_loadIdx bs.setting (bs.oldAt hI)] at h
    obtain ⟨value, hload, hnext'⟩ := Option.map_eq_some_iff.mp h
    cases hnext'
    simpa only [frameDom, hI, stepInstr] using ctx.setRegLoad dst (loadWord_toNat_lt hload)
  case storeIdx w a i sc o
    s =>
    refine bs.unchanged (by simp [frameDom, hI, stepInstr]) fun _ _ h => ?_
    rw [step_storeIdx bs.setting (bs.oldAt hI)] at h
    obtain ⟨_, _, hnext'⟩ := Option.map_eq_some_iff.mp h
    cases hnext'
    simp only [frameDom, hI, stepInstr]
    exact ⟨bs.hold.addrs, bs.hold.bound, (fun _ hm => nomatch hm), bs.hold.ptrOffs⟩
  case label | call | syscall | jmp | jnz | jcmp | ret =>
    exact bs.reset (by simp [frameDom, hI, stepInstr])

/-- Frame memory forwarding and address normalization preserves function behavior. -/
public theorem rewriteCode_keeps (width : Nat) (fn : Fn Nat) :
    Opt.Keeps width fn (Opt.withCode fn (rewriteCode width fn.code)) :=
  (frameDom width).keeps step_stepInstr fn

/-- The verified frame memory pass. -/
@[expose]
public def pass (width : Nat) : Opt.Pass width where
  name := "frame mem"
  run := fun fn => rewriteCode width fn.code
  trust := .proved fun fn => rewriteCode_keeps width fn

end Millipede.Backend.FrameMem
