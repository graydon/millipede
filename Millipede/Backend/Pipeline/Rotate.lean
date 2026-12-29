module

public import Millipede.Backend.LinStep
public import Millipede.Backend.Pipeline.Opt
import Millipede.Backend.Pipeline.FrameMem
import Millipede.Compile.LinTicks

/-!
# Local 32-bit rotate fusion

Within each straight-line basic block on targets of 32 bits or more, this pass tracks slots known
to hold an unsigned 32-bit value (`< 2 ^ 32`) together with shift/or expressions built from them.
Whenever a mask `dst := t & 0xffffffff` follows `t = (x <<< k) ||| (x >>> (32 - k))` (or with the
`bor` operands swapped) for `0 < k < 32` and a tracked 32-bit source `x`, the mask is rewritten to
`dst := rol32 x k`. Downstream dead-definition elimination in register allocation then drops the
intermediate shifts and `or`.

The transformation preserves code length, labels, and ticks, and `rewriteCode_keeps` proves that
every execution runs in lockstep with identical machine state (`vals`, `mem`, `world`, `cost`,
`calls`).
-/

namespace Millipede.Backend.Rotate

open Millipede.Lin
open Millipede.Flat (BinOp)

/-- Symbolic shift/rotate expressions built from a tracked 32-bit slot. -/
public inductive RotExpr where
  /-- `src <<< k`, with `0 < k < 32` and `src < 2 ^ 32` -/
  | shl32 (src : Nat) (k : Nat)
  /-- `(src <<< k) &&& 0xffffffff`, with `0 < k < 32` and `src < 2 ^ 32` -/
  | shl32Mask (src : Nat) (k : Nat)
  /-- `src >>> k`, with `0 < k < 32` and `src < 2 ^ 32` -/
  | shr32 (src : Nat) (k : Nat)
  /-- `(src <<< k) ||| (src >>> (32 - k))`, with `0 < k < 32` and `src < 2 ^ 32` -/
  | borRot (src : Nat) (k : Nat)
  deriving DecidableEq, Repr

/-- The source slot referenced by a tracked `RotExpr`. -/
@[expose]
public def RotExpr.src : RotExpr → Nat
  | .shl32 s _ | .shl32Mask s _ | .shr32 s _ | .borRot s _ => s

/-- Per-block state tracking slots `< 2 ^ 32` and pending shift/or expressions. -/
public structure RotState where
  /-- slots whose word is known below `2 ^ 32` -/
  u32 : List Nat := []
  /-- association list from slots to their tracked shift/or expression -/
  exprs : List (Nat × RotExpr) := []
  deriving Inhabited

/-- Look up a tracked expression for slot `s`. -/
@[expose]
public def lookupExpr (exprs : List (Nat × RotExpr)) (s : Nat) : Option RotExpr :=
  (exprs.find? (·.1 == s)).map (·.2)

/-- Remove every fact mentioning `dst` (as defined slot or as expression source). -/
@[expose]
public def RotState.kill (st : RotState) (dst : Nat) : RotState :=
  { u32 := st.u32.filter (· != dst)
    exprs := st.exprs.filter fun p => p.1 != dst && p.2.src != dst }

/-- Whether an operand is statically known to fit in 32 bits (`< 2 ^ 32`). -/
@[expose]
public def u32Op (st : RotState) : Operand Nat → Bool
  | .imm m => m < 2 ^ 32
  | .loc s => st.u32.contains s

/-- Match `s & 0xffffffff` or `0xffffffff & s`, returning `s`. -/
@[expose]
public def matchLow32 (lhs rhs : Operand Nat) : Option Nat :=
  match lhs, rhs with
  | .loc s, .imm m | .imm m, .loc s => if m == 2 ^ 32 - 1 then some s else none
  | _, _ => none

/-- Match `(s1 | s2)` as a 32-bit shift/rotate pair: when `masked` is `false`, `shl32` paired with
`shr32`; when `masked` is `true`, `shl32Mask` paired with `shr32`. -/
@[expose]
public def matchBorPair (masked : Bool) (st : RotState) (lhs rhs : Operand Nat) :
    Option (Nat × Nat) :=
  match lhs, rhs with
  | .loc a, .loc b =>
    match masked, lookupExpr st.exprs a, lookupExpr st.exprs b with
    | false, some (.shl32 x k1), some (.shr32 x' k2) | false, some (.shr32 x' k2),
      some (.shl32 x k1) | true, some (.shl32Mask x k1), some (.shr32 x' k2) | true,
      some (.shr32 x' k2), some (.shl32Mask x k1) =>
      if x == x' && 0 < k1 && k1 < 32 && k1 + k2 == 32 then some (x, k1) else none
    | _, _, _ => none
  | _, _ => none

/-- Match an expression `(s1 | s2)` as a 32-bit rotate of some `x` left by `k`. -/
public abbrev matchBorRot (st : RotState) (lhs rhs : Operand Nat) : Option (Nat × Nat) :=
  matchBorPair false st lhs rhs

/-- Whether a `bin` instruction's output fits in 32 bits under `st`. -/
@[expose]
public def binIsU32 (width : Nat) (st : RotState) (op : BinOp) (lhs rhs : Operand Nat) : Bool :=
  match op with
  | .rol32 | .eq | .ne | .ult | .ule | .slt | .sle => true
  | .band => u32Op st lhs || u32Op st rhs
  | .bor | .bxor => u32Op st lhs && u32Op st rhs
  | .shr =>
    match rhs with
    | .imm k => (width ≤ 64 && k < width && width - 32 ≤ k) || u32Op st lhs
    | .loc _ => u32Op st lhs
  | _ => false

/-- Symbolic expression produced by `bin dst op lhs rhs`, if it begins or joins a rotate. -/
@[expose]
public def binExpr (st : RotState) (dst : Nat) (op : BinOp) (lhs rhs : Operand Nat) :
    Option RotExpr :=
  match op, lhs, rhs with
  | .shl, .loc x, .imm k =>
    if 0 < k && k < 32 && st.u32.contains x && dst != x then some (.shl32 x k) else none
  | .shr, .loc x, .imm k =>
    if 0 < k && k < 32 && st.u32.contains x && dst != x then some (.shr32 x k) else none
  | .band, _, _ =>
    (matchLow32 lhs rhs).bind fun s =>
      match lookupExpr st.exprs s with
      | some (.shl32 x k) => if dst != x then some (.shl32Mask x k) else none
      | _ => none
  | .bor, _, _ =>
    match matchBorRot st lhs rhs with
    | some (x, k) => if dst != x then some (.borRot x k) else none
    | none => none
  | _, _, _ => none

/-- Match a 32-bit rotate: `t & 0xffffffff` of `borRot`, or `shl32Mask | shr32`. -/
@[expose]
public def matchRot (st : RotState) (op : BinOp) (lhs rhs : Operand Nat) : Option (Nat × Nat) :=
  match op with
  | .band =>
    (matchLow32 lhs rhs).bind fun s =>
      match lookupExpr st.exprs s with
      | some (.borRot x k) => some (x, k)
      | _ => none
  | .bor => matchBorPair true st lhs rhs
  | _ => none

/-- Rewrite one instruction under `st` (when `32 ≤ width`) and produce the next `RotState`. -/
@[expose]
public def stepInstr (width : Nat) (st : RotState) (instr : Instr Nat) : Instr Nat × RotState :=
  match instr with
  | .tick _ | .store .. | .storeIdx .. => (instr, st)
  | .label _ | .call .. | .syscall .. | .jmp _ | .jnz .. | .jcmp .. | .ret _ => (instr, {})
  | .frameAddr dst _ => (instr, st.kill dst)
  | .load dst w _ _ | .loadIdx dst w _ _ _ _ =>
    let st1 := st.kill dst
    (instr, { u32 := if w.bytes ≤ 4 then dst :: st1.u32 else st1.u32, exprs := st1.exprs })
  | .mov dst src =>
    let isU32 := u32Op st src
    let st1 := st.kill dst
    (instr, { u32 := if isU32 then dst :: st1.u32 else st1.u32, exprs := st1.exprs })
  | .bin dst op lhs rhs =>
    match matchRot st op lhs rhs with
    | some (x, k) =>
      let st1 := st.kill dst
      (.bin dst .rol32 (.loc x) (.imm k), { u32 := dst :: st1.u32, exprs := st1.exprs })
    | none =>
      let isU32 := binIsU32 width st op lhs rhs
      let newE := binExpr st dst op lhs rhs
      let st1 := st.kill dst
      (instr,
        { u32 := if isU32 then dst :: st1.u32 else st1.u32
          exprs :=
            match newE with
            | some e => (dst, e) :: st1.exprs
            | none => st1.exprs })

/-- Rewrite code forward from `st`, returning the rewritten instructions. -/
@[expose]
public def rewriteFrom (width : Nat) (st : RotState) (code : List (Instr Nat)) : List (Instr Nat) :=
  Opt.forwardRewrite (stepInstr width) st code

/-- Run local 32-bit rotate fusion when target words are at least 32 bits wide. -/
@[expose]
public def rewriteCode (width : Nat) (code : List (Instr Nat)) : List (Instr Nat) :=
  if 32 ≤ width then rewriteFrom width {} code else code

/-- The `RotState` computed at instruction index `pc` starting from `st`. -/
@[expose]
public def stateAt (width : Nat) (st : RotState) (code : List (Instr Nat)) (pc : Nat) : RotState :=
  Opt.forwardStateAt (stepInstr width) st code pc

/-! ## Code structure lemmas -/

/-- `stepInstr` preserves `labelOf` on every instruction. -/
public theorem labelOf_stepInstr (width : Nat) (st : RotState) (instr : Instr Nat) :
    labelOf (stepInstr width st instr).1 = labelOf instr := by
  cases instr <;> simp only [stepInstr] <;>
    first
    | rfl
    | (split <;> rfl)

/-- `rewriteFrom` preserves the instruction count of `code`. -/
public theorem rewriteFrom_length (width : Nat) (st : RotState) (code : List (Instr Nat)) :
    (rewriteFrom width st code).length = code.length :=
  Opt.forwardRewrite_length (stepInstr width) st code

/-- Each entry of `rewriteFrom` is the instruction rewritten at `stateAt`. -/
public theorem rewriteFrom_get (width : Nat) (st : RotState) (pos : Opt.CodeAt) :
    (rewriteFrom width st pos.code)[pos.pc]? =
      some (stepInstr width (stateAt width st pos.code pos.pc) pos.instr).1 :=
  Opt.forwardRewrite_get (stepInstr width) st pos

/-- `rewriteFrom` preserves the label map of `code`. -/
public theorem rewriteFrom_labels (width : Nat) (st : RotState) (code : List (Instr Nat)) :
    (rewriteFrom width st code).map labelOf = code.map labelOf :=
  Opt.forwardRewrite_labels (stepInstr width) (labelOf_stepInstr width) st code

/-- `rewriteFrom` preserves `findLabel` for every label. -/
public theorem rewriteFrom_findLabel (width : Nat) (st : RotState) (code : List (Instr Nat))
    (l : Nat) : findLabel (rewriteFrom width st code) l = findLabel code l :=
  findLabel_congr (rewriteFrom_labels width st code) l

/-- `stateAt` advances across one instruction using `stepInstr`. -/
public theorem stateAt_succ (width : Nat) (st : RotState) (pos : Opt.CodeAt) :
    stateAt width st pos.code (pos.pc + 1) =
      (stepInstr width (stateAt width st pos.code pos.pc) pos.instr).2 :=
  Opt.forwardStateAt_succ (stepInstr width) st pos

/-! ## Simulation -/

/-- A pair returned by `lookupExpr` belongs to the expression association list. -/
private theorem lookupExpr_mem {exprs : List (Nat × RotExpr)} {s : Nat} {e : RotExpr}
    (h : lookupExpr exprs s = some e) : (s, e) ∈ exprs := by
  simp only [lookupExpr, Option.map_eq_some_iff] at h
  obtain ⟨entry, hfind, he⟩ := h
  cases entry with
  | mk s' e' =>
    have hs : s' = s := by simpa using List.find?_some hfind
    have hp : (s', e') = (s, e) := Prod.ext hs he
    rw [← hp]
    exact List.mem_of_find?_eq_some hfind

/-- When a tracked `RotExpr` holds of `val` under `vals`. -/
@[expose]
public def RotExpr.Holds {width : Nat} (vals : Nat → Word width) (val : Word width) : RotExpr → Prop
  | .shl32 x k => 0 < k ∧ k < 32 ∧ (vals x).toNat < 2 ^ 32 ∧ val = vals x <<< k
  | .shl32Mask x k =>
    0 < k ∧
      k < 32 ∧ (vals x).toNat < 2 ^ 32 ∧ val = (vals x <<< k) &&& BitVec.ofNat width (2 ^ 32 - 1)
  | .shr32 x k => 0 < k ∧ k < 32 ∧ (vals x).toNat < 2 ^ 32 ∧ val = vals x >>> k
  | .borRot x k =>
    0 < k ∧ k < 32 ∧ (vals x).toNat < 2 ^ 32 ∧ val = (vals x <<< k) ||| (vals x >>> (32 - k))

/-- Block invariant stating that every `u32` slot fits in 32 bits and every tracked expression in
`exprs` holds. This is proof-only evidence. -/
public structure RotHold (width : Nat) (vals : Nat → Word width) (st : RotState) : Prop where
  /-- target word width is at least 32 bits -/
  w32 : 32 ≤ width
  /-- every tracked `u32` slot holds a word below `2 ^ 32` -/
  u32 : ∀ s ∈ st.u32, (vals s).toNat < 2 ^ 32
  /-- every tracked expression in `exprs` evaluates to its slot's word -/
  exprs : ∀ p ∈ st.exprs, p.2.Holds vals (vals p.1)

/-- Valuation and `RotState` paired with a `RotHold` proof. This is a mix: `vals` and `st` are
data, and `hold` is a proof. -/
private structure RotCtx (width : Nat) where
  /-- current slot valuation -/
  vals : Nat → Word width
  /-- tracked rotate analysis state -/
  st : RotState
  /-- `st` holds under `vals` -/
  hold : RotHold width vals st

/-- Valid 32-bit rotate shift amount `k` on a target of at least 32 bits. This is a mix: `k` is
data, and `w32`, `pos`, `lt32` are proofs. -/
private structure RotShift (width : Nat) where
  /-- shift amount in bits -/
  k : Nat
  /-- target word width is at least 32 bits -/
  w32 : 32 ≤ width
  /-- shift amount is nonzero -/
  pos : 0 < k
  /-- shift amount is below 32 -/
  lt32 : k < 32

/-- Updating another slot leaves `vals s` unchanged. -/
private theorem setVal_ne {width : Nat} (vals : Nat → Word width) {dst s : Nat} (v : Word width)
    (h : s ≠ dst) : setVal vals dst v s = vals s :=
  ite_eq_right h

/-- The empty `RotState` holds at every valuation when `32 ≤ width`. -/
public theorem RotHold.empty {width : Nat} (h32 : 32 ≤ width) (vals : Nat → Word width) :
    RotHold width vals {} :=
  ⟨h32, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩

/-- Writing `dst` preserves `RotHold` after killing facts mentioning `dst`. -/
public theorem RotHold.kill {width : Nat} {vals : Nat → Word width} {st : RotState}
    (hold : RotHold width vals st) (dst : Nat) (v : Word width) :
    RotHold width (setVal vals dst v) (st.kill dst) := by
  refine ⟨hold.w32, fun s hs => ?_, fun p hp => ?_⟩
  · simp only [RotState.kill, List.mem_filter, bne_iff_ne] at hs
    rw [setVal_ne vals v hs.2]
    exact hold.u32 s hs.1
  · simp only [RotState.kill, List.mem_filter, Bool.and_eq_true, bne_iff_ne] at hp
    rw [setVal_ne vals v hp.2.1]
    cases he : p.2 <;> simp only [RotExpr.src, he] at hp <;>
      simpa only [he, RotExpr.Holds, setVal_ne vals v hp.2.2] using hold.exprs p hp.1

/-- Any operand accepted by `u32Op` evaluates below `2 ^ 32`. -/
private theorem RotCtx.u32Op_lt {width : Nat} (ctx : RotCtx width) {op : Operand Nat}
    (h : u32Op ctx.st op = true) : (Operand.eval ctx.vals op).toNat < 2 ^ 32 := by
  cases op with
  | imm m =>
    simp only [u32Op, decide_eq_true_eq] at h
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) h
  | loc s => exact ctx.hold.u32 s (by simpa [u32Op] using h)

/-- A natural number below 32 converts to `Word width` without wrapping when `32 ≤ width`. -/
private theorem bv_ofNat_toNat_lt {width k : Nat} (h32 : 32 ≤ width) (hk : k < 32) :
    (BitVec.ofNat width k).toNat = k := by
  have hk_pow : k < 2 ^ width :=
    Nat.lt_of_lt_of_le hk
      (Nat.le_trans (by decide : 32 ≤ 2 ^ 32) (Nat.pow_le_pow_right (by decide) h32))
  simp [Nat.mod_eq_of_lt hk_pow]

/-- Masking `(vx <<< k) ||| (vx >>> (32 - k))` to 32 bits equals `rol32 vx k`. -/
private theorem borRot_eq {width : Nat} (sh : RotShift width) {vx : Word width}
    (hvx : vx.toNat < 2 ^ 32) :
    ((vx <<< sh.k) ||| (vx >>> (32 - sh.k))) &&& BitVec.ofNat width (2 ^ 32 - 1) =
      BinOp.eval .rol32 vx (BitVec.ofNat width sh.k) := by
  have hk_val : (BitVec.ofNat width sh.k).toNat % 32 = sh.k := by
    rw [bv_ofNat_toNat_lt sh.w32 sh.lt32, Nat.mod_eq_of_lt sh.lt32]
  have hzero : ∀ j, 32 ≤ j → vx.toNat.testBit j = false := fun j hj =>
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hvx (Nat.pow_le_pow_right (by decide) hj))
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat, BinOp.eval, hk_val, Nat.mod_eq_of_lt hvx,
    Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, hi,
    Nat.testBit_two_pow_sub_one]
  dsimp only [BitVec.getLsbD]
  have hk0 := sh.pos
  have hk32 := sh.lt32
  by_cases hi32 : i < 32
  · by_cases hik : sh.k ≤ i
    · have h1 : ¬i < sh.k := by omega
      have hz := hzero (32 - sh.k + i) (by omega)
      simp [hi32, hik, h1, hz]
    · have h1 : i < sh.k := by omega
      simp [hi32, hik, h1, Nat.add_comm]
  · have hz := hzero (32 - sh.k + i) (by omega)
    simp [hi32, hz]

/-- Combining the masked left shift with the right shift equals `rol32 vx k`. -/
private theorem borRotMask_eq {width : Nat} (sh : RotShift width) {vx : Word width}
    (hvx : vx.toNat < 2 ^ 32) :
    (((vx <<< sh.k) &&& BitVec.ofNat width (2 ^ 32 - 1)) ||| (vx >>> (32 - sh.k))) =
      BinOp.eval .rol32 vx (BitVec.ofNat width sh.k) := by
  rw [← borRot_eq sh hvx]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_ofNat,
    BitVec.getLsbD_ushiftRight, Nat.testBit_two_pow_sub_one, hi, decide_true, Bool.true_and]
  have hk0 := sh.pos
  have hk32 := sh.lt32
  by_cases hi32 : i < 32
  · simp [hi32]
  · simp only [hi32, decide_false, Bool.false_or, Bool.and_false, BitVec.getLsbD]
    exact
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hvx (Nat.pow_le_pow_right (by decide) (by omega)))

/-- Any binary operation accepted by `binIsU32` produces a word below `2 ^ 32`. -/
private theorem RotCtx.binIsU32_lt {width : Nat} (ctx : RotCtx width) {op : BinOp}
    {lhs rhs : Operand Nat} (h : binIsU32 width ctx.st op lhs rhs = true) :
    (op.eval (Operand.eval ctx.vals lhs) (Operand.eval ctx.vals rhs)).toNat < 2 ^ 32 := by
  have zero_lt : (0 : Word width).toNat < 2 ^ 32 := by simp
  have one_lt : (1 : Word width).toNat < 2 ^ 32 := by
    simp
    exact Nat.lt_of_le_of_lt (Nat.mod_le 1 _) (by decide)
  cases op <;> simp only [binIsU32] at h <;> try cases h
  · rcases Bool.or_eq_true_iff.mp h with hl | hr
    · exact Nat.lt_of_le_of_lt Nat.and_le_left (ctx.u32Op_lt hl)
    · exact Nat.lt_of_le_of_lt Nat.and_le_right (ctx.u32Op_lt hr)
  · obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h
    exact Nat.or_lt_two_pow (ctx.u32Op_lt hl) (ctx.u32Op_lt hr)
  · obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h
    exact Nat.xor_lt_two_pow (ctx.u32Op_lt hl) (ctx.u32Op_lt hr)
  · cases rhs with
    | loc _ =>
      simp only [BinOp.eval, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (ctx.u32Op_lt h)
    | imm k =>
      rcases Bool.or_eq_true_iff.mp h with hk | hl
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
        obtain ⟨⟨_, hklt⟩, hkge⟩ := hk
        have h32 := ctx.hold.w32
        have hkmod : (k % 2 ^ width) % width = k := by
          rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hklt (Nat.le_of_lt Nat.lt_two_pow_self)),
            Nat.mod_eq_of_lt hklt]
        simp only [BinOp.eval, Operand.eval, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, hkmod,
          Nat.shiftRight_eq_div_pow]
        have hdiv : (Operand.eval ctx.vals lhs).toNat / 2 ^ k < 2 ^ (width - k) := by
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k), ← Nat.pow_add,
            Nat.sub_add_cancel (by omega)]
          exact (Operand.eval ctx.vals lhs).isLt
        exact Nat.lt_of_lt_of_le hdiv (Nat.pow_le_pow_right (by decide) (by omega))
      · simp only [BinOp.eval, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (ctx.u32Op_lt hl)
  all_goals
    try (
        simp only [BinOp.eval]
        split <;>
          first
          | exact zero_lt
          | exact one_lt)
  · simp only [BinOp.eval, BitVec.toNat_ofNat]
    refine Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Nat.or_lt_two_pow (Nat.mod_lt _ (by decide)) ?_)
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.mod_lt _ (by decide))

/-- `matchLow32` extracts the slot masked with `2 ^ 32 - 1`. -/
private theorem matchLow32_eval {width : Nat} (vals : Nat → Word width) {lhs rhs : Operand Nat}
    {s : Nat} (hm : matchLow32 lhs rhs = some s) :
    BinOp.eval .band (Operand.eval vals lhs) (Operand.eval vals rhs) =
      vals s &&& BitVec.ofNat width (2 ^ 32 - 1) := by
  rcases lhs with ls | lv <;> rcases rhs with rs | rv <;> simp only [matchLow32] at hm <;>
    try cases hm
  all_goals
    split at hm <;> cases hm
    obtain rfl := beq_iff_eq.mp ‹_›
    simp only [BinOp.eval, Operand.eval]
    try exact BitVec.and_comm _ _

/-- `matchBorPair` implies the bitwise `or` matches the corresponding 32-bit shift pair. -/
private theorem RotCtx.matchBorPair_eval {width x k : Nat} (ctx : RotCtx width) {masked : Bool}
    {lhs rhs : Operand Nat} (hm : matchBorPair masked ctx.st lhs rhs = some (x, k)) :
    0 < k ∧
      k < 32 ∧
      (ctx.vals x).toNat < 2 ^ 32 ∧
      BinOp.eval .bor (Operand.eval ctx.vals lhs) (Operand.eval ctx.vals rhs) =
        (if masked then (ctx.vals x <<< k) &&& BitVec.ofNat width (2 ^ 32 - 1)
          else ctx.vals x <<< k) |||
          (ctx.vals x >>> (32 - k)) := by
  rcases lhs with a | _ <;> rcases rhs with b | _ <;> simp only [matchBorPair] at hm <;>
    try cases hm
  cases ha : lookupExpr ctx.st.exprs a <;> cases hb : lookupExpr ctx.st.exprs b <;>
    simp only [ha, hb] at hm <;>
    try cases hm
  rename_i ea eb
  cases masked <;> cases ea <;> cases eb <;> simp only at hm <;> try cases hm
  all_goals
    rename_i x1 k1 x2 k2
    split at hm <;> cases hm
    rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    obtain ⟨hc1, hsum⟩ := hc
    obtain ⟨⟨rfl, hk0⟩, hk32⟩ := hc1
    have haH := ctx.hold.exprs _ (lookupExpr_mem ha)
    have hbH := ctx.hold.exprs _ (lookupExpr_mem hb)
    have hva := haH.2.2.2
    have hvb := hbH.2.2.2
    refine ⟨hk0, hk32, haH.2.2.1, ?_⟩
    simp only [BinOp.eval, Operand.eval]
    first
    | ( rw [show k2 = 32 - k by omega] at hvb
        rw [hva, hvb]
        simp)
    | ( rw [show k1 = 32 - k by omega] at hva
        rw [hva, hvb, BitVec.or_comm]
        simp)

/-- Any expression returned by `binExpr` holds of the computed binary operation result. -/
private theorem RotCtx.binExpr_holds {width dst : Nat} (ctx : RotCtx width) {op : BinOp}
    {lhs rhs : Operand Nat} {e : RotExpr} (he : binExpr ctx.st dst op lhs rhs = some e) :
    e.Holds (setVal ctx.vals dst (op.eval (Operand.eval ctx.vals lhs) (Operand.eval ctx.vals rhs)))
      (op.eval (Operand.eval ctx.vals lhs) (Operand.eval ctx.vals rhs)) := by
  have h32 := ctx.hold.w32
  cases op <;> simp only [binExpr] at he <;> try cases he
  · obtain ⟨s, hm, hl⟩ := Option.bind_eq_some_iff.mp he
    cases hlk : lookupExpr ctx.st.exprs s <;> simp only [hlk] at hl <;> try cases hl
    rename_i es
    cases es <;> simp only at hl <;> try cases hl
    split at hl <;> cases hl
    rename_i x k hne
    simp only [bne_iff_ne] at hne
    have hH := ctx.hold.exprs _ (lookupExpr_mem hlk)
    exact
      ⟨hH.1, hH.2.1, by simpa [setVal_ne ctx.vals _ hne.symm] using hH.2.2.1, by
        rw [matchLow32_eval ctx.vals hm, hH.2.2.2, setVal_ne ctx.vals _ hne.symm]⟩
  · cases hm : matchBorPair false ctx.st lhs rhs <;> simp only [matchBorRot, hm] at he <;>
      try cases he
    rename_i p
    split at he <;> cases he
    rename_i hne
    simp only [bne_iff_ne] at hne
    have hM := ctx.matchBorPair_eval hm
    exact
      ⟨hM.1, hM.2.1, by simpa [setVal_ne ctx.vals _ hne.symm] using hM.2.2.1, by
        simpa [setVal_ne ctx.vals _ hne.symm] using hM.2.2.2⟩
  all_goals
    cases lhs with
    | imm _ => cases he
    | loc x =>
      cases rhs with
      | loc _ => cases he
      | imm
        k =>
        simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, bne_iff_ne] at he
        split at he <;> cases he
        rename_i hc
        obtain ⟨hc1, hne⟩ := hc
        obtain ⟨⟨hk0, hk32⟩, hx⟩ := hc1
        have hk_mod : (BitVec.ofNat width k).toNat % width = k := by
          rw [bv_ofNat_toNat_lt h32 hk32, Nat.mod_eq_of_lt (by omega)]
        simp only [RotExpr.Holds, setVal_ne ctx.vals _ hne.symm, BinOp.eval, Operand.eval, hk_mod]
        exact ⟨hk0, hk32, ctx.hold.u32 _ hx, trivial⟩

/-- Parameters for updating `RotState` after writing slot `dst`. This is data. -/
private structure U32Update (width : Nat) where
  /-- destination slot written -/
  dst : Nat
  /-- word written to `dst` -/
  val : Word width
  /-- whether `val` is statically known below `2 ^ 32` -/
  isU32 : Bool

/-- Updating `dst` with a word conditionally recorded as `u32` preserves `RotHold`. -/
private theorem RotCtx.pushU32 {width : Nat} (ctx : RotCtx width) (upd : U32Update width)
    (hv : upd.isU32 = true → upd.val.toNat < 2 ^ 32) :
    RotHold width (setVal ctx.vals upd.dst upd.val)
      { u32 := if upd.isU32 then upd.dst :: (ctx.st.kill upd.dst).u32 else (ctx.st.kill upd.dst).u32
        exprs := (ctx.st.kill upd.dst).exprs } := by
  have hk := ctx.hold.kill upd.dst upd.val
  refine ⟨hk.w32, fun s hs => ?_, hk.exprs⟩
  cases hu : upd.isU32 <;> simp only [hu, Bool.false_eq_true, ↓reduceIte] at hs
  · exact hk.u32 s hs
  · rcases List.mem_cons.mp hs with rfl | hs'
    · simp only [setVal, ↓reduceIte]
      exact hv hu
    · exact hk.u32 s hs'

/-- Any load of width at most 4 bytes produces a word below `2 ^ 32`. -/
private theorem loadWord_u32_of_bytes {width addr : Nat} {mem : Memory} {w : Flat.Width}
    {v : Word width} (hw : loadWord width mem w.bytes addr = some v) (hb : w.bytes ≤ 4) :
    v.toNat < 2 ^ 32 :=
  Nat.lt_of_lt_of_le (FrameMem.loadWord_toNat_lt hw) (Nat.pow_le_pow_right (by decide) (by omega))

/-- Any binary operation matched by `matchRot` evaluates to `rol32 x k`. -/
private theorem RotCtx.matchRot_eval {width x k : Nat} (ctx : RotCtx width) {op : BinOp}
    {lhs rhs : Operand Nat} (hrot : matchRot ctx.st op lhs rhs = some (x, k)) :
    BinOp.eval op (Operand.eval ctx.vals lhs) (Operand.eval ctx.vals rhs) =
      BinOp.eval .rol32 (Operand.eval ctx.vals (.loc x)) (Operand.eval ctx.vals (.imm k)) := by
  cases op <;> simp only [matchRot] at hrot <;> try cases hrot
  · obtain ⟨s, hm, hl⟩ := Option.bind_eq_some_iff.mp hrot
    split at hl <;> cases hl
    rename_i he
    have hH := ctx.hold.exprs _ (lookupExpr_mem he)
    rw [matchLow32_eval ctx.vals hm, hH.2.2.2]
    exact borRot_eq ⟨k, ctx.hold.w32, hH.1, hH.2.1⟩ hH.2.2.1
  · have hM := ctx.matchBorPair_eval hrot
    simpa [Operand.eval] using
      hM.2.2.2.trans (borRotMask_eq ⟨k, ctx.hold.w32, hM.1, hM.2.1⟩ hM.2.2.1)

/-- Context for proving one rewritten instruction preserves `step` and `RotHold`. This is a mix:
`setting`, `code`, `state`, `st`, and `instr` are data, while `hold`, `atOld`, and `atNew` are
proofs. -/
private structure RotStep (width : Nat) where
  /-- execution setting -/
  setting : Setting Nat width
  /-- original instruction list -/
  code : List (Instr Nat)
  /-- machine state before the instruction -/
  state : State Nat width
  /-- tracked rotate analysis state before the instruction -/
  st : RotState
  /-- instruction at `state.pc` -/
  instr : Instr Nat
  /-- `st` holds at `state.vals` -/
  hold : RotHold width state.vals st
  /-- `instr` sits at `state.pc` in `code` -/
  atOld : code[state.pc]? = some instr
  /-- the rewritten instruction sits at `state.pc` in `rewriteFrom width {} code` -/
  atNew : (rewriteFrom width {} code)[state.pc]? = some (stepInstr width st instr).1

/-- Rewriting a `bin` instruction preserves step behavior and `RotHold`. -/
private theorem step_stepInstr_bin {width : Nat} (rs : RotStep width) {dst : Nat} {op : BinOp}
    {lhs rhs : Operand Nat} (hInstr : rs.instr = .bin dst op lhs rhs) :
    Opt.StepPreserves (fun s k => RotHold width s.vals k) rs.setting rs.code
      (rewriteFrom width {} rs.code) rs.state (stepInstr width rs.st rs.instr).2 := by
  have hget := rs.atOld
  have hget' := rs.atNew
  rw [hInstr] at hget hget' ⊢
  let ctx : RotCtx width := ⟨rs.state.vals, rs.st, rs.hold⟩
  simp only [Opt.StepPreserves, stepInstr] at hget' ⊢
  cases hrot : matchRot rs.st op lhs rhs with
  | some p =>
    simp only [hrot] at hget' ⊢
    rw [step_bin rs.setting hget, step_bin rs.setting hget', ctx.matchRot_eval hrot]
    refine ⟨rfl, fun next hnext => ?_⟩
    cases hnext
    exact
      .inr
        ⟨rfl, by
          simpa only [ctx, ↓reduceIte] using
            ctx.pushU32
              ⟨dst,
                BinOp.rol32.eval (Operand.eval rs.state.vals (.loc p.1))
                  (Operand.eval rs.state.vals (.imm p.2)),
                true⟩
              fun _ =>
              ctx.binIsU32_lt (by rfl : binIsU32 width rs.st .rol32 (.loc p.1) (.imm p.2) = true)⟩
  | none =>
    simp only [hrot] at hget' ⊢
    rw [step_bin rs.setting hget, step_bin rs.setting hget']
    refine ⟨rfl, fun next hnext => ?_⟩
    cases hnext
    have hk :=
      ctx.pushU32
        ⟨dst, op.eval (Operand.eval rs.state.vals lhs) (Operand.eval rs.state.vals rhs),
          binIsU32 width rs.st op lhs rhs⟩
        ctx.binIsU32_lt
    refine .inr ⟨rfl, hk.w32, by simpa using hk.u32, fun p hp => ?_⟩
    dsimp only at hp
    cases hb : binExpr rs.st dst op lhs rhs <;> simp only [hb] at hp
    · exact hk.exprs p hp
    · rcases List.mem_cons.mp hp with rfl | hp'
      · simpa only [setVal, ↓reduceIte] using ctx.binExpr_holds hb
      · exact hk.exprs p hp'

/-- Rewriting a `load` or `loadIdx` instruction preserves step behavior and `RotHold`. -/
private theorem step_stepInstr_load {width : Nat} (rs : RotStep width)
    (hInstr :
      match rs.instr with
      | .load .. | .loadIdx .. => True
      | _ => False) :
    Opt.StepPreserves (fun s k => RotHold width s.vals k) rs.setting rs.code
      (rewriteFrom width {} rs.code) rs.state (stepInstr width rs.st rs.instr).2 := by
  have hlabels := rewriteFrom_findLabel width {} rs.code
  have hget := rs.atOld
  have hget' := rs.atNew
  let sp : Opt.StepPair width := ⟨rs.setting, rs.code, rewriteFrom width {} rs.code, rs.state⟩
  let ctx : RotCtx width := ⟨rs.state.vals, rs.st, rs.hold⟩
  cases hI : rs.instr with
  | load dst w a o
  | loadIdx dst w a i sc o =>
    rw [hI] at hget hget'
    exact
      Opt.step_unchanged_keep sp (Opt.SameStep.of_gets hlabels hget hget') fun _ _ h => by
        first
        | rw [step_load rs.setting hget] at h
        | rw [step_loadIdx rs.setting hget] at h
        obtain ⟨wval, hw, h⟩ := Option.map_eq_some_iff.mp h
        cases h
        simp only [stepInstr]
        simpa only [ctx, decide_eq_true_eq] using
          ctx.pushU32 ⟨dst, wval, decide (w.bytes ≤ 4)⟩ fun hb =>
            loadWord_u32_of_bytes hw (of_decide_eq_true hb)
  | _ =>
    rw [hI] at hInstr
    exact False.elim hInstr

/-- One instruction rewritten at `rs.st` takes the exact same `step` when `RotHold` holds, and
either jumps to a label or leaves `RotHold` for the updated `RotState`. -/
private theorem step_stepInstr {width : Nat} (rs : RotStep width) :
    Opt.StepPreserves (fun s k => RotHold width s.vals k) rs.setting rs.code
      (rewriteFrom width {} rs.code) rs.state (stepInstr width rs.st rs.instr).2 := by
  have hlabels := rewriteFrom_findLabel width {} rs.code
  have hget := rs.atOld
  have hget' := rs.atNew
  let sp : Opt.StepPair width := ⟨rs.setting, rs.code, rewriteFrom width {} rs.code, rs.state⟩
  let ctx : RotCtx width := ⟨rs.state.vals, rs.st, rs.hold⟩
  cases hI : rs.instr with
  | frameAddr dst _ =>
    rw [hI] at hget hget'
    exact
      Opt.step_unchanged_keep sp (Opt.SameStep.of_gets hlabels hget hget') fun next _ h => by
        rw [step_frameAddr rs.setting hget] at h
        cases h
        exact rs.hold.kill dst _
  | mov dst src =>
    rw [hI] at hget hget'
    simp only [Opt.StepPreserves, stepInstr] at hget' ⊢
    rw [step_mov rs.setting hget, step_mov rs.setting hget']
    refine ⟨rfl, fun _ h => ?_⟩
    cases h
    exact .inr ⟨rfl, ctx.pushU32 ⟨dst, _, u32Op rs.st src⟩ ctx.u32Op_lt⟩
  | bin dst op lhs rhs =>
    rw [← hI]
    exact step_stepInstr_bin rs hI
  | load dst w a o
  | loadIdx dst w a i sc o =>
    rw [← hI]
    exact
      step_stepInstr_load rs
        (by
          rw [hI]
          trivial)
  | tick _ =>
    rw [hI] at hget hget'
    exact
      Opt.step_unchanged_keep sp (Opt.SameStep.of_gets hlabels hget hget') fun _ _ h => by
        rw [step_tick rs.setting hget] at h
        cases h
        exact rs.hold
  | store w a o s
  | storeIdx w a i sc o s =>
    rw [hI] at hget hget'
    exact
      Opt.step_unchanged_keep sp (Opt.SameStep.of_gets hlabels hget hget') fun _ _ h => by
        first
        | rw [step_store rs.setting hget] at h
        | rw [step_storeIdx rs.setting hget] at h
        obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
        cases h
        exact rs.hold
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
        RotHold.empty rs.hold.w32 _

/-- The active `RotState` before `pc`, resetting to empty at any label. -/
@[expose]
public def activeState (width : Nat) (code : List (Instr Nat)) (pc : Nat) : RotState :=
  Opt.forwardActiveState {} (stepInstr width) code pc

/-- Forward simulation bundle for `Rotate.stepInstr`. -/
private def rotSim (width : Nat) (h32 : 32 ≤ width) : Opt.ForwardSim width RotState where
  pass := { empty := {}, stepInstr := stepInstr width }
  Hold := fun _ st k => RotHold width st.vals k
  holdEmpty := fun _ st => RotHold.empty h32 st.vals
  labelReset := fun _ _ => rfl

/-- Multi-step lockstep simulation for `rewriteFrom` when `32 ≤ width`. -/
public theorem runSteps_rewriteFrom {width : Nat} (h32 : 32 ≤ width) (setting : Setting Nat width)
    (code : List (Instr Nat)) :
    ∀ (steps : Nat) (state : State Nat width) (cfg : Config Nat width),
      RotHold width state.vals (activeState width code state.pc) →
        runSteps setting code steps (.running state) = some cfg →
        runSteps setting (rewriteFrom width {} code) steps (.running state) = some cfg :=
  Opt.runSteps_forwardRewrite (rotSim width h32) setting code fun state k instr hold hget hget' =>
    step_stepInstr ⟨setting, code, state, k, instr, hold, hget, hget'⟩

/-- Local 32-bit rotate fusion preserves function behavior. -/
public theorem rewriteCode_keeps (width : Nat) (fn : Fn Nat) :
    Opt.Keeps width fn (Opt.withCode fn (rewriteCode width fn.code)) := by
  by_cases h32 : 32 ≤ width
  · simp only [rewriteCode, h32, ↓reduceIte]
    exact
      Opt.forwardRewrite_keeps (rotSim width h32)
        (fun setting code state k instr hold hget hget' =>
          step_stepInstr ⟨setting, code, state, k, instr, hold, hget, hget'⟩)
        fn
  · simp only [rewriteCode, h32, ↓reduceIte]
    exact Opt.Keeps.refl width fn

/-- The verified optimiser pass that fuses local 32-bit shift/or/mask sequences into `rol32`. -/
@[expose]
public def pass (width : Nat) : Opt.Pass width :=
  { name := "rotate"
    run := fun fn => rewriteCode width fn.code
    trust := .proved fun fn => rewriteCode_keeps width fn
    grows := false
    keepsTicks := true }

end Millipede.Backend.Rotate
