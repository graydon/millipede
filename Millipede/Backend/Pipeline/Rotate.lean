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

@[expose] public section

namespace Millipede.Backend.Rotate

open Millipede.Lin
open Millipede.Flat (BinOp)

/-- Symbolic shift/rotate expressions built from a tracked 32-bit slot. -/
inductive RotExpr where
  /-- `src <<< k`, with `0 < k < 32` and `src < 2 ^ 32` -/
  | shl32 (src : Nat) (k : Nat)
  /-- `src >>> k`, with `0 < k < 32` and `src < 2 ^ 32` -/
  | shr32 (src : Nat) (k : Nat)
  /-- `(src <<< k) ||| (src >>> (32 - k))`, with `0 < k < 32` and `src < 2 ^ 32` -/
  | borRot (src : Nat) (k : Nat)
  deriving DecidableEq, Repr

/-- The source slot referenced by a tracked `RotExpr`. -/
def RotExpr.src : RotExpr → Nat
  | .shl32 s _ | .shr32 s _ | .borRot s _ => s

/-- Per-block state tracking slots `< 2 ^ 32` and pending shift/or expressions. -/
structure RotState where
  /-- slots whose word is known below `2 ^ 32` -/
  u32 : List Nat := []
  /-- association list from slots to their tracked shift/or expression -/
  exprs : List (Nat × RotExpr) := []
  deriving Inhabited

/-- Look up a tracked expression for slot `s`. -/
def lookupExpr (exprs : List (Nat × RotExpr)) (s : Nat) : Option RotExpr :=
  (exprs.find? (·.1 == s)).map (·.2)

/-- Remove every fact mentioning `dst` (as defined slot or as expression source). -/
def RotState.kill (st : RotState) (dst : Nat) : RotState :=
  { u32 := st.u32.filter (· != dst)
    exprs := st.exprs.filter fun p => p.1 != dst && p.2.src != dst }

/-- Whether an operand is statically known to fit in 32 bits (`< 2 ^ 32`). -/
def u32Op (st : RotState) : Operand Nat → Bool
  | .imm m => m < 2 ^ 32
  | .loc s => st.u32.contains s

/-- Match `s & 0xffffffff` or `0xffffffff & s`, returning `s`. -/
def matchLow32 (lhs rhs : Operand Nat) : Option Nat :=
  match lhs, rhs with
  | .loc s, .imm m | .imm m, .loc s => if m == 2 ^ 32 - 1 then some s else none
  | _, _ => none

/-- Match an expression `(s1 | s2)` as a 32-bit rotate of some `x` left by `k`. -/
def matchBorRot (st : RotState) (lhs rhs : Operand Nat) : Option (Nat × Nat) :=
  match lhs, rhs with
  | .loc a, .loc b =>
    match lookupExpr st.exprs a, lookupExpr st.exprs b with
    | some (.shl32 x k1), some (.shr32 x' k2)
    | some (.shr32 x' k2), some (.shl32 x k1) =>
      if x == x' && 0 < k1 && k1 < 32 && k1 + k2 == 32 then some (x, k1) else none
    | _, _ => none
  | _, _ => none

/-- Whether a `bin` instruction's output fits in 32 bits under `st`. -/
def binIsU32 (width : Nat) (st : RotState) (op : BinOp) (lhs rhs : Operand Nat) : Bool :=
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
def binExpr (st : RotState) (dst : Nat) (op : BinOp) (lhs rhs : Operand Nat) : Option RotExpr :=
  match op, lhs, rhs with
  | .shl, .loc x, .imm k =>
    if 0 < k && k < 32 && st.u32.contains x && dst != x then some (.shl32 x k) else none
  | .shr, .loc x, .imm k =>
    if 0 < k && k < 32 && st.u32.contains x && dst != x then some (.shr32 x k) else none
  | .bor, _, _ =>
    match matchBorRot st lhs rhs with
    | some (x, k) => if dst != x then some (.borRot x k) else none
    | none => none
  | _, _, _ => none

/-- Match `dst := t & 0xffffffff` where `t` holds a tracked `borRot x k`. -/
def matchRot (st : RotState) (op : BinOp) (lhs rhs : Operand Nat) : Option (Nat × Nat) :=
  if op == .band then
    (matchLow32 lhs rhs).bind fun s =>
      match lookupExpr st.exprs s with
      | some (.borRot x k) => some (x, k)
      | _ => none
  else none

/-- Rewrite one instruction under `st` (when `32 ≤ width`) and produce the next `RotState`. -/
def stepInstr (width : Nat) (st : RotState) (instr : Instr Nat) : Instr Nat × RotState :=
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
      (instr, { u32 := if isU32 then dst :: st1.u32 else st1.u32
                exprs := match newE with | some e => (dst, e) :: st1.exprs | none => st1.exprs })

/-- Rewrite code forward from `st`, returning the rewritten instructions. -/
def rewriteFrom (width : Nat) (st : RotState) : List (Instr Nat) → List (Instr Nat)
  | [] => []
  | instr :: rest =>
    let (instr', st') := stepInstr width st instr
    instr' :: rewriteFrom width st' rest

/-- Run local 32-bit rotate fusion when target words are at least 32 bits wide. -/
def rewriteCode (width : Nat) (code : List (Instr Nat)) : List (Instr Nat) :=
  if 32 ≤ width then rewriteFrom width {} code else code

/-- The `RotState` computed at instruction index `pc` starting from `st`. -/
def stateAt (width : Nat) (st : RotState) : List (Instr Nat) → Nat → RotState
  | [], _ => st
  | _, 0 => st
  | instr :: rest, pc + 1 => stateAt width (stepInstr width st instr).2 rest pc

/-! ## Code structure lemmas -/

theorem labelOf_stepInstr (width : Nat) (st : RotState) (instr : Instr Nat) :
    labelOf (stepInstr width st instr).1 = labelOf instr := by
  cases instr <;> simp only [stepInstr]
  all_goals try rfl
  · split <;> rfl

theorem rewriteFrom_length (width : Nat) (st : RotState) (code : List (Instr Nat)) :
    (rewriteFrom width st code).length = code.length := by
  induction code generalizing st with
  | nil => rfl
  | cons _ _ ih => simp [rewriteFrom, ih]

theorem rewriteFrom_get (width : Nat) (st : RotState) (code : List (Instr Nat)) (pc : Nat)
    (instr : Instr Nat) (h : code[pc]? = some instr) :
    (rewriteFrom width st code)[pc]? = some (stepInstr width (stateAt width st code pc) instr).1 := by
  induction code generalizing st pc with
  | nil => simp at h
  | cons hd rest ih =>
    cases pc with
    | zero => simp at h; subst h; rfl
    | succ pc => simp only [List.getElem?_cons_succ] at h; exact ih (stepInstr width st hd).2 pc h

theorem rewriteFrom_labels (width : Nat) (st : RotState) (code : List (Instr Nat)) :
    (rewriteFrom width st code).map labelOf = code.map labelOf := by
  induction code generalizing st with
  | nil => rfl
  | cons hd rest ih =>
    simp only [rewriteFrom, List.map_cons, labelOf_stepInstr, ih]

theorem rewriteFrom_findLabel (width : Nat) (st : RotState) (code : List (Instr Nat)) (l : Nat) :
    findLabel (rewriteFrom width st code) l = findLabel code l :=
  findLabel_congr (rewriteFrom_labels width st code) l

theorem stateAt_succ (width : Nat) (st : RotState) (code : List (Instr Nat)) (pc : Nat)
    (instr : Instr Nat) (h : code[pc]? = some instr) :
    stateAt width st code (pc + 1) = (stepInstr width (stateAt width st code pc) instr).2 := by
  induction code generalizing st pc with
  | nil => simp at h
  | cons hd rest ih =>
    cases pc with
    | zero => cases h; cases rest <;> rfl
    | succ pc => simp only [List.getElem?_cons_succ] at h; exact ih (stepInstr width st hd).2 pc h

/-! ## Simulation -/

theorem lookupExpr_mem {exprs : List (Nat × RotExpr)} {s : Nat} {e : RotExpr}
    (h : lookupExpr exprs s = some e) : (s, e) ∈ exprs := by
  simp only [lookupExpr, Option.map_eq_some_iff] at h
  obtain ⟨⟨s', e'⟩, hfind, rfl⟩ := h
  have hmem := List.mem_of_find?_eq_some hfind
  have heq : s' = s := by simpa using List.find?_some hfind
  subst heq
  exact hmem

/-- When a tracked `RotExpr` holds of `val` under `vals`. -/
def RotExpr.Holds {width : Nat} (vals : Nat → Word width) (val : Word width) : RotExpr → Prop
  | .shl32 x k => 0 < k ∧ k < 32 ∧ (vals x).toNat < 2 ^ 32 ∧ val = vals x <<< k
  | .shr32 x k => 0 < k ∧ k < 32 ∧ (vals x).toNat < 2 ^ 32 ∧ val = vals x >>> k
  | .borRot x k =>
    0 < k ∧ k < 32 ∧ (vals x).toNat < 2 ^ 32 ∧
      val = (vals x <<< k) ||| (vals x >>> (32 - k))

/-- Block invariant: every `u32` slot is below `2 ^ 32` and every expression in `exprs` holds. -/
structure RotHold (width : Nat) (vals : Nat → Word width) (st : RotState) : Prop where
  w32 : 32 ≤ width
  u32 : ∀ s ∈ st.u32, (vals s).toNat < 2 ^ 32
  exprs : ∀ p ∈ st.exprs, p.2.Holds vals (vals p.1)

private theorem setVal_ne {width : Nat} (vals : Nat → Word width) {dst s : Nat} (v : Word width)
    (h : s ≠ dst) : setVal vals dst v s = vals s := by
  simp only [setVal]
  exact ite_eq_right_iff.mpr fun hh => absurd hh h

theorem RotHold.empty {width : Nat} (h32 : 32 ≤ width) (vals : Nat → Word width) :
    RotHold width vals {} :=
  ⟨h32, fun _ h => by simp at h, fun _ h => by simp at h⟩

theorem RotHold.kill {width : Nat} {vals : Nat → Word width} {st : RotState}
    (hold : RotHold width vals st) (dst : Nat) (v : Word width) :
    RotHold width (setVal vals dst v) (st.kill dst) := by
  refine ⟨hold.w32, ?_, ?_⟩
  · intro s hs
    simp only [RotState.kill, List.mem_filter, bne_iff_ne] at hs
    rw [setVal_ne vals v hs.2]
    exact hold.u32 s hs.1
  · intro p hp
    simp only [RotState.kill, List.mem_filter, Bool.and_eq_true, bne_iff_ne] at hp
    have hprev := hold.exprs p hp.1
    obtain ⟨h1, h2⟩ := hp.2
    rw [setVal_ne vals v h1]
    cases he : p.2 with
    | shl32 x k | shr32 x k | borRot x k =>
      simp only [RotExpr.src, he] at h2
      simpa only [he, RotExpr.Holds, setVal_ne vals v h2] using hprev

theorem u32Op_lt {width : Nat} {vals : Nat → Word width} {st : RotState}
    (hold : RotHold width vals st) {op : Operand Nat} (h : u32Op st op = true) :
    (Operand.eval vals op).toNat < 2 ^ 32 := by
  cases op with
  | imm m =>
    simp only [u32Op, decide_eq_true_eq] at h
    simp only [Operand.eval, BitVec.toNat_ofNat]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) h
  | loc s =>
    simp only [u32Op, List.contains_eq_mem, decide_eq_true_eq] at h
    exact hold.u32 s h

theorem borRot_eq {width : Nat} (h32 : 32 ≤ width) {vx : Word width} (hvx : vx.toNat < 2 ^ 32)
    {k : Nat} (hk0 : 0 < k) (hk32 : k < 32) :
    ((vx <<< k) ||| (vx >>> (32 - k))) &&& BitVec.ofNat width (2 ^ 32 - 1) =
      BinOp.eval .rol32 vx (BitVec.ofNat width k) := by
  have hk_pow : k < 2 ^ width :=
    Nat.lt_of_lt_of_le hk32 (Nat.le_trans (by decide : 32 ≤ 2 ^ 32)
      (Nat.pow_le_pow_right (by decide) h32))
  have hk_val : (BitVec.ofNat width k).toNat % 32 = k := by
    simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hk_pow, Nat.mod_eq_of_lt hk32]
  have hzero : ∀ j, 32 ≤ j → vx.toNat.testBit j = false := fun j hj =>
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hvx (Nat.pow_le_pow_right (by decide) hj))
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat, BinOp.eval, hk_val,
    Nat.mod_eq_of_lt hvx, Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight, hi, Nat.testBit_two_pow_sub_one]
  dsimp only [BitVec.getLsbD]
  by_cases hi32 : i < 32
  · by_cases hik : k ≤ i
    · have h1 : ¬ (i < k) := by omega
      have hz2 : vx.toNat.testBit (32 - k + i) = false := hzero _ (by omega)
      simp [hi32, hik, h1, hz2]
    · have h1 : i < k := by omega
      have hcomm : 32 - k + i = i + (32 - k) := Nat.add_comm _ _
      simp [hi32, hik, h1, hcomm]
  · have hz1 : vx.toNat.testBit (32 - k + i) = false := hzero _ (by omega)
    simp [hi32, hz1]

theorem binIsU32_lt {width : Nat} {vals : Nat → Word width} {st : RotState}
    (hold : RotHold width vals st) {op : BinOp} {lhs rhs : Operand Nat}
    (h : binIsU32 width st op lhs rhs = true) :
    (op.eval (Operand.eval vals lhs) (Operand.eval vals rhs)).toNat < 2 ^ 32 := by
  have cmp_prop : ∀ p : Prop, ∀ [Decidable p],
      ((if p then (1 : Word width) else 0).toNat) < 2 ^ 32 := by
    intro p _; by_cases hp : p <;> simp [hp]
    exact Nat.lt_of_le_of_lt (Nat.mod_le 1 _) (by decide)
  have cmp_bool : ∀ c : Bool, ((if c then (1 : Word width) else 0).toNat) < 2 ^ 32 := by
    intro c; cases c <;> simp
    exact Nat.lt_of_le_of_lt (Nat.mod_le 1 _) (by decide)
  cases op <;> simp only [binIsU32] at h
  all_goals try cases h
  · -- band
    simp only [BinOp.eval, BitVec.toNat_and]
    rcases Bool.or_eq_true_iff.mp h with hl | hr
    · exact Nat.lt_of_le_of_lt Nat.and_le_left (u32Op_lt hold hl)
    · exact Nat.lt_of_le_of_lt Nat.and_le_right (u32Op_lt hold hr)
  · -- bor
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h
    simp only [BinOp.eval, BitVec.toNat_or]
    exact Nat.or_lt_two_pow (u32Op_lt hold hl) (u32Op_lt hold hr)
  · -- bxor
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h
    simp only [BinOp.eval, BitVec.toNat_xor]
    exact Nat.xor_lt_two_pow (u32Op_lt hold hl) (u32Op_lt hold hr)
  · -- shr
    cases rhs with
    | loc _ =>
      simp only [BinOp.eval, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (u32Op_lt hold h)
    | imm k =>
      dsimp only at h
      simp only [BinOp.eval, Operand.eval, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
        Nat.shiftRight_eq_div_pow]
      rcases Bool.or_eq_true_iff.mp h with hk | hl
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
        obtain ⟨⟨hw64, hklt⟩, hkge⟩ := hk
        have h32 := hold.w32
        have hk2 : k < 2 ^ width :=
          Nat.lt_of_lt_of_le hklt (Nat.le_of_lt Nat.lt_two_pow_self)
        have hkmod : (k % 2 ^ width) % width = k := by
          rw [Nat.mod_eq_of_lt hk2, Nat.mod_eq_of_lt hklt]
        rw [hkmod]
        have hx := (Operand.eval vals lhs).isLt
        have hdiv : (Operand.eval vals lhs).toNat / 2 ^ k < 2 ^ (width - k) := by
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k), ← Nat.pow_add,
            Nat.sub_add_cancel (by omega)]
          exact hx
        exact Nat.lt_of_lt_of_le hdiv (Nat.pow_le_pow_right (by decide) (by omega))
      · exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (u32Op_lt hold hl)
  · exact cmp_prop _
  · simp only [BinOp.eval]
    by_cases he : Operand.eval vals lhs = Operand.eval vals rhs <;> simp [he]
    exact Nat.lt_of_le_of_lt (Nat.mod_le 1 _) (by decide)
  · exact cmp_prop _
  · exact cmp_prop _
  · exact cmp_bool _
  · exact cmp_bool _
  · -- rol32
    simp only [BinOp.eval, BitVec.toNat_ofNat]
    refine Nat.lt_of_le_of_lt (Nat.mod_le _ _)
      (Nat.or_lt_two_pow (Nat.mod_lt _ (by decide)) ?_)
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.mod_lt _ (by decide))

theorem binExpr_holds {width : Nat} {vals : Nat → Word width} {st : RotState}
    (hold : RotHold width vals st) {dst : Nat} {op : BinOp} {lhs rhs : Operand Nat}
    {e : RotExpr} (he : binExpr st dst op lhs rhs = some e) :
    e.Holds (setVal vals dst (op.eval (Operand.eval vals lhs) (Operand.eval vals rhs)))
      (op.eval (Operand.eval vals lhs) (Operand.eval vals rhs)) := by
  have h32 := hold.w32
  cases op <;> simp only [binExpr] at he
  all_goals try cases he
  · -- bor
    cases lhs with
    | imm _ => simp [matchBorRot] at he
    | loc a =>
      cases rhs with
      | imm _ => simp [matchBorRot] at he
      | loc b =>
        cases hm : matchBorRot st (.loc a) (.loc b) with
      | none => simp [hm] at he
      | some p =>
        rcases p with ⟨x, k⟩
        simp only [hm] at he
        split at he <;> cases he
        rename_i hne
        simp only [bne_iff_ne] at hne
        simp only [matchBorRot] at hm
        cases ha : lookupExpr st.exprs a <;> cases hb : lookupExpr st.exprs b <;>
          simp only [ha, hb] at hm
        all_goals try cases hm
        rename_i ea eb
        cases ea <;> cases eb <;> simp only at hm
        all_goals try cases hm
        · rename_i x1 k1 x2 k2
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
          split at hm <;> cases hm
          rename_i hc
          obtain ⟨⟨⟨rfl, hk0⟩, hk32⟩, hsum⟩ := hc
          have haH := hold.exprs _ (lookupExpr_mem ha)
          have hbH := hold.exprs _ (lookupExpr_mem hb)
          obtain ⟨-, -, hvx, hva⟩ := haH
          obtain ⟨-, -, -, hvb⟩ := hbH
          have hnk : k2 = 32 - k := by omega
          subst hnk
          simp only [RotExpr.Holds, setVal_ne vals _ hne.symm, BinOp.eval, Operand.eval]
          refine ⟨hk0, hk32, hvx, ?_⟩
          rw [hva, hvb]
        · rename_i x1 k1 x2 k2
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
          split at hm <;> cases hm
          rename_i hc
          obtain ⟨⟨⟨rfl, hk0⟩, hk32⟩, hsum⟩ := hc
          have haH := hold.exprs _ (lookupExpr_mem ha)
          have hbH := hold.exprs _ (lookupExpr_mem hb)
          obtain ⟨-, -, hvx, hva⟩ := haH
          obtain ⟨-, -, -, hvb⟩ := hbH
          have hnk : k1 = 32 - k := by omega
          subst hnk
          simp only [RotExpr.Holds, setVal_ne vals _ hne.symm, BinOp.eval, Operand.eval]
          refine ⟨hk0, hk32, hvx, ?_⟩
          rw [hva, hvb, BitVec.or_comm]
  · -- shl
    cases lhs with
    | imm _ => cases he
    | loc x =>
      cases rhs with
      | loc _ => cases he
      | imm k =>
        simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, bne_iff_ne] at he
        split at he <;> cases he
        rename_i hc
        obtain ⟨⟨⟨hk0, hk32⟩, hx⟩, hne⟩ := hc
        have hk_pow : k < 2 ^ width :=
          Nat.lt_of_lt_of_le hk32 (Nat.le_trans (by decide : 32 ≤ 2 ^ 32)
            (Nat.pow_le_pow_right (by decide) h32))
        have hk_mod : (BitVec.ofNat width k).toNat % width = k := by
          simp only [BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt hk_pow, Nat.mod_eq_of_lt (by omega)]
        simp only [RotExpr.Holds, setVal_ne vals _ hne.symm, BinOp.eval, Operand.eval, hk_mod]
        exact ⟨hk0, hk32, hold.u32 x hx, trivial⟩
  · -- shr
    cases lhs with
    | imm _ => cases he
    | loc x =>
      cases rhs with
      | loc _ => cases he
      | imm k =>
        simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, bne_iff_ne] at he
        split at he <;> cases he
        rename_i hc
        obtain ⟨⟨⟨hk0, hk32⟩, hx⟩, hne⟩ := hc
        have hk_pow : k < 2 ^ width :=
          Nat.lt_of_lt_of_le hk32 (Nat.le_trans (by decide : 32 ≤ 2 ^ 32)
            (Nat.pow_le_pow_right (by decide) h32))
        have hk_mod : (BitVec.ofNat width k).toNat % width = k := by
          simp only [BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt hk_pow, Nat.mod_eq_of_lt (by omega)]
        simp only [RotExpr.Holds, setVal_ne vals _ hne.symm, BinOp.eval, Operand.eval, hk_mod]
        exact ⟨hk0, hk32, hold.u32 x hx, trivial⟩

theorem step_stepInstr {width : Nat} (setting : Setting Nat width) (code : List (Instr Nat))
    (state : State Nat width) (st : RotState) (hold : RotHold width state.vals st)
    (hlabels : ∀ l, findLabel (rewriteFrom width {} code) l = findLabel code l)
    {instr : Instr Nat} (hget : code[state.pc]? = some instr)
    (hget' : (rewriteFrom width {} code)[state.pc]? = some (stepInstr width st instr).1) :
    step setting (rewriteFrom width {} code) state = step setting code state ∧
      ∀ next, step setting code state = some (.running next) →
        (∃ l, code[next.pc]? = some (.label l)) ∨
          (next.pc = state.pc + 1 ∧ RotHold width next.vals (stepInstr width st instr).2) := by
  have h32 := hold.w32
  cases instr with
  | label l =>
    simp only [stepInstr] at hget' ⊢
    rw [step_label setting hget, step_label setting hget']
    refine ⟨rfl, fun next hnext => .inr ⟨by cases hnext; rfl, RotHold.empty h32 _⟩⟩
  | tick c =>
    simp only [stepInstr] at hget' ⊢
    rw [step_tick setting hget, step_tick setting hget']
    exact ⟨rfl, fun next hnext => by cases hnext; exact .inr ⟨rfl, hold⟩⟩
  | frameAddr dst off =>
    simp only [stepInstr] at hget' ⊢
    rw [step_frameAddr setting hget, step_frameAddr setting hget']
    exact ⟨rfl, fun next hnext => by cases hnext; exact .inr ⟨rfl, hold.kill dst _⟩⟩
  | mov dst src =>
    simp only [stepInstr] at hget' ⊢
    rw [step_mov setting hget, step_mov setting hget']
    refine ⟨rfl, fun next hnext => .inr ⟨by cases hnext; rfl, ?_⟩⟩
    cases hnext
    have hk := hold.kill dst (Operand.eval state.vals src)
    refine ⟨hk.w32, fun s hs => ?_, hk.exprs⟩
    split at hs
    · rename_i hsrc
      rcases List.mem_cons.mp hs with rfl | hs'
      · simp only [setVal, ↓reduceIte]; exact u32Op_lt hold hsrc
      · exact hk.u32 s hs'
    · exact hk.u32 s hs
  | bin dst op lhs rhs =>
    simp only [stepInstr] at hget' ⊢
    cases hrot : matchRot st op lhs rhs with
    | some p =>
      rcases p with ⟨x, k⟩
      simp only [hrot] at hget' ⊢
      have hrot' := hrot
      dsimp only [matchRot] at hrot'
      split at hrot'
      · next hop =>
        obtain rfl : op = .band := beq_iff_eq.mp hop
        obtain ⟨s, hm, hl⟩ := Option.bind_eq_some_iff.mp hrot'
        split at hl <;> cases hl
        rename_i he
        have hxs : (s, RotExpr.borRot x k) ∈ st.exprs := lookupExpr_mem he
        obtain ⟨hk0, hk32, hvx, hvs⟩ := hold.exprs _ hxs
        have heq : BinOp.eval .band (Operand.eval state.vals lhs) (Operand.eval state.vals rhs) =
            BinOp.eval .rol32 (Operand.eval state.vals (.loc x)) (Operand.eval state.vals (.imm k)) := by
          rcases lhs with ls | lv <;> rcases rhs with rs | rv <;> simp only [matchLow32] at hm
          · cases hm
          · split at hm <;> cases hm
            next hmask =>
            obtain rfl : rv = 2 ^ 32 - 1 := beq_iff_eq.mp hmask
            simp only [Operand.eval, BinOp.eval] at hvs ⊢
            rw [hvs]
            exact borRot_eq h32 hvx hk0 hk32
          · split at hm <;> cases hm
            next hmask =>
            obtain rfl : lv = 2 ^ 32 - 1 := beq_iff_eq.mp hmask
            simp only [Operand.eval, BinOp.eval] at hvs ⊢
            rw [BitVec.and_comm, hvs]
            exact borRot_eq h32 hvx hk0 hk32
          · cases hm
        have hstep : step setting (rewriteFrom width {} code) state = step setting code state := by
          rw [step_bin setting hget, step_bin setting hget', heq]
        refine ⟨hstep, fun next hnext => .inr ⟨by
          rw [step_bin setting hget] at hnext; cases hnext; rfl, ?_⟩⟩
        rw [step_bin setting hget] at hnext; cases hnext
        have hk := hold.kill dst (BinOp.eval .band (Operand.eval state.vals lhs) (Operand.eval state.vals rhs))
        refine ⟨hk.w32, fun s' hs' => ?_, hk.exprs⟩
        rcases List.mem_cons.mp hs' with rfl | hs''
        · simp only [setVal, ↓reduceIte, heq]
          exact binIsU32_lt hold (by rfl : binIsU32 width st .rol32 (.loc x) (.imm k) = true)
        · exact hk.u32 s' hs''
      · cases hrot'
    | none =>
      simp only [hrot] at hget' ⊢
      rw [step_bin setting hget, step_bin setting hget']
      refine ⟨rfl, fun next hnext => .inr ⟨by cases hnext; rfl, ?_⟩⟩
      cases hnext
      let val := op.eval (Operand.eval state.vals lhs) (Operand.eval state.vals rhs)
      have hk := hold.kill dst val
      refine ⟨hk.w32, ?_, ?_⟩
      · intro s hs
        dsimp only at hs
        split at hs
        · rename_i hu
          rcases List.mem_cons.mp hs with rfl | hs'
          · simp only [setVal, ↓reduceIte]; exact binIsU32_lt hold hu
          · exact hk.u32 s hs'
        · exact hk.u32 s hs
      · intro p hp
        dsimp only at hp
        cases hb : binExpr st dst op lhs rhs with
        | none => simp only [hb] at hp; exact hk.exprs p hp
        | some e =>
          simp only [hb] at hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · dsimp only
            simp only [setVal, ↓reduceIte]
            exact binExpr_holds hold hb
          · exact hk.exprs p hp'
  | load dst w addr offset =>
    simp only [stepInstr] at hget' ⊢
    rw [step_load setting hget, step_load setting hget']
    refine ⟨rfl, fun next hnext => .inr ⟨?_, ?_⟩⟩
    · simp only [Option.map_eq_some_iff] at hnext
      obtain ⟨_, _, hnext⟩ := hnext; cases hnext; rfl
    · simp only [Option.map_eq_some_iff] at hnext
      obtain ⟨wval, hw, hnext⟩ := hnext
      cases hnext
      have hk := hold.kill dst wval
      refine ⟨hk.w32, fun s hs => ?_, hk.exprs⟩
      split at hs
      · rename_i hwb
        rcases List.mem_cons.mp hs with rfl | hs'
        · simp only [setVal, ↓reduceIte]
          have : w.bytes ≤ 4 := by simpa using hwb
          exact Nat.lt_of_lt_of_le (FrameMem.loadWord_toNat_lt hw)
            (Nat.pow_le_pow_right (by decide) (by omega))
        · exact hk.u32 s hs'
      · exact hk.u32 s hs
  | loadIdx dst w base idx scale offset =>
    simp only [stepInstr] at hget' ⊢
    rw [step_loadIdx setting hget, step_loadIdx setting hget']
    refine ⟨rfl, fun next hnext => .inr ⟨?_, ?_⟩⟩
    · simp only [Option.map_eq_some_iff] at hnext
      obtain ⟨_, _, hnext⟩ := hnext; cases hnext; rfl
    · simp only [Option.map_eq_some_iff] at hnext
      obtain ⟨wval, hw, hnext⟩ := hnext
      cases hnext
      have hk := hold.kill dst wval
      refine ⟨hk.w32, fun s hs => ?_, hk.exprs⟩
      split at hs
      · rename_i hwb
        rcases List.mem_cons.mp hs with rfl | hs'
        · simp only [setVal, ↓reduceIte]
          have : w.bytes ≤ 4 := by simpa using hwb
          exact Nat.lt_of_lt_of_le (FrameMem.loadWord_toNat_lt hw)
            (Nat.pow_le_pow_right (by decide) (by omega))
        · exact hk.u32 s hs'
      · exact hk.u32 s hs
  | store w addr offset src =>
    simp only [stepInstr] at hget' ⊢
    rw [step_store setting hget, step_store setting hget']
    refine ⟨rfl, fun next hnext => ?_⟩
    simp only [Option.map_eq_some_iff] at hnext
    obtain ⟨_, _, hnext⟩ := hnext; cases hnext; exact .inr ⟨rfl, hold⟩
  | storeIdx w base idx scale offset src =>
    simp only [stepInstr] at hget' ⊢
    rw [step_storeIdx setting hget, step_storeIdx setting hget']
    refine ⟨rfl, fun next hnext => ?_⟩
    simp only [Option.map_eq_some_iff] at hnext
    obtain ⟨_, _, hnext⟩ := hnext; cases hnext; exact .inr ⟨rfl, hold⟩
  | call sym args dsts cCall =>
    simp only [stepInstr] at hget' ⊢
    rw [step_call setting hget, step_call setting hget']
    refine ⟨rfl, fun next hnext => .inr ⟨?_, RotHold.empty h32 _⟩⟩
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hnext
    obtain ⟨_, _, _, _, hnext⟩ := hnext; cases hnext; rfl
  | syscall args dst =>
    simp only [stepInstr] at hget' ⊢
    rw [step_syscall setting hget, step_syscall setting hget']
    refine ⟨rfl, fun next hnext => .inr ⟨?_, RotHold.empty h32 _⟩⟩
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hnext
    obtain ⟨_, _, _, _, hnext⟩ := hnext; cases hnext; rfl
  | jmp l =>
    simp only [stepInstr] at hget' ⊢
    rw [step_jmp setting hget, step_jmp setting hget']
    refine ⟨by simp only [Lin.State.jump, hlabels l], fun next hnext => .inl ⟨l, ?_⟩⟩
    simp only [Lin.State.jump, Option.map_eq_some_iff] at hnext
    obtain ⟨target, found, hcfg⟩ := hnext; cases hcfg
    exact findLabel_get found
  | jnz cond l =>
    simp only [stepInstr] at hget' ⊢
    rw [step_jnz setting hget, step_jnz setting hget']
    refine ⟨by simp only [Lin.State.jump, hlabels l], fun next hnext => ?_⟩
    split at hnext
    · refine .inl ⟨l, ?_⟩
      simp only [Lin.State.jump, Option.map_eq_some_iff] at hnext
      obtain ⟨target, found, hcfg⟩ := hnext; cases hcfg
      exact findLabel_get found
    · cases hnext; exact .inr ⟨rfl, RotHold.empty h32 _⟩
  | jcmp cmp lhs rhs l =>
    simp only [stepInstr] at hget' ⊢
    rw [step_jcmp setting hget, step_jcmp setting hget']
    refine ⟨by simp only [Lin.State.jump, hlabels l], fun next hnext => ?_⟩
    split at hnext
    · refine .inl ⟨l, ?_⟩
      simp only [Lin.State.jump, Option.map_eq_some_iff] at hnext
      obtain ⟨target, found, hcfg⟩ := hnext; cases hcfg
      exact findLabel_get found
    · cases hnext; exact .inr ⟨rfl, RotHold.empty h32 _⟩
  | ret vals =>
    simp only [stepInstr] at hget' ⊢
    rw [step_ret setting hget, step_ret setting hget']
    exact ⟨rfl, fun _ h => by cases h⟩

/-- The active `RotState` before `pc`, resetting to empty at any label. -/
def activeState (width : Nat) (code : List (Instr Nat)) (pc : Nat) : RotState :=
  match code[pc]? with
  | some (.label _) => {}
  | _ => stateAt width {} code pc

theorem runSteps_rewriteFrom {width : Nat} (h32 : 32 ≤ width) (setting : Setting Nat width)
    (code : List (Instr Nat)) :
    ∀ (steps : Nat) (state : State Nat width) (cfg : Config Nat width),
      RotHold width state.vals (activeState width code state.pc) →
      runSteps setting code steps (.running state) = some cfg →
      runSteps setting (rewriteFrom width {} code) steps (.running state) = some cfg
  | 0, _, _, _, hrun => hrun
  | steps + 1, state, cfg, hold, hrun => by
    simp only [runSteps] at hrun ⊢
    cases hget : code[state.pc]? with
    | none => simp [step, hget] at hrun
    | some instr =>
      have hget' := rewriteFrom_get width {} code state.pc instr hget
      have hstepnext :
          step setting (rewriteFrom width {} code) state = step setting code state ∧
            ∀ next, step setting code state = some (.running next) →
              RotHold width next.vals (activeState width code next.pc) := by
        cases instr with
        | label l =>
          have hget'' : (rewriteFrom width {} code)[state.pc]? =
              some (stepInstr width {} (.label l)).1 := hget'
          obtain ⟨hs, hn⟩ := step_stepInstr setting code state {} (RotHold.empty h32 _)
            (rewriteFrom_findLabel width {} code) hget hget''
          refine ⟨hs, fun next hst => ?_⟩
          rcases hn next hst with ⟨l', hl'⟩ | ⟨hpc, _⟩
          · simp [activeState, hl']; exact RotHold.empty h32 _
          · simp only [activeState]
            cases code[next.pc]? with
            | none =>
              rw [hpc, stateAt_succ width {} code state.pc (.label l) hget]
              exact RotHold.empty h32 _
            | some ni => cases ni <;> first | exact RotHold.empty h32 _ |
                (rw [hpc, stateAt_succ width {} code state.pc (.label l) hget]; exact RotHold.empty h32 _)
        | _ =>
          have hst : RotHold width state.vals (stateAt width {} code state.pc) := by
            simp only [activeState, hget] at hold; exact hold
          obtain ⟨hs, hn⟩ := step_stepInstr setting code state (stateAt width {} code state.pc)
            hst (rewriteFrom_findLabel width {} code) hget hget'
          refine ⟨hs, fun next hst' => ?_⟩
          rcases hn next hst' with ⟨l', hl'⟩ | ⟨hpc, hhold⟩
          · simp [activeState, hl']; exact RotHold.empty h32 _
          · have hhold' : RotHold width next.vals (stateAt width {} code next.pc) := by
              rw [hpc, stateAt_succ width {} code state.pc _ hget]; exact hhold
            simp only [activeState]
            cases code[next.pc]? with
            | none => exact hhold'
            | some ni => cases ni <;> first | exact RotHold.empty h32 _ | exact hhold'
      rw [hstepnext.1]
      cases hst : step setting code state with
      | none => simp [hst] at hrun
      | some c =>
        cases c with
        | returned out => simpa [hst] using hrun
        | running next =>
          exact runSteps_rewriteFrom h32 setting code steps next cfg
            (hstepnext.2 next hst) (by simpa [hst] using hrun)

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
  simp only [rewriteCode]
  split
  · rename_i h32
    apply runSteps_rewriteFrom h32 setting fn.code steps _ cfg _ hcfg
    have hinit : activeState width fn.code 0 = {} := by
      simp only [activeState]
      cases fn.code with
      | nil => rfl
      | cons ins _ => cases ins <;> rfl
    rw [hinit]
    exact RotHold.empty h32 _
  · exact hcfg

/-- The verified optimiser pass that fuses local 32-bit shift/or/mask sequences into `rol32`. -/
def pass (width : Nat) : Opt.Pass width :=
  { name := "rotate"
    run := fun fn => rewriteCode width fn.code
    trust := .proved fun fn => rewriteCode_keeps width fn
    grows := false
    keepsTicks := true }

end Millipede.Backend.Rotate
