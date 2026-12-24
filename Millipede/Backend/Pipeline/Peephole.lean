module

public import Millipede.Backend.LinStep
public import Millipede.Backend.Pipeline.Opt

/-!
# Local peephole and redundant-move optimization

Within each straight-line basic block, this pass tracks known slot values (`(slot, operand)`)
and applies two local simplifications:

- Algebraic identities on `bin` instructions (zero/one identities and annihilations, all-ones
  masks, and self-operations such as `x - x`, `x ^ x`, `x & x`, `x | x`, and self-comparisons).
- Redundant-move elimination: any `mov` (or simplified `bin`) whose destination already holds the
  same word as its source, including self-moves `mov dst (.loc dst)`, is replaced by `tick 0`.

Every instruction keeps its index, label, and nonzero tick cost, and `rewriteCode_keeps` proves
that every execution runs in lockstep with identical machine state.
-/

namespace Millipede.Backend.Peephole

open Millipede.Lin
open Millipede.Flat (BinOp)

/-- Association list mapping slots to operands whose word they currently hold. -/
public abbrev Known :=
  List (Nat × Operand Nat)

/-- Maximum number of tracked equalities per block to keep the pass linear. -/
@[expose] public def knownLimit : Nat :=
  32

/-- Look up the operand recorded for `s`. -/
@[expose] public def lookupKnown (known : Known) (s : Nat) : Option (Operand Nat) :=
  (known.find? (·.1 == s)).map (·.2)

/-- Drop every entry naming `dst` as destination or source location. -/
@[expose] public def killKnown (known : Known) (dst : Nat) : Known :=
  known.filter fun p => p.1 != dst && p.2 != .loc dst

/-- Whether `dst` is already known to hold the same word as `src`. -/
@[expose] public def sameVal (known : Known) (dst : Nat) (src : Operand Nat) : Bool :=
  src == .loc dst || lookupKnown known dst == some src ||
    match src with
    | .loc s =>
      lookupKnown known s == some (.loc dst) ||
        match lookupKnown known dst, lookupKnown known s with
        | some a, some b => a == b
        | _, _ => false
    | .imm _ => false

/-- Simplify a binary operation to an operand when an algebraic identity applies. -/
@[expose] public def simplifyBin (width : Nat) (op : BinOp) (lhs rhs : Operand Nat) : Option (Operand Nat) :=
  match op, lhs, rhs with
  | .add, x, .imm 0 | .add, .imm 0, x => some x
  | .sub, x, .imm 0 => some x
  | .bor, x, .imm 0 | .bor, .imm 0, x => some x
  | .bxor, x, .imm 0 | .bxor, .imm 0, x => some x
  | .shl, x, .imm 0 | .shr, x, .imm 0 | .sar, x, .imm 0 => some x
  | .shl, .imm 0, _ | .shr, .imm 0, _ | .sar, .imm 0, _ => some (.imm 0)
  | .mul, _, .imm 0 | .mul, .imm 0, _ => some (.imm 0)
  | .mul, x, .imm 1 | .mul, .imm 1, x => some x
  | .mulhu, _, .imm 0 | .mulhu, .imm 0, _ => some (.imm 0)
  | .udiv, .imm 0, _ | .urem, .imm 0, _ | .sdiv, .imm 0, _ | .srem, .imm 0, _ => some (.imm 0)
  | .udiv, x, .imm 1 => some x
  | .urem, _, .imm 1 => some (.imm 0)
  | .band, _, .imm 0 | .band, .imm 0, _ => some (.imm 0)
  | .band, x, .imm m | .band, .imm m, x =>
    if 0 < width && m % 2 ^ width == 2 ^ width - 1 then some x
    else if lhs == rhs then some lhs else none
  | .band, _, _ => if lhs == rhs then some lhs else none
  | .bor, _, .imm m | .bor, .imm m, _ =>
    if 0 < width && m % 2 ^ width == 2 ^ width - 1 then some (.imm (2 ^ width - 1))
    else if lhs == rhs then some lhs else none
  | .bor, _, _ => if lhs == rhs then some lhs else none
  | .sub, _, _ | .bxor, _, _ => if lhs == rhs then some (.imm 0) else none
  | .eq, _, _ | .ule, _, _ | .sle, _, _ => if lhs == rhs then some (.imm 1) else none
  | .ne, _, _ | .ult, _, _ | .slt, _, _ => if lhs == rhs then some (.imm 0) else none
  | _, _, _ => none

/-- Emit a move `dst := src`, or `tick 0` when `dst` already holds `src`. -/
@[expose] public def emitMov (known : Known) (dst : Nat) (src : Operand Nat) : Instr Nat × Known :=
  if sameVal known dst src then (.tick 0, known)
  else (.mov dst src, ((dst, src) :: killKnown known dst).take knownLimit)

/-- Rewrite one instruction under `known` and produce the updated block state. -/
@[expose] public def stepInstr (width : Nat) (known : Known) (instr : Instr Nat) : Instr Nat × Known :=
  match instr with
  | .tick _ | .store .. | .storeIdx .. => (instr, known)
  | .label _ | .call .. | .syscall .. | .jmp _ | .jnz .. | .jcmp .. | .ret _ => (instr, [])
  | .frameAddr dst _ | .load dst .. | .loadIdx dst .. => (instr, killKnown known dst)
  | .mov dst src => emitMov known dst src
  | .bin dst op lhs rhs =>
    match simplifyBin width op lhs rhs with
    | some src => emitMov known dst src
    | none => (instr, killKnown known dst)

/-- Rewrite code forward from `known`, returning the rewritten instructions. -/
@[expose] public def rewriteFrom (width : Nat) (known : Known) : List (Instr Nat) → List (Instr Nat)
  | [] => []
  | instr :: rest =>
    let (instr', known') := stepInstr width known instr
    instr' :: rewriteFrom width known' rest

/-- Run local peephole and redundant-move optimization on `code`. -/
@[expose] public def rewriteCode (width : Nat) (code : List (Instr Nat)) : List (Instr Nat) :=
  rewriteFrom width [] code

/-- The `Known` state computed at instruction index `pc` starting from `known`. -/
@[expose] public def stateAt (width : Nat) (known : Known) : List (Instr Nat) → Nat → Known
  | [], _ => known
  | _, 0 => known
  | instr :: rest, pc + 1 => stateAt width (stepInstr width known instr).2 rest pc

/-! ## Code structure lemmas -/

private theorem labelOf_emitMov (known : Known) (dst : Nat) (src : Operand Nat) :
    labelOf (emitMov known dst src).1 = none := by
  simp only [emitMov]; split <;> rfl

public theorem labelOf_stepInstr (width : Nat) (known : Known) (instr : Instr Nat) :
    labelOf (stepInstr width known instr).1 = labelOf instr := by
  cases instr <;> simp only [stepInstr]
  · exact labelOf_emitMov known _ _
  · split
    · exact labelOf_emitMov known _ _
    · rfl
  all_goals rfl

public theorem rewriteFrom_get (width : Nat) (known : Known) (code : List (Instr Nat)) (pc : Nat)
    (instr : Instr Nat) (h : code[pc]? = some instr) :
    (rewriteFrom width known code)[pc]? =
      some (stepInstr width (stateAt width known code pc) instr).1 := by
  induction code generalizing known pc with
  | nil => simp at h
  | cons hd rest ih =>
    cases pc with
    | zero =>
      cases h; rfl
    | succ pc => exact ih (stepInstr width known hd).2 pc h

public theorem rewriteFrom_labels (width : Nat) (known : Known) (code : List (Instr Nat)) :
    (rewriteFrom width known code).map labelOf = code.map labelOf := by
  induction code generalizing known <;> simp_all [rewriteFrom, labelOf_stepInstr]

public theorem rewriteFrom_findLabel (width : Nat) (known : Known) (code : List (Instr Nat)) (l : Nat) :
    findLabel (rewriteFrom width known code) l = findLabel code l :=
  findLabel_congr (rewriteFrom_labels width known code) l

public theorem stateAt_succ (width : Nat) (known : Known) (code : List (Instr Nat)) (pc : Nat)
    (instr : Instr Nat) (h : code[pc]? = some instr) :
    stateAt width known code (pc + 1) =
      (stepInstr width (stateAt width known code pc) instr).2 := by
  induction code generalizing known pc with
  | nil => simp at h
  | cons hd rest ih =>
    cases pc with
    | zero =>
      cases h; cases rest <;> rfl
    | succ pc => exact ih (stepInstr width known hd).2 pc h

/-! ## Soundness -/

/-- Every tracked equality `(dst, op)` holds under `vals`. -/
public def KnownHold {width : Nat} (vals : Nat → Word width) (known : Known) : Prop :=
  ∀ p ∈ known, vals p.1 = Operand.eval vals p.2

private theorem lookupKnown_mem {known : Known} {s : Nat} {op : Operand Nat}
    (h : lookupKnown known s = some op) : (s, op) ∈ known := by
  simp only [lookupKnown, Option.map_eq_some_iff] at h
  obtain ⟨⟨s', op'⟩, hfind, rfl⟩ := h
  have : s' = s := by simpa using List.find?_some hfind
  exact this ▸ List.mem_of_find?_eq_some hfind

public theorem KnownHold.kill {width : Nat} {vals : Nat → Word width} {known : Known}
    (hold : KnownHold vals known) (dst : Nat) (v : Word width) :
    KnownHold (setVal vals dst v) (killKnown known dst) := by
  intro p hp
  simp only [killKnown, List.mem_filter, Bool.and_eq_true, bne_iff_ne] at hp
  have h1 : setVal vals dst v p.1 = vals p.1 := ite_eq_right hp.2.1
  have h2 : Operand.eval (setVal vals dst v) p.2 = Operand.eval vals p.2 := by
    cases hp2 : p.2 with
    | imm _ => rfl
    | loc s =>
      have hs : s ≠ dst := fun h => hp.2.2 (by rw [hp2, h])
      exact ite_eq_right hs
  rw [h1, h2]
  exact hold p hp.1

public theorem KnownHold.push {width : Nat} {vals : Nat → Word width} {known : Known}
    (hold : KnownHold vals known) (dst : Nat) (src : Operand Nat) :
    KnownHold (setVal vals dst (Operand.eval vals src))
      (((dst, src) :: killKnown known dst).take knownLimit) := by
  intro p hp
  rcases List.mem_cons.mp (List.mem_of_mem_take hp) with rfl | hp'
  · cases src with
    | imm _ => simp [setVal, Operand.eval]
    | loc s =>
      by_cases hsd : s = dst
      · subst hsd; simp [setVal, Operand.eval]
      · simp [setVal, Operand.eval, hsd]
  · exact hold.kill dst (Operand.eval vals src) p hp'

private theorem sameVal_eq {width : Nat} {vals : Nat → Word width} {known : Known}
    (hold : KnownHold vals known) {dst : Nat} {src : Operand Nat}
    (h : sameVal known dst src = true) : Operand.eval vals src = vals dst := by
  simp only [sameVal, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ((rfl | hdst) | hmatch)
  · rfl
  · exact (hold (dst, src) (lookupKnown_mem hdst)).symm
  · cases src with
    | imm _ => simp at hmatch
    | loc s =>
      simp only [Bool.or_eq_true, beq_iff_eq] at hmatch
      rcases hmatch with hs | hboth
      · exact hold (s, .loc dst) (lookupKnown_mem hs)
      · split at hboth <;> try contradiction
        rename_i a b ha hb
        simp only [beq_iff_eq] at hboth
        subst hboth
        have h1 := hold (dst, a) (lookupKnown_mem ha)
        have h2 := hold (s, a) (lookupKnown_mem hb)
        exact h2.trans h1.symm

private theorem setVal_self {width : Nat} (vals : Nat → Word width) (dst : Nat) :
    setVal vals dst (vals dst) = vals := by
  funext k
  simp only [setVal]
  split <;> simp_all

private theorem bitvec_ofNat_allOnes {width m : Nat} (_hw : 0 < width)
    (hm : m % 2 ^ width = 2 ^ width - 1) : BitVec.ofNat width m = BitVec.allOnes width := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, hm, BitVec.toNat_allOnes]

private theorem bitvec_ofNat_allOnes_self (width : Nat) (hw : 0 < width) :
    BitVec.allOnes width = BitVec.ofNat width (2 ^ width - 1) :=
  (bitvec_ofNat_allOnes hw
      (Nat.mod_eq_of_lt (Nat.sub_lt (Nat.two_pow_pos width) Nat.zero_lt_one))).symm

private theorem bitvec_sdiv_zero {width : Nat} (y : BitVec width) :
    (0 : BitVec width).sdiv y = 0 := by
  simp only [BitVec.sdiv]
  split <;> simp

private theorem bitvec_srem_zero {width : Nat} (y : BitVec width) :
    (0 : BitVec width).srem y = 0 := by
  simp only [BitVec.srem]
  split <;> simp

private theorem bitvec_sshiftRight_zero {width : Nat} (k : Nat) :
    (0 : BitVec width).sshiftRight k = 0 := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.sshiftRight]

public theorem simplifyBin_eval {width : Nat} (vals : Nat → Word width) {op : BinOp}
    {lhs rhs res : Operand Nat} (h : simplifyBin width op lhs rhs = some res) :
    BinOp.eval op (Operand.eval vals lhs) (Operand.eval vals rhs) = Operand.eval vals res := by
  cases op
  case add =>
    cases lhs with
    | loc _ =>
      cases rhs with
      | loc _ => simp [simplifyBin] at h
      | imm b =>
        cases b with
        | zero =>
          cases h; simp [BinOp.eval, Operand.eval]
        | succ _ => simp [simplifyBin] at h
    | imm a =>
      cases a with
      | zero =>
        cases rhs with
        | loc _ =>
          cases h; simp [BinOp.eval, Operand.eval]
        | imm b => cases b <;> (cases h; simp [BinOp.eval, Operand.eval])
      | succ _ =>
        cases rhs with
        | loc _ => simp [simplifyBin] at h
        | imm b =>
          cases b with
          | zero =>
            cases h; simp [BinOp.eval, Operand.eval]
          | succ _ => simp [simplifyBin] at h
  case sub =>
    cases rhs with
    | loc _ =>
      simp only [simplifyBin] at h
      split at h <;> try contradiction
      cases h; rename_i heq; simp only [beq_iff_eq] at heq; subst heq
      simp [BinOp.eval, Operand.eval]
    | imm b =>
      cases b with
      | zero =>
        cases lhs with
        | loc _ =>
          cases h; simp [BinOp.eval, Operand.eval]
        | imm _ =>
          cases h; simp [BinOp.eval, Operand.eval]
      | succ _ =>
        simp only [simplifyBin] at h
        split at h <;> try contradiction
        cases h; rename_i heq; simp only [beq_iff_eq] at heq; rw [heq]
        simp [BinOp.eval, Operand.eval]
  case mul =>
    cases lhs with
    | loc _ =>
      cases rhs with
      | loc _ => simp [simplifyBin] at h
      | imm b =>
        rcases b with _ | _ | _
        · cases h; simp [BinOp.eval, Operand.eval]
        · cases h; simp [BinOp.eval, Operand.eval]
        · simp [simplifyBin] at h
    | imm a =>
      rcases a with _ | _ | _
      · cases rhs with
        | loc _ =>
          cases h; simp [BinOp.eval, Operand.eval]
        | imm b => rcases b with _ | _ | _ <;> (cases h; simp [BinOp.eval, Operand.eval])
      · cases rhs with
        | loc _ =>
          cases h; simp [BinOp.eval, Operand.eval]
        | imm b => rcases b with _ | _ | _ <;> (cases h; simp [BinOp.eval, Operand.eval])
      · cases rhs with
        | loc _ => simp [simplifyBin] at h
        | imm b =>
          rcases b with _ | _ | _
          · cases h; simp [BinOp.eval, Operand.eval]
          · cases h; simp [BinOp.eval, Operand.eval]
          · simp [simplifyBin] at h
  case mulhu =>
    cases lhs with
    | loc _ =>
      cases rhs with
      | loc _ => simp [simplifyBin] at h
      | imm b =>
        cases b with
        | zero =>
          cases h; simp [BinOp.eval, Operand.eval]
        | succ _ => simp [simplifyBin] at h
    | imm a =>
      cases a with
      | zero =>
        cases rhs with
        | loc _ =>
          cases h; simp [BinOp.eval, Operand.eval]
        | imm b => cases b <;> (cases h; simp [BinOp.eval, Operand.eval])
      | succ _ =>
        cases rhs with
        | loc _ => simp [simplifyBin] at h
        | imm b =>
          cases b with
          | zero =>
            cases h; simp [BinOp.eval, Operand.eval]
          | succ _ => simp [simplifyBin] at h
  case udiv =>
    cases lhs with
    | loc _ =>
      cases rhs with
      | loc _ => simp [simplifyBin] at h
      | imm b =>
        rcases b with _ | _ | _
        · simp [simplifyBin] at h
        · cases h; simp [BinOp.eval, Operand.eval]; rintro rfl; exact Subsingleton.elim _ _
        · simp [simplifyBin] at h
    | imm a =>
      cases a with
      | zero =>
        cases rhs with
        | loc _ =>
          cases h; simp [BinOp.eval, Operand.eval]
        | imm b => cases b <;> (cases h; simp [BinOp.eval, Operand.eval])
      | succ _ =>
        cases rhs with
        | loc _ => simp [simplifyBin] at h
        | imm b =>
          rcases b with _ | _ | _
          · simp [simplifyBin] at h
          · cases h; simp [BinOp.eval, Operand.eval]; rintro rfl; exact Subsingleton.elim _ _
          · simp [simplifyBin] at h
  case urem =>
    cases lhs with
    | loc _ =>
      cases rhs with
      | loc _ => simp [simplifyBin] at h
      | imm b =>
        rcases b with _ | _ | _
        · simp [simplifyBin] at h
        · cases h; simp [BinOp.eval, Operand.eval]
        · simp [simplifyBin] at h
    | imm a =>
      cases a with
      | zero =>
        cases rhs with
        | loc _ =>
          cases h; simp [BinOp.eval, Operand.eval]
        | imm b => cases b <;> (cases h; simp [BinOp.eval, Operand.eval])
      | succ _ =>
        cases rhs with
        | loc _ => simp [simplifyBin] at h
        | imm b =>
          rcases b with _ | _ | _
          · simp [simplifyBin] at h
          · cases h; simp [BinOp.eval, Operand.eval]
          · simp [simplifyBin] at h
  case sdiv =>
    cases lhs with
    | loc _ => simp [simplifyBin] at h
    | imm a =>
      cases a with
      | zero =>
        cases h; simp only [BinOp.eval, Operand.eval, BitVec.ofNat_eq_ofNat]
        split <;> simp
      | succ _ => simp [simplifyBin] at h
  case srem =>
    cases lhs with
    | loc _ => simp [simplifyBin] at h
    | imm a =>
      cases a with
      | zero =>
        cases h; simp only [BinOp.eval, Operand.eval, BitVec.ofNat_eq_ofNat]
        split <;> simp
      | succ _ => simp [simplifyBin] at h
  case band =>
    cases lhs with
    | loc s =>
      cases rhs with
      | loc t =>
        simp only [simplifyBin] at h
        split at h <;> try contradiction
        cases h; rename_i heq; simp only [beq_iff_eq] at heq; rw [heq]
        simp [BinOp.eval, Operand.eval]
      | imm b =>
        cases b with
        | zero =>
          cases h; simp [BinOp.eval, Operand.eval]
        | succ _ =>
          simp only [simplifyBin] at h
          split at h <;> try contradiction
          cases h; rename_i hm
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm
          simp [BinOp.eval, Operand.eval, bitvec_ofNat_allOnes hm.1 hm.2]
    | imm a =>
      cases a with
      | zero =>
        cases rhs with
        | loc _ =>
          cases h; simp [BinOp.eval, Operand.eval]
        | imm b => cases b <;> (cases h; simp [BinOp.eval, Operand.eval])
      | succ _ =>
        cases rhs with
        | loc t =>
          simp only [simplifyBin] at h
          split at h <;> try contradiction
          cases h; rename_i hm
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm
          simp [BinOp.eval, Operand.eval, bitvec_ofNat_allOnes hm.1 hm.2]
        | imm b =>
          cases b with
          | zero =>
            cases h; simp [BinOp.eval, Operand.eval]
          | succ _ =>
            simp only [simplifyBin] at h
            split at h
            · cases h; rename_i hm
              simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm
              simp [BinOp.eval, Operand.eval, bitvec_ofNat_allOnes hm.1 hm.2]
            · split at h <;> try contradiction
              cases h; rename_i heq; simp only [beq_iff_eq] at heq; rw [heq]
              simp [BinOp.eval, Operand.eval]
  case bor =>
    cases lhs with
    | loc s =>
      cases rhs with
      | loc t =>
        simp only [simplifyBin] at h
        split at h <;> try contradiction
        cases h; rename_i heq; simp only [beq_iff_eq] at heq; rw [heq]
        simp [BinOp.eval, Operand.eval]
      | imm b =>
        cases b with
        | zero =>
          cases h; simp [BinOp.eval, Operand.eval]
        | succ _ =>
          simp only [simplifyBin] at h
          split at h <;> try contradiction
          cases h; rename_i hm
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm
          simp only [BinOp.eval, Operand.eval, bitvec_ofNat_allOnes hm.1 hm.2, BitVec.or_allOnes]
          exact bitvec_ofNat_allOnes_self width hm.1
    | imm a =>
      cases a with
      | zero =>
        cases rhs with
        | loc _ =>
          cases h; simp [BinOp.eval, Operand.eval]
        | imm b => cases b <;> (cases h; simp [BinOp.eval, Operand.eval])
      | succ _ =>
        cases rhs with
        | loc t =>
          simp only [simplifyBin] at h
          split at h <;> try contradiction
          cases h; rename_i hm
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm
          simp only [BinOp.eval, Operand.eval, bitvec_ofNat_allOnes hm.1 hm.2, BitVec.allOnes_or]
          exact bitvec_ofNat_allOnes_self width hm.1
        | imm b =>
          cases b with
          | zero =>
            cases h; simp [BinOp.eval, Operand.eval]
          | succ _ =>
            simp only [simplifyBin] at h
            split at h
            · cases h; rename_i hm
              simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm
              simp only [BinOp.eval, Operand.eval, bitvec_ofNat_allOnes hm.1 hm.2,
                BitVec.or_allOnes]
              exact bitvec_ofNat_allOnes_self width hm.1
            · split at h <;> try contradiction
              cases h; rename_i heq; simp only [beq_iff_eq] at heq; rw [heq]
              simp [BinOp.eval, Operand.eval]
  case bxor =>
    cases lhs with
    | loc _ =>
      cases rhs with
      | loc _ =>
        simp only [simplifyBin] at h
        split at h <;> try contradiction
        cases h; rename_i heq; simp only [beq_iff_eq] at heq; rw [heq]
        simp [BinOp.eval, Operand.eval]
      | imm b =>
        cases b with
        | zero =>
          cases h; simp [BinOp.eval, Operand.eval]
        | succ _ => simp [simplifyBin] at h
    | imm a =>
      cases a with
      | zero =>
        cases rhs with
        | loc _ =>
          cases h; simp [BinOp.eval, Operand.eval]
        | imm b => cases b <;> (cases h; simp [BinOp.eval, Operand.eval])
      | succ _ =>
        cases rhs with
        | loc _ => simp [simplifyBin] at h
        | imm b =>
          cases b with
          | zero =>
            cases h; simp [BinOp.eval, Operand.eval]
          | succ _ =>
            simp only [simplifyBin] at h
            split at h <;> try contradiction
            cases h; rename_i heq; simp only [beq_iff_eq] at heq; rw [heq]
            simp [BinOp.eval, Operand.eval]
  case shl | shr =>
    cases lhs with
    | loc _ =>
      cases rhs with
      | loc _ => simp [simplifyBin] at h
      | imm b =>
        cases b with
        | zero =>
          cases h; simp [BinOp.eval, Operand.eval]
        | succ _ => simp [simplifyBin] at h
    | imm a =>
      cases a with
      | zero =>
        cases rhs with
        | loc _ =>
          cases h; simp [BinOp.eval, Operand.eval]
        | imm b => cases b <;> (cases h; simp [BinOp.eval, Operand.eval])
      | succ _ =>
        cases rhs with
        | loc _ => simp [simplifyBin] at h
        | imm b =>
          cases b with
          | zero =>
            cases h; simp [BinOp.eval, Operand.eval]
          | succ _ => simp [simplifyBin] at h
  case sar =>
    cases lhs with
    | loc _ =>
      cases rhs with
      | loc _ => simp [simplifyBin] at h
      | imm b =>
        cases b with
        | zero =>
          cases h; simp [BinOp.eval, Operand.eval]
        | succ _ => simp [simplifyBin] at h
    | imm a =>
      cases a with
      | zero =>
        cases rhs with
        | loc _ =>
          cases h; simp [BinOp.eval, Operand.eval]
        | imm b => cases b <;> (cases h; simp [BinOp.eval, Operand.eval])
      | succ _ =>
        cases rhs with
        | loc _ => simp [simplifyBin] at h
        | imm b =>
          cases b with
          | zero =>
            cases h; simp [BinOp.eval, Operand.eval]
          | succ _ => simp [simplifyBin] at h
  case eq | ule | sle =>
    simp only [simplifyBin] at h
    split at h <;> try contradiction
    cases h; rename_i heq; simp only [beq_iff_eq] at heq; rw [heq]
    simp [BinOp.eval, Operand.eval, BitVec.sle]
  case ne | ult | slt =>
    simp only [simplifyBin] at h
    split at h <;> try contradiction
    cases h; rename_i heq; simp only [beq_iff_eq] at heq; rw [heq]
    simp [BinOp.eval, Operand.eval, BitVec.slt]
  case rol32 =>
    simp only [simplifyBin] at h; cases h

private theorem step_emitMov {width : Nat} (setting : Setting Nat width)
    (code code' : List (Instr Nat)) (state : State Nat width) (known : Known)
    (hold : KnownHold state.vals known) (_hlabels : ∀ l, findLabel code' l = findLabel code l)
    {dst : Nat} {src : Operand Nat} (hget' : code'[state.pc]? = some (emitMov known dst src).1) :
    step setting code' state =
        some (state.next (setVal state.vals dst (Operand.eval state.vals src))) ∧
      KnownHold (setVal state.vals dst (Operand.eval state.vals src))
        (emitMov known dst src).2 := by
  simp only [emitMov] at hget' ⊢
  split
  · rename_i hsame
    simp only [hsame, ↓reduceIte] at hget'
    have heq := sameVal_eq hold hsame
    rw [step_tick setting hget']
    refine ⟨?_, ?_⟩
    · simp only [State.next, Nat.add_zero, heq, setVal_self]
    · simpa [heq, setVal_self] using hold
  · rename_i hsame
    simp only [hsame, Bool.false_eq_true, ↓reduceIte] at hget'
    rw [step_mov setting hget']
    exact ⟨rfl, hold.push dst src⟩

private theorem jumpLabel {width : Nat} {code : List (Instr Nat)} {state next : State Nat width}
    {l : Nat} (h : state.jump code l = some (.running next)) :
    ∃ l', code[next.pc]? = some (.label l') := by
  simp only [Lin.State.jump] at h
  obtain ⟨npc, hfind, hnext⟩ := Option.map_eq_some_iff.mp h
  cases hnext
  exact ⟨l, findLabel_get hfind⟩

public theorem step_stepInstr {width : Nat} (setting : Setting Nat width) (code code' : List (Instr Nat))
    (state : State Nat width) (known : Known) (hold : KnownHold state.vals known)
    (hlabels : ∀ l, findLabel code' l = findLabel code l) {instr : Instr Nat}
    (hget : code[state.pc]? = some instr)
    (hget' : code'[state.pc]? = some (stepInstr width known instr).1) :
    step setting code' state = step setting code state ∧
      ∀ next,
        step setting code state = some (.running next) →
          (∃ l, code[next.pc]? = some (.label l)) ∨
            (next.pc = state.pc + 1 ∧ KnownHold next.vals (stepInstr width known instr).2) := by
  cases instr with
  | tick _ =>
    simp only [stepInstr] at hget' ⊢
    refine ⟨by rw [step_tick setting hget, step_tick setting hget'], fun next h => ?_⟩
    rw [step_tick setting hget] at h; cases h; exact .inr ⟨rfl, hold⟩
  | label _ =>
    simp only [stepInstr] at hget' ⊢
    refine ⟨by rw [step_label setting hget, step_label setting hget'], fun next h => ?_⟩
    rw [step_label setting hget] at h; cases h; exact .inr ⟨rfl, fun _ hm => nomatch hm⟩
  | mov dst src =>
    simp only [stepInstr] at hget' ⊢
    obtain ⟨hstep, hhold⟩ := step_emitMov setting code code' state known hold hlabels hget'
    refine ⟨by rw [step_mov setting hget, hstep], fun next h => ?_⟩
    rw [step_mov setting hget] at h; cases h; exact .inr ⟨rfl, hhold⟩
  | bin dst op lhs rhs =>
    simp only [stepInstr] at hget' ⊢
    cases hsim : simplifyBin width op lhs rhs with
    | none =>
      simp only [hsim] at hget'
      refine ⟨by rw [step_bin setting hget, step_bin setting hget'], fun next h => ?_⟩
      rw [step_bin setting hget] at h; cases h; exact .inr ⟨rfl, hold.kill dst _⟩
    | some res =>
      simp only [hsim] at hget'
      obtain ⟨hstep, hhold⟩ := step_emitMov setting code code' state known hold hlabels hget'
      refine ⟨?_, fun next h => ?_⟩
      · rw [step_bin setting hget, hstep, simplifyBin_eval state.vals hsim]
      · rw [step_bin setting hget] at h; cases h
        rw [simplifyBin_eval state.vals hsim]
        exact .inr ⟨rfl, hhold⟩
  | frameAddr dst _ =>
    simp only [stepInstr] at hget' ⊢
    refine ⟨by rw [step_frameAddr setting hget, step_frameAddr setting hget'], fun next h => ?_⟩
    rw [step_frameAddr setting hget] at h; cases h; exact .inr ⟨rfl, hold.kill dst _⟩
  | load dst _ _ _
  | loadIdx dst _ _ _ _ _ =>
    simp only [stepInstr] at hget' ⊢
    first
    | rw [step_load setting hget, step_load setting hget']
    | rw [step_loadIdx setting hget, step_loadIdx setting hget']
    refine ⟨rfl, fun next hnext => ?_⟩
    obtain ⟨_, _, hnext⟩ := Option.map_eq_some_iff.mp hnext
    cases hnext; exact .inr ⟨rfl, hold.kill dst _⟩
  | store _ _ _ _
  | storeIdx _ _ _ _ _ _ =>
    simp only [stepInstr] at hget' ⊢
    first
    | rw [step_store setting hget, step_store setting hget']
    | rw [step_storeIdx setting hget, step_storeIdx setting hget']
    refine ⟨rfl, fun next hnext => ?_⟩
    obtain ⟨_, _, hnext⟩ := Option.map_eq_some_iff.mp hnext
    cases hnext; exact .inr ⟨rfl, hold⟩
  | call _ _ _ _
  | syscall _ _ =>
    simp only [stepInstr] at hget' ⊢
    first
    | rw [step_call setting hget, step_call setting hget']
    | rw [step_syscall setting hget, step_syscall setting hget']
    refine ⟨rfl, fun next hnext => ?_⟩
    obtain ⟨_, _, hnext⟩ := Option.bind_eq_some_iff.mp hnext
    obtain ⟨_, _, hnext⟩ := Option.map_eq_some_iff.mp hnext
    cases hnext; exact .inr ⟨rfl, fun _ hm => nomatch hm⟩
  | jmp l =>
    simp only [stepInstr] at hget' ⊢
    rw [step_jmp setting hget, step_jmp setting hget']
    exact ⟨by simp only [Lin.State.jump, hlabels l], fun _ h => .inl (jumpLabel h)⟩
  | jnz _ l
  | jcmp _ _ _ l =>
    simp only [stepInstr] at hget' ⊢
    first
    | rw [step_jnz setting hget, step_jnz setting hget']
    | rw [step_jcmp setting hget, step_jcmp setting hget']
    refine ⟨by simp only [Lin.State.jump, hlabels l], fun next hnext => ?_⟩
    split at hnext
    · exact .inl (jumpLabel hnext)
    · cases hnext; exact .inr ⟨rfl, fun _ hm => nomatch hm⟩
  | ret _ =>
    simp only [stepInstr] at hget' ⊢
    rw [step_ret setting hget, step_ret setting hget']
    exact ⟨rfl, fun _ h => by cases h⟩

/-- The active `Known` state before `pc`, resetting to empty at any label. -/
@[expose] public def activeState (width : Nat) (code : List (Instr Nat)) (pc : Nat) : Known :=
  match code[pc]? with
  | some (.label _) => []
  | _ => stateAt width [] code pc

private theorem stepInstr_active (width : Nat) (code : List (Instr Nat)) (pc : Nat)
    {instr : Instr Nat} (h : code[pc]? = some instr) :
    stepInstr width (activeState width code pc) instr =
      stepInstr width (stateAt width [] code pc) instr := by
  cases instr <;> simp only [activeState, h] <;> rfl

private theorem knownHold_active_next {width : Nat} (code : List (Instr Nat)) {pc : Nat}
    {instr : Instr Nat} (hget : code[pc]? = some instr) {next : State Nat width}
    (hn :
      (∃ l, code[next.pc]? = some (.label l)) ∨
        (next.pc = pc + 1 ∧
          KnownHold next.vals (stepInstr width (stateAt width [] code pc) instr).2)) :
    KnownHold next.vals (activeState width code next.pc) := by
  simp only [activeState]
  have fallback :
    (∀ l, code[next.pc]? ≠ some (.label l)) → KnownHold next.vals (stateAt width [] code next.pc) :=
    fun hnl => by
    rcases hn with ⟨l, hl⟩ | ⟨hpc, hhold⟩
    · exact absurd hl (hnl l)
    · rwa [hpc, stateAt_succ width [] code pc instr hget]
  cases hnc : code[next.pc]? with
  | none => exact fallback (by simp [hnc])
  | some ni =>
    cases ni with
    | label _ => exact fun _ hm => nomatch hm
    | _ => exact fallback (by simp [hnc])

public theorem runSteps_rewriteFrom {width : Nat} (setting : Setting Nat width) (code : List (Instr Nat)) :
    ∀ (steps : Nat) (state : State Nat width) (cfg : Config Nat width),
      KnownHold state.vals (activeState width code state.pc) →
        runSteps setting code steps (.running state) = some cfg →
        runSteps setting (rewriteFrom width [] code) steps (.running state) = some cfg
  | 0, _, _, _, hrun => hrun
  | steps + 1, state, cfg, hold, hrun => by
    simp only [runSteps] at hrun ⊢
    cases hget : code[state.pc]? with
    | none => simp [step, hget] at hrun
    | some instr =>
      have hact := stepInstr_active width code state.pc hget
      have hget' :
        (rewriteFrom width [] code)[state.pc]? =
          some (stepInstr width (activeState width code state.pc) instr).1 := by
        rw [rewriteFrom_get width [] code state.pc instr hget, hact]
      obtain ⟨hs, hn⟩ :=
        step_stepInstr setting code (rewriteFrom width [] code) state
          (activeState width code state.pc) hold (rewriteFrom_findLabel width [] code) hget hget'
      rw [hs]
      cases hst : step setting code state with
      | none => simp [hst] at hrun
      | some c =>
        cases c with
        | returned _ => simpa [hst] using hrun
        | running next =>
          rw [hact] at hn
          exact
            runSteps_rewriteFrom setting code steps next cfg
              (knownHold_active_next code hget (hn next hst)) (by simpa [hst] using hrun)

/-- **What a function returns, it returns after local peephole optimization.** -/
public theorem rewriteCode_keeps (width : Nat) (fn : Fn Nat) :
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
  apply runSteps_rewriteFrom setting fn.code steps _ cfg _ hcfg
  have hinit : activeState width fn.code 0 = [] := by
    simp only [activeState]
    cases fn.code with
    | nil => rfl
    | cons ins _ => cases ins <;> rfl
  rw [hinit]
  exact fun _ hm => nomatch hm

/-- The verified optimiser pass for local peephole and redundant-move optimization. -/
@[expose] public def pass (width : Nat) : Opt.Pass width :=
  { name := "peephole"
    run := fun fn => rewriteCode width fn.code
    trust := .proved fun fn => rewriteCode_keeps width fn
    grows := false
    keepsTicks := true }

end Millipede.Backend.Peephole
