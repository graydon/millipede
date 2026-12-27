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
@[expose] public def rewriteFrom (width : Nat) (known : Known) (code : List (Instr Nat)) :
    List (Instr Nat) :=
  Opt.forwardRewrite (stepInstr width) known code

/-- Run local peephole and redundant-move optimization on `code`. -/
@[expose] public def rewriteCode (width : Nat) (code : List (Instr Nat)) : List (Instr Nat) :=
  rewriteFrom width [] code

/-- The `Known` state computed at instruction index `pc` starting from `known`. -/
@[expose] public def stateAt (width : Nat) (known : Known) (code : List (Instr Nat)) (pc : Nat) :
    Known :=
  Opt.forwardStateAt (stepInstr width) known code pc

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
      some (stepInstr width (stateAt width known code pc) instr).1 :=
  Opt.forwardRewrite_get (stepInstr width) known code pc instr h

public theorem rewriteFrom_labels (width : Nat) (known : Known) (code : List (Instr Nat)) :
    (rewriteFrom width known code).map labelOf = code.map labelOf :=
  Opt.forwardRewrite_labels (stepInstr width) (labelOf_stepInstr width) known code

public theorem rewriteFrom_findLabel (width : Nat) (known : Known) (code : List (Instr Nat)) (l : Nat) :
    findLabel (rewriteFrom width known code) l = findLabel code l :=
  findLabel_congr (rewriteFrom_labels width known code) l

public theorem stateAt_succ (width : Nat) (known : Known) (code : List (Instr Nat)) (pc : Nat)
    (instr : Instr Nat) (h : code[pc]? = some instr) :
    stateAt width known code (pc + 1) =
      (stepInstr width (stateAt width known code pc) instr).2 :=
  Opt.forwardStateAt_succ (stepInstr width) known code pc instr h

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

private theorem simplifyBin_mask_eval {width : Nat} (vals : Nat → Word width) {op : BinOp}
    {lhs rhs res : Operand Nat} (hop : op = .band ∨ op = .bor)
    (h : simplifyBin width op lhs rhs = some res) :
    BinOp.eval op (Operand.eval vals lhs) (Operand.eval vals rhs) = Operand.eval vals res := by
  have step : ∀ {m : Nat} {out : Operand Nat},
      (if 0 < width && m % 2 ^ width == 2 ^ width - 1 then some out
       else if lhs == rhs then some lhs else none) = some res →
      (0 < width ∧ m % 2 ^ width = 2 ^ width - 1 ∧ res = out) ∨
        (Operand.eval vals lhs = Operand.eval vals rhs ∧ res = lhs) := by
    intro m out ho
    split at ho
    · rename_i hm; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm
      cases ho; exact .inl ⟨hm.1, hm.2, rfl⟩
    · split at ho <;> cases ho
      rename_i heq; simp only [beq_iff_eq] at heq; exact .inr ⟨congrArg _ heq, rfl⟩
  rcases hop with rfl | rfl <;> simp only [simplifyBin] at h
  · rcases lhs with _ | (_ | _) <;> rcases rhs with _ | (_ | _) <;> simp only at h
    · split at h <;> cases h; rename_i heq; simp only [beq_iff_eq] at heq; rw [heq]
      simp [BinOp.eval, Operand.eval]
    · cases h; simp [BinOp.eval, Operand.eval]
    · rcases step h with ⟨h1, h2, rfl⟩ | ⟨heq, rfl⟩
      · simp [BinOp.eval, Operand.eval, bitvec_ofNat_allOnes h1 h2]
      · simp only [BinOp.eval, heq]; simp
    · cases h; simp [BinOp.eval, Operand.eval]
    · cases h; simp [BinOp.eval, Operand.eval]
    · cases h; simp [BinOp.eval, Operand.eval]
    · rcases step h with ⟨h1, h2, rfl⟩ | ⟨heq, rfl⟩
      · simp [BinOp.eval, Operand.eval, bitvec_ofNat_allOnes h1 h2]
      · simp only [BinOp.eval, heq]; simp
    · cases h; simp [BinOp.eval, Operand.eval]
    · rcases step h with ⟨h1, h2, rfl⟩ | ⟨heq, rfl⟩
      · simp [BinOp.eval, Operand.eval, bitvec_ofNat_allOnes h1 h2]
      · simp only [BinOp.eval, heq]; simp
  · rcases lhs with _ | (_ | _) <;> rcases rhs with _ | (_ | _) <;> simp only at h
    · split at h <;> cases h; rename_i heq; simp only [beq_iff_eq] at heq; rw [heq]
      simp [BinOp.eval, Operand.eval]
    · cases h; simp [BinOp.eval, Operand.eval]
    · rcases step h with ⟨h1, h2, rfl⟩ | ⟨heq, rfl⟩
      · simp only [BinOp.eval, Operand.eval, bitvec_ofNat_allOnes h1 h2, BitVec.or_allOnes]
        exact bitvec_ofNat_allOnes_self width h1
      · simp only [BinOp.eval, heq]; simp
    · cases h; simp [BinOp.eval, Operand.eval]
    · cases h; simp [BinOp.eval, Operand.eval]
    · cases h; simp [BinOp.eval, Operand.eval]
    · rcases step h with ⟨h1, h2, rfl⟩ | ⟨heq, rfl⟩
      · simp only [BinOp.eval, Operand.eval, bitvec_ofNat_allOnes h1 h2, BitVec.allOnes_or]
        exact bitvec_ofNat_allOnes_self width h1
      · simp only [BinOp.eval, heq]; simp
    · cases h; simp [BinOp.eval, Operand.eval]
    · rcases step h with ⟨h1, h2, rfl⟩ | ⟨heq, rfl⟩
      · simp only [BinOp.eval, Operand.eval, bitvec_ofNat_allOnes h1 h2, BitVec.or_allOnes]
        exact bitvec_ofNat_allOnes_self width h1
      · simp only [BinOp.eval, heq]; simp

public theorem simplifyBin_eval {width : Nat} (vals : Nat → Word width) {op : BinOp}
    {lhs rhs res : Operand Nat} (h : simplifyBin width op lhs rhs = some res) :
    BinOp.eval op (Operand.eval vals lhs) (Operand.eval vals rhs) = Operand.eval vals res := by
  have hSelf : ∀ {out : Operand Nat},
      (if lhs == rhs then some out else none) = some res →
      Operand.eval vals lhs = Operand.eval vals rhs ∧ res = out := by
    intro out ho; split at ho <;> cases ho
    rename_i heq; simp only [beq_iff_eq] at heq; exact ⟨congrArg _ heq, rfl⟩
  cases op
  case band => exact simplifyBin_mask_eval vals (.inl rfl) h
  case bor => exact simplifyBin_mask_eval vals (.inr rfl) h
  case rol32 => simp [simplifyBin] at h
  case eq | ule | sle | ne | ult | slt =>
    simp only [simplifyBin] at h
    obtain ⟨heq, rfl⟩ := hSelf h
    simp only [BinOp.eval, heq]; simp [Operand.eval, BitVec.sle, BitVec.slt]
  case sdiv | srem =>
    simp only [simplifyBin] at h
    rcases lhs with _ | (_ | _) <;> cases h
    simp [BinOp.eval, Operand.eval]
  case sub =>
    simp only [simplifyBin] at h
    rcases rhs with _ | (_ | _) <;> simp only at h
    · obtain ⟨heq, rfl⟩ := hSelf h; simp only [BinOp.eval, heq]; simp [Operand.eval]
    · cases h; simp [BinOp.eval, Operand.eval]
    · obtain ⟨heq, rfl⟩ := hSelf h; simp only [BinOp.eval, heq]; simp [Operand.eval]
  case bxor =>
    simp only [simplifyBin] at h
    rcases lhs with _ | (_ | _) <;> rcases rhs with _ | (_ | _) <;> simp only at h <;>
      first
      | (cases h; simp [BinOp.eval, Operand.eval])
      | (obtain ⟨heq, rfl⟩ := hSelf h; simp only [BinOp.eval, heq]; simp [Operand.eval])
  case add | shl | shr | sar | mulhu =>
    simp only [simplifyBin] at h
    rcases lhs with _ | (_ | _) <;> rcases rhs with _ | (_ | _) <;> cases h <;>
      simp [BinOp.eval, Operand.eval]
  case mul | udiv | urem =>
    simp only [simplifyBin] at h
    rcases lhs with _ | (_ | _ | _) <;> rcases rhs with _ | (_ | _ | _) <;> cases h <;>
      (simp [BinOp.eval, Operand.eval];
       try (rintro rfl; exact Subsingleton.elim _ _);
       try (by_cases hw : width = 0; (subst hw; exact Subsingleton.elim _ _); simp [hw]))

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
  have hEmpty : ∀ {vals : Nat → Word width}, KnownHold vals [] := fun _ hm => nomatch hm
  cases instr with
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
  | frameAddr dst _ | load dst _ _ _ | loadIdx dst _ _ _ _ _ =>
    exact Opt.step_unchanged_keep hlabels hget hget' fun next _ h => by
      first
      | (rw [step_frameAddr setting hget] at h; cases h)
      | (rw [step_load setting hget] at h; obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h; cases h)
      | (rw [step_loadIdx setting hget] at h; obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h; cases h)
      exact hold.kill dst _
  | tick _ | store _ _ _ _ | storeIdx _ _ _ _ _ _ =>
    exact Opt.step_unchanged_keep hlabels hget hget' fun next _ h => by
      first
      | (rw [step_tick setting hget] at h; cases h; exact hold)
      | (rw [step_store setting hget] at h; obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h; cases h; exact hold)
      | (rw [step_storeIdx setting hget] at h; obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h; cases h; exact hold)
  | label _ | call _ _ _ _ | syscall _ _ | jmp _ | jnz _ _ | jcmp _ _ _ _ | ret _ =>
    exact Opt.step_unchanged_empty hlabels hget hget' fun _ => hEmpty

/-- The active `Known` state before `pc`, resetting to empty at any label. -/
@[expose] public def activeState (width : Nat) (code : List (Instr Nat)) (pc : Nat) : Known :=
  Opt.forwardActiveState [] (stepInstr width) code pc

public theorem runSteps_rewriteFrom {width : Nat} (setting : Setting Nat width) (code : List (Instr Nat)) :
    ∀ (steps : Nat) (state : State Nat width) (cfg : Config Nat width),
      KnownHold state.vals (activeState width code state.pc) →
        runSteps setting code steps (.running state) = some cfg →
        runSteps setting (rewriteFrom width [] code) steps (.running state) = some cfg :=
  Opt.runSteps_forwardRewrite (fun st k => KnownHold st.vals k) [] (fun _ _ hm => nomatch hm)
    (stepInstr width) (fun _ _ => rfl) setting code
    fun state k _instr hold hget hget' =>
      step_stepInstr setting code (rewriteFrom width [] code) state k hold
        (rewriteFrom_findLabel width [] code) hget hget'

/-- **What a function returns, it returns after local peephole optimization.** -/
public theorem rewriteCode_keeps (width : Nat) (fn : Fn Nat) :
    Opt.Keeps width fn (Opt.withCode fn (rewriteCode width fn.code)) :=
  Opt.forwardRewrite_keeps (fun st k => KnownHold st.vals k) [] (fun _ _ hm => nomatch hm)
    (stepInstr width) (fun _ _ => rfl)
    (fun setting code state k _instr hold hget hget' =>
      step_stepInstr setting code (rewriteFrom width [] code) state k hold
        (rewriteFrom_findLabel width [] code) hget hget')
    fn

/-- The verified optimiser pass for local peephole and redundant-move optimization. -/
@[expose] public def pass (width : Nat) : Opt.Pass width :=
  { name := "peephole"
    run := fun fn => rewriteCode width fn.code
    trust := .proved fun fn => rewriteCode_keeps width fn
    grows := false
    keepsTicks := true }

end Millipede.Backend.Peephole
