module

public import Millipede.Backend.LinStep
public import Millipede.Backend.Pipeline.Opt

/-!
# Local peephole, branch fusion, and dead-definition elimination

This pass runs two verified stages over a Lin function:

1. A forward basic-block pass (`forwardCode`) that tracks slot equalities `(slot, operand)` and
   comparison results `(slot, cmp, lhs, rhs)` to simplify algebraic identities on `bin`, drop
   redundant moves, and fuse `jnz cond l` into `jcmp cmp lhs rhs l` even across intervening
   non-clobbering instructions such as `tick`, `mov`, or `store`.
2. A validated backward dead-definition pass (`dropDeadDefs`) that replaces dead pure instructions
   (`mov`, `bin`, `frameAddr`) by `mov dst 0` (which has no uses and is dropped by register
   allocation), removing dead pointer-increment chains, dead comparisons after branch fusion, and
   dead loop-counter moves.

Every instruction keeps its index, label, and nonzero tick cost, and `rewriteCode_keeps` proves
that every execution runs in lockstep with identical observable result.
-/

namespace Millipede.Backend.Peephole

open Millipede.Lin
open Millipede.Flat (BinOp)

/-- Association list mapping slots to operands whose word they currently hold. -/
public abbrev Known := List (Nat × Operand Nat)

/-- Association list mapping slots to comparisons whose 0/1 result they hold. -/
public abbrev Cmps := List (Nat × Cmp × Operand Nat × Operand Nat)

/-- Per-block state tracked by the forward peephole pass. -/
public structure PeepState where
  /-- slots known equal to an operand -/
  known : Known := []
  /-- slots holding the 0/1 result of a comparison -/
  cmps : Cmps := []
  deriving Inhabited

/-- Maximum number of tracked equalities or comparisons per block to keep the pass linear. -/
@[expose] public def knownLimit : Nat := 32

/-- Look up the value recorded for `s` in a slot association list. -/
@[expose] public def lookupKnown (known : Known) (s : Nat) : Option (Operand Nat) :=
  (known.find? (·.1 == s)).map (·.2)

/-- Look up the comparison recorded for `s`. -/
@[expose] public def lookupCmp (cmps : Cmps) (s : Nat) : Option (Cmp × Operand Nat × Operand Nat) :=
  (cmps.find? (·.1 == s)).map (·.2)

/-- Drop every equality mentioning `dst`. -/
@[expose] public def killKnown (known : Known) (dst : Nat) : Known :=
  known.filter fun p => p.1 != dst && p.2 != .loc dst

/-- Drop every comparison mentioning `dst` as destination or operand. -/
@[expose] public def killCmps (cmps : Cmps) (dst : Nat) : Cmps :=
  cmps.filter fun p => p.1 != dst && p.2.2.1 != .loc dst && p.2.2.2 != .loc dst

/-- Update `cmps` after writing `dst`, optionally recording a new comparison fact. -/
@[expose] public def pushCmp (cmps : Cmps) (dst : Nat)
    (cmp? : Option (Cmp × Operand Nat × Operand Nat)) : Cmps :=
  let cmps1 := killCmps cmps dst
  match cmp? with
  | some (c, l, r) =>
    if l != .loc dst && r != .loc dst then ((dst, c, l, r) :: cmps1).take knownLimit else cmps1
  | none => cmps1

/-- Drop every fact mentioning `dst`. -/
@[expose] public def PeepState.kill (st : PeepState) (dst : Nat) : PeepState :=
  { known := killKnown st.known dst, cmps := killCmps st.cmps dst }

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

/-- The conditional-jump comparison corresponding to a comparison `BinOp`, if any. -/
@[expose] public def cmpOfOp : BinOp → Option Cmp
  | .eq => some .eq | .ne => some .ne | .ult => some .ult | .ule => some .ule | _ => none

/-- Simplify a binary operation to an operand when an algebraic identity applies. -/
@[expose] public def simplifyBin (width : Nat) (op : BinOp) (lhs rhs : Operand Nat) : Option (Operand Nat) :=
  match op, lhs, rhs with
  | .add, x, .imm 0 | .add, .imm 0, x | .sub, x, .imm 0 => some x
  | .bor, x, .imm 0 | .bor, .imm 0, x | .bxor, x, .imm 0 | .bxor, .imm 0, x => some x
  | .shl, x, .imm 0 | .shr, x, .imm 0 | .sar, x, .imm 0 => some x
  | .shl, .imm 0, _ | .shr, .imm 0, _ | .sar, .imm 0, _ => some (.imm 0)
  | .mul, _, .imm 0 | .mul, .imm 0, _ | .mulhu, _, .imm 0 | .mulhu, .imm 0, _ => some (.imm 0)
  | .mul, x, .imm 1 | .mul, .imm 1, x | .udiv, x, .imm 1 => some x
  | .udiv, .imm 0, _ | .urem, .imm 0, _ | .sdiv, .imm 0, _ | .srem, .imm 0, _ => some (.imm 0)
  | .urem, _, .imm 1 | .band, _, .imm 0 | .band, .imm 0, _ => some (.imm 0)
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
@[expose] public def emitMov (st : PeepState) (dst : Nat) (src : Operand Nat) :
    Instr Nat × PeepState :=
  if sameVal st.known dst src then (.tick 0, st)
  else
    let cmp? := match src with | .loc s => lookupCmp st.cmps s | .imm _ => none
    (.mov dst src, { known := ((dst, src) :: killKnown st.known dst).take knownLimit
                     cmps := pushCmp st.cmps dst cmp? })

/-- Rewrite one instruction under `st` and produce the updated block state. -/
@[expose] public def stepInstr (width : Nat) (st : PeepState) (instr : Instr Nat) :
    Instr Nat × PeepState :=
  match instr with
  | .tick _ | .store .. | .storeIdx .. => (instr, st)
  | .label _ | .call .. | .syscall .. | .jmp _ | .jcmp .. | .ret _ | .jnz (.imm _) _ => (instr, {})
  | .jnz (.loc cond) l =>
    if 0 < width then
      match lookupCmp st.cmps cond with
      | some (cmp, lhs, rhs) => (.jcmp cmp lhs rhs l, {})
      | none => (instr, {})
    else (instr, {})
  | .frameAddr dst _ | .load dst .. | .loadIdx dst .. => (instr, st.kill dst)
  | .mov dst src => emitMov st dst src
  | .bin dst op lhs rhs =>
    match simplifyBin width op lhs rhs with
    | some src => emitMov st dst src
    | none =>
      (instr, { known := killKnown st.known dst
                cmps := pushCmp st.cmps dst ((cmpOfOp op).map fun c => (c, lhs, rhs)) })

/-- Rewrite code forward from `st`, returning the rewritten instructions. -/
@[expose] public def rewriteFrom (width : Nat) (st : PeepState) (code : List (Instr Nat)) :
    List (Instr Nat) :=
  Opt.forwardRewrite (stepInstr width) st code

/-- Run the forward peephole and branch-fusion pass on `code`. -/
@[expose] public def forwardCode (width : Nat) (code : List (Instr Nat)) : List (Instr Nat) :=
  rewriteFrom width {} code

/-! ## Validated dead-definition elimination -/

/-- Destination slot of a pure register-defining instruction replaceable by `mov dst 0` when dead. -/
@[expose] public def pureDefOf : Instr Nat → Option Nat
  | .mov dst _ | .bin dst .. | .frameAddr dst _ => some dst
  | _ => none

/-- Slots live before `pc`, empty past the end of the list. -/
@[expose] public def liveAt (live : List (List Nat)) (pc : Nat) : List Nat :=
  live.getD pc []

/-- One backward sweep eliminating dead pure definitions while updating live sets on the fly. -/
@[expose] public def elimDeadSweep (code : List (Instr Nat)) : List (Instr Nat) :=
  let (_, out) :=
    code.zipIdx.reverse.foldl
      (fun (live, arr) (instr, pc) =>
        let outSet := liveOutOf code live pc instr
        if let some dst := pureDefOf instr then
          if !outSet.contains dst then (live.set! pc outSet, arr.set! pc (.mov dst (.imm 0)))
          else (live.set! pc (unionSorted (usesOf instr) (outSet.filter (!· == dst))), arr)
        else
          let kept := outSet.filter fun x => !(defsOf instr).contains x
          (live.set! pc (unionSorted (usesOf instr) kept), arr))
      ((liveness code).toArray, code.toArray)
  out.toList

/-- Iterate dead-definition sweeps up to `fuel` times until fixpoint. -/
@[expose] public def elimDeadIter : Nat → List (Instr Nat) → List (Instr Nat)
  | 0, code => code
  | fuel + 1, code =>
    let next := elimDeadSweep code
    if next == code then code else elimDeadIter fuel next

/-- Validate that `code'` replaces only dead pure definitions of `code` by `mov dst 0`, witnessed
by the liveness sets `live`. -/
@[expose] public def checkDeadDefs (code code' : List (Instr Nat)) (live : List (List Nat)) : Bool :=
  code'.length == code.length &&
    code.zipIdx.all fun (instr, pc) =>
      let here := liveAt live pc
      match code'[pc]? with
      | some instr' =>
        if instr' == instr then
          (usesOf instr).all here.contains &&
            (successors code pc instr).all fun q =>
              (liveAt live q).all fun x => (defsOf instr).contains x || here.contains x
        else
          match pureDefOf instr with
          | some dst =>
            instr' == .mov dst (.imm 0) &&
              !(liveAt live (pc + 1)).contains dst && (liveAt live (pc + 1)).all here.contains
          | none => false
      | none => false

/-- Eliminate dead pure definitions from `code` when validated by `checkDeadDefs`. -/
@[expose] public def dropDeadDefs (code : List (Instr Nat)) : List (Instr Nat) :=
  let code' := elimDeadIter 4 code
  if checkDeadDefs code code' (liveness code') then code' else code

/-! ## Control-flow cleanup: unreachable masking and branch inversion -/

/-- The negated comparison, which holds exactly when `cmp` does not. -/
@[expose] public def invertCmp : Cmp → Cmp
  | .eq => .ne | .ne => .eq | .ult => .uge | .uge => .ult | .ule => .ugt | .ugt => .ule

/-- Whether falling through from `start` reaches `label l` via `tick 0`, `label`, or `mov 0 0`. -/
@[expose] public def fallThroughTo (code : List (Instr Nat)) (start l : Nat) : Bool :=
  match findLabel code l with
  | some target =>
    start ≤ target &&
      ((code.drop start).take (target - start)).all fun
        | .tick 0 | .label _ | .mov 0 (.loc 0) => true | _ => false
  | none => false

/-- Invert `jcmp` + `jmp` when the taken branch falls through, and drop fall-through `jmp`. -/
@[expose] public def invertFrom (code : List (Instr Nat)) :
    Nat → List (Instr Nat) → List (Instr Nat)
  | _, [] => []
  | pc, .jcmp cmp lhs rhs l1 :: .jmp l2 :: rest =>
    if fallThroughTo code (pc + 2) l1 then
      .jcmp (invertCmp cmp) lhs rhs l2 :: .mov 0 (.loc 0) :: invertFrom code (pc + 2) rest
    else .jcmp cmp lhs rhs l1 :: invertFrom code (pc + 1) (.jmp l2 :: rest)
  | pc, .jmp l :: rest =>
    (if fallThroughTo code (pc + 1) l then .mov 0 (.loc 0) else .jmp l) ::
      invertFrom code (pc + 1) rest
  | pc, instr :: rest => instr :: invertFrom code (pc + 1) rest

/-- Step function masking straight-line unreachable instructions after `jmp`/`ret`. -/
@[expose] public def stepMask (dead : Bool) (instr : Instr Nat) : Instr Nat × Bool :=
  match instr with
  | .label _ => (instr, false)
  | .tick _ => (instr, dead)
  | .jmp _ | .ret _ => (if dead then .mov 0 (.loc 0) else instr, true)
  | _ => (if dead then .mov 0 (.loc 0) else instr, dead)

/-- Mask straight-line unreachable instructions after `jmp` or `ret` to `mov 0 (loc 0)`. -/
@[expose] public def maskDead (code : List (Instr Nat)) : List (Instr Nat) :=
  Opt.forwardRewrite stepMask false code

/-- Target labels of a validated inverted `jcmp` + `jmp` pair at `pc`, if any. -/
@[expose] public def invertedPairTargets (arr arr' : Array (Instr Nat))
    (code' : List (Instr Nat)) (pc : Nat) : Option (Nat × Nat) :=
  match arr[pc]?, arr[pc + 1]?, arr'[pc]?, arr'[pc + 1]? with
  | some (.jcmp cmp a b l1), some (.jmp l2),
    some (.jcmp cmp' a' b' l2'), some (.mov 0 (.loc 0)) =>
    if cmp' == invertCmp cmp && a' == a && b' == b && l2' == l2 && fallThroughTo code' (pc + 2) l1
    then some (l1, l2) else none
  | _, _, _, _ => none

/-- Validate that every instruction in `code'` matches `code`, belongs to an inverted
`jcmp` + `jmp` pair, or turns a fall-through `jmp` into `mov 0 (loc 0)`. -/
@[expose] public def checkCfg (code code' : List (Instr Nat)) : Bool :=
  let arr := code.toArray
  let arr' := code'.toArray
  code'.length == code.length && code'.map labelOf == code.map labelOf &&
    code.zipIdx.all fun (instr, pc) =>
      arr'[pc]? == some instr ||
        (invertedPairTargets arr arr' code' pc).isSome ||
        (0 < pc && (invertedPairTargets arr arr' code' (pc - 1)).isSome) ||
        match instr, arr'[pc]? with
        | .jmp l, some (.mov 0 (.loc 0)) => fallThroughTo code' (pc + 1) l
        | _, _ => false

/-- Mask dead straight-line code, invert `jcmp` + `jmp` branches, and drop fall-through jumps. -/
@[expose] public def cleanCfg (code : List (Instr Nat)) : List (Instr Nat) :=
  let m1 := maskDead code
  let code' := invertFrom m1 0 m1
  if code' == m1 then m1
  else if checkCfg m1 code' then code' else m1

/-- Run local peephole, branch fusion, control-flow cleanup, and dead-definition elimination. -/
@[expose] public def rewriteCode (width : Nat) (code : List (Instr Nat)) : List (Instr Nat) :=
  dropDeadDefs (cleanCfg (forwardCode width code))

/-! ## Forward-pass structure and soundness -/

private theorem labelOf_emitMov (st : PeepState) (dst : Nat) (src : Operand Nat) :
    labelOf (emitMov st dst src).1 = none := by
  simp only [emitMov]; split <;> rfl

private theorem labelOf_stepInstr (width : Nat) (st : PeepState) (instr : Instr Nat) :
    labelOf (stepInstr width st instr).1 = labelOf instr := by
  cases instr <;> simp only [stepInstr]
  · exact labelOf_emitMov st _ _
  · split
    · exact labelOf_emitMov st _ _
    · rfl
  · rename_i cond _
    cases cond
    · simp only
      split
      · split <;> rfl
      · rfl
    · rfl
  all_goals rfl

private theorem rewriteFrom_findLabel (width : Nat) (st : PeepState) (code : List (Instr Nat)) (l : Nat) :
    findLabel (rewriteFrom width st code) l = findLabel code l :=
  findLabel_congr (Opt.forwardRewrite_labels (stepInstr width) (labelOf_stepInstr width) st code) l

/-- Every tracked equality `(dst, op)` holds under `vals`. -/
public def KnownHold {width : Nat} (vals : Nat → Word width) (known : Known) : Prop :=
  ∀ p ∈ known, vals p.1 = Operand.eval vals p.2

/-- Every tracked comparison `(dst, cmp, lhs, rhs)` holds as a 0/1 word under `vals`. -/
private def CmpHold {width : Nat} (vals : Nat → Word width) (cmps : Cmps) : Prop :=
  ∀ p ∈ cmps, vals p.1 = if p.2.1.eval (Operand.eval vals p.2.2.1) (Operand.eval vals p.2.2.2) then 1 else 0

/-- Combined block invariant for `PeepState`. -/
private structure StateHold {width : Nat} (vals : Nat → Word width) (st : PeepState) : Prop where
  /-- tracked equalities hold -/
  known : KnownHold vals st.known
  /-- tracked comparisons hold -/
  cmps : CmpHold vals st.cmps

private theorem lookup_mem {α : Type} {m : List (Nat × α)} {s : Nat} {v : α}
    (h : (m.find? (·.1 == s)).map (·.2) = some v) : (s, v) ∈ m := by
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨⟨s', v'⟩, hfind, rfl⟩ := h
  exact (by simpa using List.find?_some hfind : s' = s) ▸ List.mem_of_find?_eq_some hfind

private theorem eval_setVal_ne {width : Nat} (vals : Nat → Word width) {dst : Nat} (v : Word width)
    {op : Operand Nat} (hne : op ≠ .loc dst) :
    Operand.eval (setVal vals dst v) op = Operand.eval vals op := by
  cases op with | imm _ => rfl | loc s => exact ite_eq_right fun h => hne (by rw [h])

public theorem KnownHold.kill {width : Nat} {vals : Nat → Word width} {known : Known}
    (hold : KnownHold vals known) (dst : Nat) (v : Word width) :
    KnownHold (setVal vals dst v) (killKnown known dst) := fun p hp => by
  simp only [killKnown, List.mem_filter, Bool.and_eq_true, bne_iff_ne] at hp
  simp only [setVal, hp.2.1, ↓reduceIte, eval_setVal_ne vals v hp.2.2]; exact hold p hp.1

private theorem CmpHold.kill {width : Nat} {vals : Nat → Word width} {cmps : Cmps}
    (hold : CmpHold vals cmps) (dst : Nat) (v : Word width) :
    CmpHold (setVal vals dst v) (killCmps cmps dst) := fun p hp => by
  simp only [killCmps, List.mem_filter, Bool.and_eq_true, bne_iff_ne] at hp
  simp only [setVal, hp.2.1.1, ↓reduceIte, eval_setVal_ne vals v hp.2.1.2, eval_setVal_ne vals v hp.2.2]
  exact hold p hp.1

private theorem CmpHold.push {width : Nat} {vals : Nat → Word width} {cmps : Cmps}
    (hold : CmpHold vals cmps) (dst : Nat) (val : Word width)
    (cmp? : Option (Cmp × Operand Nat × Operand Nat))
    (hcmp : ∀ c l r, cmp? = some (c, l, r) →
      val = if c.eval (Operand.eval vals l) (Operand.eval vals r) then 1 else 0) :
    CmpHold (setVal vals dst val) (pushCmp cmps dst cmp?) := by
  have hkill := hold.kill dst val
  cases ho : cmp? with
  | none => simpa [pushCmp, ho] using hkill
  | some p =>
    rcases p with ⟨c, l, r⟩
    simp only [pushCmp]; split
    · rename_i hne; simp only [Bool.and_eq_true, bne_iff_ne] at hne
      intro q hq
      rcases List.mem_cons.mp (List.mem_of_mem_take hq) with rfl | hq'
      · dsimp only; rw [eval_setVal_ne _ _ hne.1, eval_setVal_ne _ _ hne.2]
        simpa [setVal] using hcmp c l r ho
      · exact hkill q hq'
    · exact hkill

public theorem KnownHold.push {width : Nat} {vals : Nat → Word width} {known : Known}
    (hold : KnownHold vals known) (dst : Nat) (src : Operand Nat) :
    KnownHold (setVal vals dst (Operand.eval vals src))
      (((dst, src) :: killKnown known dst).take knownLimit) := fun p hp => by
  rcases List.mem_cons.mp (List.mem_of_mem_take hp) with rfl | hp'
  · cases src with
    | imm _ => simp [setVal, Operand.eval]
    | loc s => by_cases hsd : s = dst <;> simp [setVal, Operand.eval, hsd]
  · exact hold.kill dst (Operand.eval vals src) p hp'

private theorem sameVal_eq {width : Nat} {vals : Nat → Word width} {known : Known}
    (hold : KnownHold vals known) {dst : Nat} {src : Operand Nat}
    (h : sameVal known dst src = true) : Operand.eval vals src = vals dst := by
  simp only [sameVal, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ((rfl | hdst) | hmatch)
  · rfl
  · exact (hold (dst, src) (lookup_mem hdst)).symm
  · cases src with
    | imm _ => simp at hmatch
    | loc s =>
      simp only [Bool.or_eq_true, beq_iff_eq] at hmatch
      rcases hmatch with hs | hboth
      · exact hold (s, .loc dst) (lookup_mem hs)
      · split at hboth <;> try contradiction
        rename_i a b ha hb; simp only [beq_iff_eq] at hboth; subst hboth
        exact (hold (s, a) (lookup_mem hb)).trans (hold (dst, a) (lookup_mem ha)).symm

private theorem setVal_self {width : Nat} (vals : Nat → Word width) (dst : Nat) :
    setVal vals dst (vals dst) = vals := by
  funext k; simp only [setVal]; split <;> simp_all

private theorem bitvec_ofNat_allOnes {width m : Nat} (_hw : 0 < width)
    (hm : m % 2 ^ width = 2 ^ width - 1) : BitVec.ofNat width m = BitVec.allOnes width := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat, hm, BitVec.toNat_allOnes]

private theorem bitvec_ofNat_allOnes_self (width : Nat) (hw : 0 < width) :
    BitVec.allOnes width = BitVec.ofNat width (2 ^ width - 1) :=
  (bitvec_ofNat_allOnes hw (Nat.mod_eq_of_lt (Nat.sub_lt (Nat.two_pow_pos width) Nat.zero_lt_one))).symm

private theorem simplifyBin_mask_eval {width : Nat} (vals : Nat → Word width) {op : BinOp}
    {lhs rhs res : Operand Nat} (hop : op = .band ∨ op = .bor)
    (h : simplifyBin width op lhs rhs = some res) :
    BinOp.eval op (Operand.eval vals lhs) (Operand.eval vals rhs) = Operand.eval vals res := by
  have step : ∀ {m : Nat} {out : Operand Nat},
      (if 0 < width && m % 2 ^ width == 2 ^ width - 1 then some out
       else if lhs == rhs then some lhs else none) = some res →
      (0 < width ∧ m % 2 ^ width = 2 ^ width - 1 ∧ res = out) ∨
        (Operand.eval vals lhs = Operand.eval vals rhs ∧ res = lhs) := fun ho => by
    split at ho
    · rename_i hm; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm
      cases ho; exact .inl ⟨hm.1, hm.2, rfl⟩
    · split at ho <;> cases ho
      rename_i heq; simp only [beq_iff_eq] at heq; exact .inr ⟨congrArg _ heq, rfl⟩
  rcases hop with rfl | rfl <;> simp only [simplifyBin] at h <;>
    (rcases lhs with _ | (_ | _) <;> rcases rhs with _ | (_ | _) <;> simp only at h) <;>
    first
    | (cases h; simp [BinOp.eval, Operand.eval])
    | (split at h <;> cases h; rename_i heq; simp only [beq_iff_eq] at heq; rw [heq];
       simp [BinOp.eval, Operand.eval])
    | (rcases step h with ⟨h1, h2, rfl⟩ | ⟨heq, rfl⟩
       · simp only [BinOp.eval, Operand.eval, bitvec_ofNat_allOnes h1 h2]
         first | (simp; done) | (rw [BitVec.or_allOnes]; exact bitvec_ofNat_allOnes_self width h1)
               | (rw [BitVec.allOnes_or]; exact bitvec_ofNat_allOnes_self width h1)
       · simp only [BinOp.eval, heq]; simp)

public theorem simplifyBin_eval {width : Nat} (vals : Nat → Word width) {op : BinOp}
    {lhs rhs res : Operand Nat} (h : simplifyBin width op lhs rhs = some res) :
    BinOp.eval op (Operand.eval vals lhs) (Operand.eval vals rhs) = Operand.eval vals res := by
  have hSelf : ∀ {out : Operand Nat},
      (if lhs == rhs then some out else none) = some res →
      Operand.eval vals lhs = Operand.eval vals rhs ∧ res = out := fun ho => by
    split at ho <;> cases ho; rename_i heq; simp only [beq_iff_eq] at heq; exact ⟨congrArg _ heq, rfl⟩
  cases op
  case band => exact simplifyBin_mask_eval vals (.inl rfl) h
  case bor => exact simplifyBin_mask_eval vals (.inr rfl) h
  case rol32 => simp [simplifyBin] at h
  case eq | ule | sle | ne | ult | slt =>
    simp only [simplifyBin] at h; obtain ⟨heq, rfl⟩ := hSelf h
    simp only [BinOp.eval, heq]; simp [Operand.eval, BitVec.sle, BitVec.slt]
  case sdiv | srem =>
    simp only [simplifyBin] at h; rcases lhs with _ | (_ | _) <;> cases h; simp [BinOp.eval, Operand.eval]
  case sub =>
    simp only [simplifyBin] at h
    rcases rhs with _ | (_ | _) <;> simp only at h <;>
      first | (cases h; simp [BinOp.eval, Operand.eval])
            | (obtain ⟨heq, rfl⟩ := hSelf h; simp only [BinOp.eval, heq]; simp [Operand.eval])
  case bxor =>
    simp only [simplifyBin] at h
    rcases lhs with _ | (_ | _) <;> rcases rhs with _ | (_ | _) <;> simp only at h <;>
      first | (cases h; simp [BinOp.eval, Operand.eval])
            | (obtain ⟨heq, rfl⟩ := hSelf h; simp only [BinOp.eval, heq]; simp [Operand.eval])
  case add | shl | shr | sar | mulhu =>
    simp only [simplifyBin] at h
    rcases lhs with _ | (_ | _) <;> rcases rhs with _ | (_ | _) <;> cases h <;> simp [BinOp.eval, Operand.eval]
  case mul | udiv | urem =>
    simp only [simplifyBin] at h
    rcases lhs with _ | (_ | _ | _) <;> rcases rhs with _ | (_ | _ | _) <;> cases h <;>
      (simp [BinOp.eval, Operand.eval];
       try (rintro rfl; exact Subsingleton.elim _ _);
       try (by_cases hw : width = 0; (subst hw; exact Subsingleton.elim _ _); simp [hw]))

private theorem cmpOfOp_eval {width : Nat} {op : BinOp} {cmp : Cmp} (h : cmpOfOp op = some cmp)
    (a b : Word width) : BinOp.eval op a b = if cmp.eval a b then 1 else 0 := by
  cases op <;> cases h <;> simp [BinOp.eval, Cmp.eval]

private theorem cmp_ite_ne_zero {width : Nat} (hw : 0 < width) (b : Bool) :
    ((if b then (1 : Word width) else 0) ≠ 0) ↔ b = true := by
  cases b with
  | false => simp
  | true =>
    have h10 : (1 : Word width) ≠ 0 := fun heq => by
      have ht : (1 : Word width).toNat = (0 : Word width).toNat := congrArg BitVec.toNat heq
      simp [Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega : width ≠ 0))] at ht
    simp only [ite_true, iff_true]; exact h10

private theorem step_emitMov {width : Nat} (setting : Setting Nat width)
    (code' : List (Instr Nat)) (state : State Nat width) (st : PeepState)
    (hold : StateHold state.vals st) {dst : Nat} {src : Operand Nat}
    (hget' : code'[state.pc]? = some (emitMov st dst src).1) :
    step setting code' state =
        some (state.next (setVal state.vals dst (Operand.eval state.vals src))) ∧
      StateHold (setVal state.vals dst (Operand.eval state.vals src))
        (emitMov st dst src).2 := by
  simp only [emitMov] at hget' ⊢; split
  · rename_i hsame; simp only [hsame, ↓reduceIte] at hget'
    have heq := sameVal_eq hold.known hsame
    rw [step_tick setting hget']
    exact ⟨by simp only [State.next, Nat.add_zero, heq, setVal_self], by simpa [heq, setVal_self] using hold⟩
  · rename_i hsame; simp only [hsame, Bool.false_eq_true, ↓reduceIte] at hget'
    rw [step_mov setting hget']
    refine ⟨rfl, hold.known.push dst src, hold.cmps.push dst _ _ fun c l r hc => ?_⟩
    cases src with
    | imm _ => simp at hc
    | loc s => exact hold.cmps (s, c, l, r) (lookup_mem hc)

/-- Data bundle for one forward peephole step between `code` and `code'`. -/
private structure PeepStepCtx (width : Nat) where
  /-- Machine setting used to evaluate instructions. -/
  setting : Setting Nat width
  /-- Original function instruction list. -/
  code : List (Instr Nat)
  /-- Forward-rewritten instruction list. -/
  code' : List (Instr Nat)
  /-- Machine state before executing the current instruction. -/
  state : State Nat width
  /-- Forward peephole facts tracked before the current instruction. -/
  st : PeepState
  /-- Instruction fetched at `state.pc` in `code`. -/
  instr : Instr Nat

/-- Proof-only preconditions for one forward peephole step. -/
private structure PeepStepPre {width : Nat} (ctx : PeepStepCtx width) : Prop where
  /-- Tracked slot equalities and comparisons hold in `ctx.state.vals`. -/
  hold : StateHold ctx.state.vals ctx.st
  /-- Rewriting preserves every label target index. -/
  hlabels : ∀ l, findLabel ctx.code' l = findLabel ctx.code l
  /-- `ctx.code` contains `ctx.instr` at `ctx.state.pc`. -/
  hget : ctx.code[ctx.state.pc]? = some ctx.instr
  /-- `ctx.code'` contains the rewritten instruction at `ctx.state.pc`. -/
  hget' : ctx.code'[ctx.state.pc]? = some (stepInstr width ctx.st ctx.instr).1

private theorem step_stepInstr_jnz_loc {width : Nat} (ctx : PeepStepCtx width)
    (pre : PeepStepPre ctx) {c l : Nat} (hinstr : ctx.instr = .jnz (.loc c) l) :
    step ctx.setting ctx.code' ctx.state = step ctx.setting ctx.code ctx.state ∧
      ∀ next,
        step ctx.setting ctx.code ctx.state = some (.running next) →
          (∃ lbl, ctx.code[next.pc]? = some (.label lbl)) ∨
            (next.pc = ctx.state.pc + 1 ∧
              StateHold next.vals (stepInstr width ctx.st ctx.instr).2) := by
  have hEmpty : ∀ {vals : Nat → Word width}, StateHold vals {} :=
    ⟨(fun _ hm => nomatch hm), (fun _ hm => nomatch hm)⟩
  have hget := pre.hget
  have hget' := pre.hget'
  rw [hinstr] at hget hget' ⊢
  simp only [stepInstr] at hget' ⊢
  by_cases hw : 0 < width
  · simp only [hw, ↓reduceIte] at hget' ⊢
    cases hlk : lookupCmp ctx.st.cmps c with
    | none =>
      simp only [hlk] at hget'
      exact Opt.step_unchanged_empty pre.hlabels hget hget' fun _ => hEmpty
    | some p =>
      rcases p with ⟨cmp, lhs, rhs⟩
      simp only [hlk] at hget'
      have hcond : (Operand.eval ctx.state.vals (.loc c) ≠ 0) ↔
          cmp.eval (Operand.eval ctx.state.vals lhs) (Operand.eval ctx.state.vals rhs) = true := by
        simp only [Operand.eval, pre.hold.cmps (c, cmp, lhs, rhs) (lookup_mem hlk)]
        exact cmp_ite_ne_zero hw _
      have hstep : step ctx.setting ctx.code' ctx.state = step ctx.setting ctx.code ctx.state := by
        rw [step_jcmp ctx.setting hget', step_jnz ctx.setting hget]
        by_cases hb :
            cmp.eval (Operand.eval ctx.state.vals lhs) (Operand.eval ctx.state.vals rhs) = true
        · rw [ite_eq_left hb, ite_eq_left (hcond.mpr hb)]
          simp [State.jump, pre.hlabels]
        · rw [ite_eq_right hb, ite_eq_right fun h => hb (hcond.mp h)]
      refine ⟨hstep, fun next h => ?_⟩
      rcases step_pc ctx.setting h with hpc | ⟨l', hfind⟩
      · exact .inr ⟨hpc, hEmpty⟩
      · exact .inl ⟨l', findLabel_get hfind⟩
  · simp only [hw, ↓reduceIte] at hget' ⊢
    exact Opt.step_unchanged_empty pre.hlabels hget hget' fun _ => hEmpty

private theorem step_stepInstr_bin {width dst : Nat} {op : BinOp} {lhs rhs : Operand Nat}
    (ctx : PeepStepCtx width) (pre : PeepStepPre ctx) (hinstr : ctx.instr = .bin dst op lhs rhs) :
    step ctx.setting ctx.code' ctx.state = step ctx.setting ctx.code ctx.state ∧
      ∀ next,
        step ctx.setting ctx.code ctx.state = some (.running next) →
          (∃ lbl, ctx.code[next.pc]? = some (.label lbl)) ∨
            (next.pc = ctx.state.pc + 1 ∧
              StateHold next.vals (stepInstr width ctx.st ctx.instr).2) := by
  have hget := pre.hget
  have hget' := pre.hget'
  rw [hinstr] at hget hget' ⊢
  simp only [stepInstr] at hget' ⊢
  cases hsim : simplifyBin width op lhs rhs with
  | none =>
    simp only [hsim] at hget'
    refine ⟨by rw [step_bin ctx.setting hget, step_bin ctx.setting hget'], fun next h => ?_⟩
    rw [step_bin ctx.setting hget] at h
    cases h
    refine .inr ⟨rfl, pre.hold.known.kill dst _, pre.hold.cmps.push dst _ _ fun c l r hc => ?_⟩
    obtain ⟨c', hc', heq⟩ := Option.map_eq_some_iff.mp hc
    cases heq
    exact cmpOfOp_eval hc' _ _
  | some res =>
    simp only [hsim] at hget'
    obtain ⟨hstep, hhold⟩ := step_emitMov ctx.setting ctx.code' ctx.state ctx.st pre.hold hget'
    have hbin : step ctx.setting ctx.code' ctx.state = step ctx.setting ctx.code ctx.state := by
      rw [step_bin ctx.setting hget, hstep, simplifyBin_eval ctx.state.vals hsim]
    refine ⟨hbin, fun next h => ?_⟩
    rw [step_bin ctx.setting hget] at h
    cases h
    rw [simplifyBin_eval ctx.state.vals hsim]
    exact .inr ⟨rfl, hhold⟩

private theorem step_stepInstr {width : Nat} (ctx : PeepStepCtx width) (pre : PeepStepPre ctx) :
    step ctx.setting ctx.code' ctx.state = step ctx.setting ctx.code ctx.state ∧
      ∀ next,
        step ctx.setting ctx.code ctx.state = some (.running next) →
          (∃ l, ctx.code[next.pc]? = some (.label l)) ∨
            (next.pc = ctx.state.pc + 1 ∧
              StateHold next.vals (stepInstr width ctx.st ctx.instr).2) := by
  have hEmpty : ∀ {vals : Nat → Word width}, StateHold vals {} :=
    ⟨(fun _ hm => nomatch hm), (fun _ hm => nomatch hm)⟩
  rcases ctx with ⟨setting, code, code', state, st, instr⟩
  rcases pre with ⟨hold, hlabels, hget, hget'⟩
  dsimp only at hold hlabels hget hget' ⊢
  cases instr with
  | mov dst src =>
    simp only [stepInstr] at hget' ⊢
    obtain ⟨hstep, hhold⟩ := step_emitMov setting code' state st hold hget'
    refine ⟨by rw [step_mov setting hget, hstep], fun next h => ?_⟩
    rw [step_mov setting hget] at h
    cases h
    exact .inr ⟨rfl, hhold⟩
  | bin dst op lhs rhs =>
    exact step_stepInstr_bin ⟨setting, code, code', state, st, .bin dst op lhs rhs⟩
      ⟨hold, hlabels, hget, hget'⟩ rfl
  | jnz cond l =>
    cases cond with
    | imm _ => exact Opt.step_unchanged_empty hlabels hget hget' fun _ => hEmpty
    | loc c =>
      exact step_stepInstr_jnz_loc ⟨setting, code, code', state, st, .jnz (.loc c) l⟩
        ⟨hold, hlabels, hget, hget'⟩ rfl
  | frameAddr dst _ =>
    exact Opt.step_unchanged_keep hlabels hget hget' fun next _ h => by
      rw [step_frameAddr setting hget] at h
      cases h
      exact ⟨hold.known.kill dst _, hold.cmps.kill dst _⟩
  | load dst w addr off =>
    exact Opt.step_unchanged_keep hlabels hget hget' fun next _ h => by
      rw [step_load setting hget] at h
      obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
      cases h
      exact ⟨hold.known.kill dst _, hold.cmps.kill dst _⟩
  | loadIdx dst w base idx sc off =>
    exact Opt.step_unchanged_keep hlabels hget hget' fun next _ h => by
      rw [step_loadIdx setting hget] at h
      obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
      cases h
      exact ⟨hold.known.kill dst _, hold.cmps.kill dst _⟩
  | tick _ =>
    exact Opt.step_unchanged_keep hlabels hget hget' fun next _ h => by
      rw [step_tick setting hget] at h
      cases h
      exact hold
  | store w addr off src =>
    exact Opt.step_unchanged_keep hlabels hget hget' fun next _ h => by
      rw [step_store setting hget] at h
      obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
      cases h
      exact hold
  | storeIdx w base idx sc off src =>
    exact Opt.step_unchanged_keep hlabels hget hget' fun next _ h => by
      rw [step_storeIdx setting hget] at h
      obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
      cases h
      exact hold
  | label _ | call sym args dsts cCall | syscall args dst | jmp _ | jcmp cmp a b l | ret _ =>
    exact Opt.step_unchanged_empty hlabels hget hget' fun _ => hEmpty

/-- Forward peephole and branch fusion preserves function behavior. -/
private theorem forwardCode_keeps (width : Nat) (fn : Fn Nat) :
    Opt.Keeps width fn (Opt.withCode fn (forwardCode width fn.code)) :=
  Opt.forwardRewrite_keeps (fun st k => StateHold st.vals k) {}
    (fun _ => ⟨(fun _ hm => nomatch hm), (fun _ hm => nomatch hm)⟩)
    (stepInstr width) (fun _ _ => rfl)
    (fun setting code state k instr hold hget hget' =>
      step_stepInstr ⟨setting, code, rewriteFrom width {} code, state, k, instr⟩
        ⟨hold, rewriteFrom_findLabel width {} code, hget, hget'⟩)
    fn

/-! ## Soundness of `dropDeadDefs` -/

private structure LiveAgree {width : Nat} (live : List (List Nat)) (old new : State Nat width) : Prop where
  pc : new.pc = old.pc
  mem : new.mem = old.mem
  world : new.world = old.world
  cost : new.cost = old.cost
  calls : new.calls = old.calls
  vals : ∀ x ∈ liveAt live old.pc, new.vals x = old.vals x

private def CfgAgree {width : Nat} (live : List (List Nat)) : Config Nat width → Config Nat width → Prop
  | .running o', .running n' => LiveAgree live o' n'
  | .returned out, .returned out' => out' = out
  | _, _ => False

private theorem eval_of_live {width : Nat} {v1 v2 : Nat → Word width} {here : List Nat}
    (h : ∀ x ∈ here, v2 x = v1 x) {op : Operand Nat}
    (hu : ∀ x ∈ operandLocs op, x ∈ here) : Operand.eval v2 op = Operand.eval v1 op := by
  cases op with | imm _ => rfl | loc s => exact h s (hu s (List.mem_singleton.mpr rfl))

private theorem evalList_of_live {width : Nat} {v1 v2 : Nat → Word width} {here : List Nat}
    (h : ∀ x ∈ here, v2 x = v1 x) {ops : List (Operand Nat)}
    (hu : ∀ x ∈ ops.flatMap operandLocs, x ∈ here) :
    Operand.evalList v2 ops = Operand.evalList v1 ops := by
  induction ops with
  | nil => rfl
  | cons op rest ih =>
    simp only [Operand.evalList, List.map_cons, List.cons.injEq]
    exact ⟨eval_of_live h fun x hx => hu x (List.mem_flatMap.mpr ⟨op, .head _, hx⟩),
      ih fun x hx => hu x (let ⟨o, ho, hxo⟩ := List.mem_flatMap.mp hx; List.mem_flatMap.mpr ⟨o, .tail _ ho, hxo⟩)⟩

private theorem setVals_isSome {width : Nat} {v1 v2 v1' : Nat → Word width}
    {dsts : List Nat} {rs : List (Word width)} (h1 : setVals v1 dsts rs = some v1') :
    ∃ v2', setVals v2 dsts rs = some v2' := by
  induction dsts generalizing v1 v2 rs with
  | nil => cases rs <;> simp [setVals] at h1 ⊢
  | cons _ _ ih => cases rs with | nil => simp [setVals] at h1 | cons _ _ => exact ih h1

private theorem setVals_agree {width : Nat} {v1 v2 v1' v2' : Nat → Word width}
    {dsts : List Nat} {rs : List (Word width)} {x : Nat}
    (h1 : setVals v1 dsts rs = some v1') (h2 : setVals v2 dsts rs = some v2')
    (hx : x ∈ dsts ∨ v2 x = v1 x) : v2' x = v1' x := by
  induction dsts generalizing v1 v2 rs with
  | nil => cases rs <;> simp [setVals] at h1 h2; subst h1 h2; exact hx.resolve_left (by simp)
  | cons d _ ih =>
    cases rs with
    | nil => simp [setVals] at h1
    | cons _ _ =>
      by_cases hxd : x = d
      · exact ih h1 h2 (.inr (by simp [setVal, hxd]))
      · exact ih h1 h2 (hx.elim (fun hm => .inl ((List.mem_cons.mp hm).resolve_left hxd))
          (fun heq => .inr (by simp [setVal, hxd, heq])))

/-- Extract the per-index check established by `checkDeadDefs` at `(pc, instr)`. -/
private theorem checkDeadDefs_at {code code' : List (Instr Nat)} {live : List (List Nat)}
    (ok : checkDeadDefs code code' live = true) {pc : Nat} {instr : Instr Nat}
    (hc : code[pc]? = some instr) :
    ∃ instr', code'[pc]? = some instr' ∧
      ((instr' = instr ∧
          (∀ x ∈ usesOf instr, (liveAt live pc).contains x = true) ∧
          (∀ q ∈ successors code pc instr, ∀ x ∈ liveAt live q,
            ((defsOf instr).contains x || (liveAt live pc).contains x) = true)) ∨
        (∃ dst, instr' = .mov dst (.imm 0) ∧ pureDefOf instr = some dst ∧
          (liveAt live (pc + 1)).contains dst = false ∧
          (∀ x ∈ liveAt live (pc + 1), (liveAt live pc).contains x = true))) := by
  simp only [checkDeadDefs, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
  have hpc := ok.2 (instr, pc) (by
    simp only [List.mem_iff_getElem?, List.getElem?_zipIdx, Option.map_eq_some_iff, Prod.mk.injEq]
    exact ⟨pc, instr, hc, rfl, by simp⟩)
  cases hc' : code'[pc]? with
  | none => simp [hc'] at hpc
  | some instr' =>
    refine ⟨instr', rfl, ?_⟩; simp only [hc'] at hpc
    by_cases heq : instr' = instr
    · subst heq; simp only [↓reduceIte, Bool.and_eq_true, List.all_eq_true] at hpc
      exact .inl ⟨rfl, hpc.1, hpc.2⟩
    · simp only [heq, ↓reduceIte] at hpc
      cases hpd : pureDefOf instr with
      | none => simp [hpd] at hpc
      | some dst =>
        rw [hpd] at hpc; dsimp only at hpc
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.all_eq_true] at hpc
        exact .inr ⟨dst, hpc.1.1, rfl, hpc.1.2, hpc.2⟩

private theorem checkDeadDefs_labels {code code' : List (Instr Nat)} {live : List (List Nat)}
    (ok : checkDeadDefs code code' live = true) : code'.map labelOf = code.map labelOf := by
  have hlen : code'.length = code.length := by
    simp only [checkDeadDefs, Bool.and_eq_true, beq_iff_eq] at ok; exact ok.1
  apply List.ext_getElem?; intro pc; simp only [List.getElem?_map]
  cases hc : code[pc]? with
  | none =>
    have hge : code'.length ≤ pc := by rw [hlen]; exact List.getElem?_eq_none_iff.mp hc
    rw [List.getElem?_eq_none hge]
  | some instr =>
    obtain ⟨instr', hc', ⟨rfl, _, _⟩ | ⟨dst, rfl, hpd, _, _⟩⟩ := checkDeadDefs_at ok hc
    · rw [hc']
    · rw [hc']; cases instr <;> first | rfl | simp [pureDefOf] at hpd

/-- Shared helper for `call` and `syscall` in `step_deadDefs_kept`. -/
private theorem step_deadDefs_effect {width : Nat} {live : List (List Nat)}
    {old new : State Nat width} (agree : LiveAgree live old new)
    {base1 base2 v1' : Nat → Word width} {dsts : List Nat} {rs : List (Word width)}
    {mem' : Memory} {world' : World} {step' : Option (Config Nat width)}
    (hv1' : setVals base1 dsts rs = some v1')
    (hstep' : ∀ v2', setVals base2 dsts rs = some v2' →
      step' = some (.running { pc := new.pc + 1, vals := v2', mem := mem', world := world', cost := new.cost, calls := new.calls + 1 }))
    (hbase : ∀ x ∈ liveAt live (old.pc + 1), x ∉ dsts → base2 x = base1 x) :
    ∃ cfg', step' = some cfg' ∧
      CfgAgree live (.running { old with pc := old.pc + 1, vals := v1', mem := mem', world := world', calls := old.calls + 1 }) cfg' := by
  obtain ⟨v2', hv2'⟩ := setVals_isSome (v2 := base2) hv1'
  exact ⟨_, hstep' v2' hv2',
    ⟨by simp [agree.pc], rfl, rfl, agree.cost, by simp [agree.calls], fun x hx =>
      setVals_agree hv1' hv2' (by by_cases hd : x ∈ dsts; exact .inl hd; exact .inr (hbase x hx hd))⟩⟩

/-- Helper for `step_deadDefs_kept` covering `mov`, `bin`, `frameAddr`, `load`, `loadIdx`,
`store`, `storeIdx`, `label`, and `tick`. -/
private theorem step_deadDefs_straight {width : Nat} (setting : Setting Nat width)
    {code code' : List (Instr Nat)} {live : List (List Nat)} {old new : State Nat width}
    (agree : LiveAgree live old new) {instr : Instr Nat} {cfg : Config Nat width}
    (hi : code[old.pc]? = some instr) (hj : code'[new.pc]? = some instr)
    (huse : ∀ op, (∀ x ∈ operandLocs op, x ∈ usesOf instr) →
      Operand.eval new.vals op = Operand.eval old.vals op)
    (hlive : ∀ {q : Nat}, q ∈ successors code old.pc instr → ∀ {v1 v2 : Nat → Word width},
      (∀ x ∈ liveAt live q, x ∈ defsOf instr → v2 x = v1 x) →
      (∀ x ∈ liveAt live q, x ∉ defsOf instr → v2 x = new.vals x ∧ v1 x = old.vals x) →
      ∀ x ∈ liveAt live q, v2 x = v1 x)
    (hstep : step setting code old = some cfg)
    (hstraight : match instr with
      | .mov .. | .bin .. | .frameAddr .. | .load .. | .loadIdx ..
      | .store .. | .storeIdx .. | .label _ | .tick _ => True
      | _ => False) :
    ∃ cfg', step setting code' new = some cfg' ∧ CfgAgree live cfg cfg' := by
  have hset1 : ∀ {dst : Nat} {val : Word width}, defsOf instr = [dst] →
      step setting code' new = some (new.next (setVal new.vals dst val)) →
      old.next (setVal old.vals dst val) = cfg →
      ∃ cfg', step setting code' new = some cfg' ∧ CfgAgree live cfg cfg' := fun hdefs hs' hcfg => by
    subst hcfg
    refine ⟨new.next (setVal new.vals _ _), hs',
      ⟨by simp [agree.pc], agree.mem, agree.world, agree.cost, agree.calls,
        hlive (by cases instr <;> simp_all [successors, defsOf])
          (fun _ _ hd => by rw [hdefs, List.mem_singleton] at hd; simp [setVal, hd])
          (fun _ _ hd => by rw [hdefs, List.mem_singleton] at hd; simp [setVal, hd])⟩⟩
  have hkeep : ∀ {m' c'}, defsOf instr = [] →
      step setting code' new = some (.running { new with pc := new.pc + 1, mem := m', cost := c' }) →
      Config.running { old with pc := old.pc + 1, mem := m', cost := c' } = cfg →
      ∃ cfg', step setting code' new = some cfg' ∧ CfgAgree live cfg cfg' := fun hd hs' hcfg => by
    subst hcfg
    exact ⟨_, hs', ⟨by simp [agree.pc], rfl, agree.world, rfl, agree.calls,
      hlive (by cases instr <;> simp_all [successors, defsOf])
        (fun _ _ h => by rw [hd] at h; cases h) (fun _ _ _ => ⟨rfl, rfl⟩)⟩⟩
  cases instr
  case mov dst src =>
    rw [step_mov setting hi] at hstep; cases hstep
    exact hset1 rfl (by rw [step_mov setting hj, huse src fun _ h => h]) rfl
  case bin dst op lhs rhs =>
    rw [step_bin setting hi] at hstep; cases hstep
    exact hset1 rfl (by rw [step_bin setting hj, huse lhs fun _ h => List.mem_append_left _ h,
      huse rhs fun _ h => List.mem_append_right _ h]) rfl
  case frameAddr dst off =>
    rw [step_frameAddr setting hi] at hstep; cases hstep
    exact hset1 rfl (step_frameAddr setting hj) rfl
  case load dst w addr off =>
    rw [step_load setting hi] at hstep; obtain ⟨v, hld, rfl⟩ := Option.map_eq_some_iff.mp hstep
    exact hset1 rfl (by rw [step_load setting hj, agree.mem, huse addr fun _ h => h, hld]; rfl) rfl
  case loadIdx dst w b idx sc off =>
    rw [step_loadIdx setting hi] at hstep; obtain ⟨v, hld, rfl⟩ := Option.map_eq_some_iff.mp hstep
    exact hset1 rfl (by rw [step_loadIdx setting hj, agree.mem,
      huse b fun _ h => List.mem_append_left _ h, huse idx fun _ h => List.mem_append_right _ h, hld]; rfl) rfl
  case store w addr off src =>
    rw [step_store setting hi] at hstep; obtain ⟨m', hst, rfl⟩ := Option.map_eq_some_iff.mp hstep
    exact hkeep rfl (by rw [step_store setting hj, agree.mem, huse addr fun _ h => List.mem_append_left _ h,
      huse src fun _ h => List.mem_append_right _ h, hst, Option.map_some, agree.cost]) rfl
  case storeIdx w b idx sc off src =>
    rw [step_storeIdx setting hi] at hstep; obtain ⟨m', hst, rfl⟩ := Option.map_eq_some_iff.mp hstep
    exact hkeep rfl (by rw [step_storeIdx setting hj, agree.mem,
      huse b fun _ h => List.mem_append_left _ (List.mem_append_left _ h),
      huse idx fun _ h => List.mem_append_left _ (List.mem_append_right _ h),
      huse src fun _ h => List.mem_append_right _ h, hst, Option.map_some, agree.cost]) rfl
  case label _ =>
    rw [step_label setting hi] at hstep; cases hstep
    exact hkeep rfl (by rw [step_label setting hj]; simp [State.next, agree.mem, agree.cost]) rfl
  case tick n =>
    rw [step_tick setting hi] at hstep; cases hstep
    exact hkeep rfl (by rw [step_tick setting hj, agree.mem, agree.cost]) rfl
  all_goals exact nomatch hstraight

/-- Helper for `step_deadDefs` when the instruction at `old.pc` is kept unchanged. -/
private theorem step_deadDefs_kept {width : Nat} (setting : Setting Nat width)
    {code code' : List (Instr Nat)} {live : List (List Nat)}
    (hlabels : ∀ l, findLabel code' l = findLabel code l) {old new : State Nat width}
    (agree : LiveAgree live old new) {instr : Instr Nat} {cfg : Config Nat width}
    (hi : code[old.pc]? = some instr) (hj : code'[new.pc]? = some instr)
    (huses : ∀ x ∈ usesOf instr, (liveAt live old.pc).contains x = true)
    (hsucc : ∀ q ∈ successors code old.pc instr, ∀ x ∈ liveAt live q,
      ((defsOf instr).contains x || (liveAt live old.pc).contains x) = true)
    (hstep : step setting code old = some cfg) :
    ∃ cfg', step setting code' new = some cfg' ∧ CfgAgree live cfg cfg' := by
  have huse : ∀ op, (∀ x ∈ operandLocs op, x ∈ usesOf instr) →
      Operand.eval new.vals op = Operand.eval old.vals op := fun op hm =>
    eval_of_live agree.vals fun x hx => List.contains_iff_mem.mp (huses x (hm x hx))
  have huseL : ∀ ops, (∀ x ∈ ops.flatMap operandLocs, x ∈ usesOf instr) →
      Operand.evalList new.vals ops = Operand.evalList old.vals ops := fun ops hm =>
    evalList_of_live agree.vals fun x hx => List.contains_iff_mem.mp (huses x (hm x hx))
  have hlive : ∀ {q : Nat}, q ∈ successors code old.pc instr → ∀ {v1 v2 : Nat → Word width},
      (∀ x ∈ liveAt live q, x ∈ defsOf instr → v2 x = v1 x) →
      (∀ x ∈ liveAt live q, x ∉ defsOf instr → v2 x = new.vals x ∧ v1 x = old.vals x) →
      ∀ x ∈ liveAt live q, v2 x = v1 x := by
    intro q hq v1 v2 hdef hkeep x hx
    by_cases hd : x ∈ defsOf instr
    · exact hdef x hx hd
    · obtain ⟨h2, h1⟩ := hkeep x hx hd
      have hm := (Bool.or_eq_true_iff.mp (hsucc q hq x hx)).resolve_left
        (by simpa [List.contains_iff_mem] using hd)
      rw [h2, h1, agree.vals x (List.contains_iff_mem.mp hm)]
  have hjump : ∀ l, defsOf instr = [] → old.jump code l = some cfg →
      (∀ q, findLabel code l = some q → q ∈ successors code old.pc instr) →
      ∃ cfg', new.jump code' l = some cfg' ∧ CfgAgree live cfg cfg' := fun l hd hjp hqs => by
    obtain ⟨q, hf, rfl⟩ := Option.map_eq_some_iff.mp hjp
    exact ⟨.running { new with pc := q }, by simp [State.jump, hlabels, hf],
      ⟨rfl, agree.mem, agree.world, agree.cost, agree.calls,
        hlive (hqs q hf) (fun _ _ h => by rw [hd] at h; cases h) (fun _ _ _ => ⟨rfl, rfl⟩)⟩⟩
  have hbranch : ∀ (cond : Prop) [Decidable cond] l, defsOf instr = [] →
      (if cond then old.jump code l else some (old.next old.vals)) = some cfg →
      step setting code' new = (if cond then new.jump code' l else some (new.next new.vals)) →
      old.pc + 1 ∈ successors code old.pc instr →
      (∀ q, findLabel code l = some q → q ∈ successors code old.pc instr) →
      ∃ cfg', step setting code' new = some cfg' ∧ CfgAgree live cfg cfg' := fun cond _ l hd hs hs' hf hqs => by
    by_cases hc : cond
    · rw [ite_eq_left hc] at hs; rw [hs', ite_eq_left hc]; exact hjump l hd hs hqs
    · rw [ite_eq_right hc] at hs; cases hs
      exact ⟨new.next new.vals, by rw [hs', ite_eq_right hc],
        ⟨by simp [agree.pc], agree.mem, agree.world, agree.cost, agree.calls,
          hlive hf (fun _ _ h => by rw [hd] at h; cases h) (fun _ _ _ => ⟨rfl, rfl⟩)⟩⟩
  cases instr
  case jmp l =>
    rw [step_jmp setting hi] at hstep; rw [step_jmp setting hj]
    exact hjump l rfl hstep fun q hq => by simp [successors, hq]
  case jnz cond l =>
    rw [step_jnz setting hi] at hstep
    exact hbranch _ l rfl hstep (by rw [step_jnz setting hj, huse cond fun _ h => h])
      (by simp [successors]) fun q hq => by simp [successors, hq]
  case jcmp cmp lhs rhs l =>
    rw [step_jcmp setting hi] at hstep
    exact hbranch _ l rfl hstep
      (by rw [step_jcmp setting hj, huse lhs fun _ h => List.mem_append_left _ h,
        huse rhs fun _ h => List.mem_append_right _ h])
      (by simp [successors]) fun q hq => by simp [successors, hq]
  case call sym args dsts cCall =>
    rw [step_call setting hi] at hstep
    obtain ⟨out, hout, hset⟩ := Option.bind_eq_some_iff.mp hstep
    obtain ⟨v1', hv1', rfl⟩ := Option.map_eq_some_iff.mp hset
    exact step_deadDefs_effect agree hv1'
      (fun v2' hv2' => by rw [step_call setting hj, agree.world, agree.mem, huseL args fun _ h => h, hout,
        Option.bind_some, hv2', Option.map_some])
      (fun x hx hd => by
        have hm := (Bool.or_eq_true_iff.mp (hsucc (old.pc + 1) (by simp [successors]) x hx)).resolve_left
          (by simpa [defsOf, List.contains_iff_mem] using hd)
        simp [agree.calls, agree.vals x (List.contains_iff_mem.mp hm)])
  case syscall args dst =>
    rw [step_syscall setting hi] at hstep
    obtain ⟨out, hout, hset⟩ := Option.bind_eq_some_iff.mp hstep
    obtain ⟨v1', hv1', rfl⟩ := Option.map_eq_some_iff.mp hset
    exact step_deadDefs_effect agree hv1'
      (fun v2' hv2' => by rw [step_syscall setting hj, agree.world, agree.mem, huseL args fun _ h => h, hout,
        Option.bind_some, hv2', Option.map_some])
      (fun x hx hd => by
        have hm := (Bool.or_eq_true_iff.mp (hsucc (old.pc + 1) (by simp [successors]) x hx)).resolve_left
          (by simpa [defsOf, List.contains_iff_mem] using hd)
        exact agree.vals x (List.contains_iff_mem.mp hm))
  case ret vals =>
    rw [step_ret setting hi] at hstep; cases hstep
    exact ⟨_, step_ret setting hj, by simp [CfgAgree, agree.mem, agree.world, agree.cost, huseL vals fun _ h => h]⟩
  all_goals exact step_deadDefs_straight setting agree hi hj huse hlive hstep trivial

private theorem step_deadDefs {width : Nat} (setting : Setting Nat width)
    {code code' : List (Instr Nat)} {live : List (List Nat)}
    (ok : checkDeadDefs code code' live = true) {old new : State Nat width}
    (agree : LiveAgree live old new) {cfg : Config Nat width}
    (hstep : step setting code old = some cfg) :
    ∃ cfg', step setting code' new = some cfg' ∧ CfgAgree live cfg cfg' := by
  have hlabels : ∀ l, findLabel code' l = findLabel code l :=
    findLabel_congr (checkDeadDefs_labels ok)
  cases hi : code[old.pc]? with
  | none => rw [step_none setting hi] at hstep; cases hstep
  | some instr =>
    obtain ⟨instr', hj0, ⟨rfl, huses, hsucc⟩ | ⟨dst, rfl, hpd, hnd, hsub⟩⟩ := checkDeadDefs_at ok hi
    · exact step_deadDefs_kept setting hlabels agree hi (agree.pc ▸ hj0) huses hsucc hstep
    · have hj : code'[new.pc]? = some (.mov dst (.imm 0)) := agree.pc ▸ hj0
      have hstep' : step setting code' new =
          some (new.next (setVal new.vals dst (BitVec.ofNat width 0))) := by
        rw [step_mov setting hj]; rfl
      have finish : ∀ {val : Word width}, old.next (setVal old.vals dst val) = cfg →
          ∃ cfg', step setting code' new = some cfg' ∧ CfgAgree live cfg cfg' := fun hcfg => by
        subst hcfg
        refine ⟨new.next (setVal new.vals dst (BitVec.ofNat width 0)), hstep',
          ⟨by simp [agree.pc], agree.mem, agree.world, agree.cost, agree.calls, fun x hx => ?_⟩⟩
        have hne : x ≠ dst := fun h => by subst h; rw [List.contains_iff_mem.mpr hx] at hnd; cases hnd
        simp only [setVal, hne, ↓reduceIte]; exact agree.vals x (List.contains_iff_mem.mp (hsub x hx))
      cases instr <;> simp only [pureDefOf, Option.some.injEq, reduceCtorEq] at hpd
      · subst hpd; rw [step_mov setting hi] at hstep; cases hstep; exact finish rfl
      · subst hpd; rw [step_bin setting hi] at hstep; cases hstep; exact finish rfl
      · subst hpd; rw [step_frameAddr setting hi] at hstep; cases hstep; exact finish rfl

private theorem runSteps_deadDefs {width : Nat} (setting : Setting Nat width)
    {code code' : List (Instr Nat)} {live : List (List Nat)}
    (ok : checkDeadDefs code code' live = true) (out : Returned width) :
    ∀ (steps : Nat) (old new : State Nat width),
      LiveAgree live old new →
        runSteps setting code steps (.running old) = some (.returned out) →
        runSteps setting code' steps (.running new) = some (.returned out)
  | 0, _, _, _, h => by cases h
  | steps + 1, old, new, agree, h => by
    simp only [runSteps] at h ⊢
    cases hs : step setting code old with
    | none => simp [hs] at h
    | some cfg =>
      obtain ⟨cfg', hs', hagr⟩ := step_deadDefs setting ok agree hs
      rw [hs']
      cases cfg <;> cases cfg' <;>
        first
        | (cases hagr; done)
        | exact runSteps_deadDefs setting ok out steps _ _ hagr (by simpa [hs] using h)
        | (cases hagr; simpa [hs] using h)

/-- Validated dead-definition elimination preserves function behavior. -/
private theorem dropDeadDefs_keeps {width : Nat} (fn : Fn Nat) :
    Opt.Keeps width fn (Opt.withCode fn (dropDeadDefs fn.code)) := by
  simp only [dropDeadDefs]
  split
  · rename_i ok
    exact Opt.keeps_of_runSteps fun setting state steps out _ hrun =>
      ⟨steps, runSteps_deadDefs setting ok out steps state state
        ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩ hrun⟩
  · exact Opt.Keeps.refl width fn

/-! ## Soundness of `cleanCfg` -/

private theorem invertCmp_eval {width : Nat} (c : Cmp) (a b : Word width) :
    (invertCmp c).eval a b = !c.eval a b := by
  cases c <;> simp [invertCmp, Cmp.eval, bne, ← decide_not, Nat.not_lt, Nat.not_le]

private theorem runSteps_skipNops {width : Nat} (setting : Setting Nat width)
    (code : List (Instr Nat)) (st : State Nat width) :
    ∀ d s, s + d ≤ code.length →
      ((code.drop s).take d).all
        (fun | .tick 0 | .label _ | .mov 0 (.loc 0) => true | _ => false) = true →
      runSteps setting code d (.running { st with pc := s }) =
        some (.running { st with pc := s + d })
  | 0, _, _, _ => by simp [runSteps]
  | d + 1, s, hle, hall => by
    have hs : s < code.length := by omega
    rw [List.drop_eq_getElem_cons hs, List.take_succ_cons, List.all_cons, Bool.and_eq_true] at hall
    have hnext := runSteps_skipNops setting code st d (s + 1) (by omega) hall.2
    have hget : code[s]? = some code[s] := List.getElem?_eq_getElem hs
    cases hci : code[s] with
    | label _ =>
      rw [hci] at hget
      rw [runSteps, step_label setting hget]
      simpa [State.next, Nat.add_assoc, Nat.add_comm 1 d] using hnext
    | tick n =>
      rcases n with _ | _
      · rw [hci] at hget
        rw [runSteps, step_tick setting hget]
        simpa [State.next, Nat.add_assoc, Nat.add_comm 1 d] using hnext
      · simp [hci] at hall
    | mov dst src =>
      rcases dst with _ | _ <;> rcases src with (_ | _) | _ <;> simp only [hci] at hall
      · rw [hci] at hget
        rw [runSteps, step_mov setting hget]
        simpa [State.next, Operand.eval, setVal_self, Nat.add_assoc, Nat.add_comm 1 d] using hnext
      all_goals cases hall.1
    | _ => simp [hci] at hall

private theorem fallThroughTo_runs {width : Nat} (setting : Setting Nat width)
    (code : List (Instr Nat)) {start l : Nat} (h : fallThroughTo code start l = true)
    (st : State Nat width) :
    ∃ q, findLabel code l = some q ∧
      runSteps setting code (q - start) (.running { st with pc := start }) =
        some (.running { st with pc := q }) := by
  simp only [fallThroughTo] at h
  cases hf : findLabel code l with
  | none => simp [hf] at h
  | some q =>
    simp only [hf, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨q, rfl, by
      have := (List.getElem?_eq_some_iff.mp (findLabel_get hf)).1
      simpa [Nat.add_sub_of_le h.1] using
        runSteps_skipNops setting code st (q - start) start (by omega) h.2⟩

private theorem invertCmp_ne (c : Cmp) : invertCmp c ≠ c := by
  cases c <;> decide

private theorem invertedPair_none_of_same {code code' : List (Instr Nat)} {pc : Nat}
    (hsame : code'[pc]? = code[pc]?) :
    invertedPairTargets code.toArray code'.toArray code' pc = none := by
  unfold invertedPairTargets
  simp only [List.getElem?_toArray, hsame]
  split
  · next cmp a b l1 l2 cmp' a' b' l2' h1 _ h2 _ =>
    cases h1.symm.trans h2
    simp [Ne.symm (invertCmp_ne cmp)]
  · rfl

private theorem labelOf_stepMask (d : Bool) (instr : Instr Nat) :
    labelOf (stepMask d instr).1 = labelOf instr := by
  cases instr <;> simp only [stepMask] <;> try split <;> rfl

private theorem maskDead_keeps {width : Nat} (fn : Fn Nat) :
    Opt.Keeps width fn (Opt.withCode fn (maskDead fn.code)) := by
  refine Opt.forwardRewrite_keeps (fun _ d => d = false) false (fun _ => rfl) stepMask
    (fun _ _ => rfl) ?_ fn
  intro setting code state d instr hd hget hget'
  subst hd
  have hfl := findLabel_congr (Opt.forwardRewrite_labels stepMask labelOf_stepMask false code)
  have hsame : (stepMask false instr).1 = instr := by cases instr <;> rfl
  rw [hsame] at hget'
  refine ⟨step_congr setting (by rw [hget', hget]) hfl, fun next hstep => ?_⟩
  cases instr with
  | jmp l =>
    rw [step_jmp setting hget] at hstep
    obtain ⟨q, hfq, heq⟩ := Option.map_eq_some_iff.mp hstep
    cases heq
    exact .inl ⟨l, findLabel_get hfq⟩
  | ret _ =>
    rw [step_ret setting hget] at hstep
    cases hstep
  | _ =>
    rcases step_pc setting hstep with hpc | ⟨l', hf⟩
    · exact .inr ⟨hpc, rfl⟩
    · exact .inl ⟨l', findLabel_get hf⟩

private def NotSecond (code code' : List (Instr Nat)) (pc : Nat) : Prop :=
  pc = 0 ∨ invertedPairTargets code.toArray code'.toArray code' (pc - 1) = none

private theorem notSecond_of_findLabel {code code' : List (Instr Nat)} {l q : Nat}
    (hf : findLabel code l = some q) : NotSecond code code' q := by
  cases q with
  | zero => exact .inl rfl
  | succ k =>
    refine .inr ?_
    unfold invertedPairTargets
    simp only [List.getElem?_toArray, Nat.add_sub_cancel, findLabel_get hf]
    split <;> first | simp_all | rfl

private theorem runSteps_invertJcmp {width s : Nat} {code code' : List (Instr Nat)}
    {out : Returned width} {st : State Nat width} (setting : Setting Nat width) :
    (∀ l, findLabel code' l = findLabel code l) →
    (∀ m, m < s + 1 → ∀ st', NotSecond code code' st'.pc →
      runSteps setting code m (.running st') = some (.returned out) →
      ∃ steps', runSteps setting code' steps' (.running st') = some (.returned out)) →
    (invertedPairTargets code.toArray code'.toArray code' st.pc).isSome = true →
    runSteps setting code (s + 1) (.running st) = some (.returned out) →
    ∃ steps', runSteps setting code' steps' (.running st) = some (.returned out) := by
  intro hfl ih hp hrun
  unfold invertedPairTargets at hp
  simp only [List.getElem?_toArray] at hp
  split at hp
  · next cmp a b l1 l2 cmp' a' b' l2' h1 hc1 hj hc1' =>
    split at hp
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨hc12, hft⟩ := hc
      obtain ⟨hc1', rfl⟩ := hc12
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hc1'
      simp only [runSteps, step_jcmp setting h1] at hrun
      by_cases hc' : cmp.eval (Operand.eval st.vals a') (Operand.eval st.vals b') = true
      · rw [ite_eq_left hc'] at hrun
        obtain ⟨q, hfq, hrft⟩ := fallThroughTo_runs setting code' hft st
        have hfq0 : findLabel code l1 = some q := (hfl l1).symm.trans hfq
        simp only [State.jump, hfq0, Option.map_some] at hrun
        obtain ⟨ns, hns⟩ := ih s (Nat.lt_succ_self s) { st with pc := q }
          (notSecond_of_findLabel hfq0) hrun
        refine ⟨((q - (st.pc + 2)) + ns) + 2, ?_⟩
        rw [runSteps, step_jcmp setting hj, invertCmp_eval, ite_eq_right (by simp [hc'])]
        simp only [State.next, runSteps,
          step_mov setting (state := { st with pc := st.pc + 1 }) hc1', Operand.eval, setVal_self]
        rw [runSteps_add, hrft]
        exact hns
      · rw [ite_eq_right hc'] at hrun
        cases s with
        | zero => cases hrun
        | succ s' =>
          simp only [State.next, runSteps,
            step_jmp setting (state := { st with pc := st.pc + 1 }) hc1, State.jump] at hrun
          cases hf2 : findLabel code l2' with
          | none => simp [hf2] at hrun
          | some q =>
            simp only [hf2, Option.map_some] at hrun
            obtain ⟨ns, hns⟩ := ih s' (by omega) { st with pc := q }
              (notSecond_of_findLabel hf2) hrun
            refine ⟨ns + 1, ?_⟩
            rw [runSteps, step_jcmp setting hj, invertCmp_eval, ite_eq_left (by simp [hc'])]
            simp [State.jump, hfl, hf2, hns]
    · cases hp
  · cases hp

private theorem runSteps_sameStep {width s : Nat} {code code' : List (Instr Nat)}
    {out : Returned width} {st : State Nat width} {instr : Instr Nat}
    (setting : Setting Nat width) :
    (∀ l, findLabel code' l = findLabel code l) →
    (∀ m, m < s + 1 → ∀ st', NotSecond code code' st'.pc →
      runSteps setting code m (.running st') = some (.returned out) →
      ∃ steps', runSteps setting code' steps' (.running st') = some (.returned out)) →
    code[st.pc]? = some instr → code'[st.pc]? = some instr →
    runSteps setting code (s + 1) (.running st) = some (.returned out) →
    ∃ steps', runSteps setting code' steps' (.running st) = some (.returned out) := by
  intro hfl ih hi hsame hrun
  have hstep := step_congr setting (by rw [hsame, hi]) hfl
  simp only [runSteps] at hrun
  cases hs : step setting code st with
  | none => simp [hs] at hrun
  | some cfg =>
    simp only [hs] at hrun
    cases cfg with
    | returned out' =>
      simp only [runSteps_returned, Option.some.injEq] at hrun
      cases hrun
      exact ⟨1, by simp [runSteps, hstep, hs]⟩
    | running nxt =>
      have hnsNxt : NotSecond code code' nxt.pc := by
        rcases step_pc setting hs with hpc | ⟨_, hf⟩
        · right
          rw [hpc]
          exact invertedPair_none_of_same (hsame.trans hi.symm)
        · exact notSecond_of_findLabel hf
      obtain ⟨ns, hns⟩ := ih s (Nat.lt_succ_self s) nxt hnsNxt hrun
      exact ⟨ns + 1, by simp [runSteps, hstep, hs, hns]⟩

private theorem runSteps_checkCfg {width : Nat} (setting : Setting Nat width)
    {code code' : List (Instr Nat)} (ok : checkCfg code code' = true) (out : Returned width) :
    ∀ (steps : Nat) (st : State Nat width),
      NotSecond code code' st.pc →
      runSteps setting code steps (.running st) = some (.returned out) →
      ∃ steps', runSteps setting code' steps' (.running st) = some (.returned out) := by
  have hok := ok
  simp only [checkCfg, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hok
  have hfl : ∀ l, findLabel code' l = findLabel code l := findLabel_congr hok.1.2
  intro steps
  induction steps using Nat.strongRecOn with
  | ind steps ih =>
    intro st hns0 hrun0
    cases steps with
    | zero => cases hrun0
    | succ s =>
      cases hi : code[st.pc]? with
      | none => simp [runSteps, step_none setting hi] at hrun0
      | some instr =>
        have hcheck := hok.2 (instr, st.pc) (List.mem_iff_getElem?.mpr
          ⟨st.pc, by simp [List.getElem?_zipIdx, hi]⟩)
        simp only [Bool.or_eq_true, beq_iff_eq, List.getElem?_toArray] at hcheck
        rcases hcheck with ((hsame | hpair) | hprev) | hjmp
        · exact runSteps_sameStep setting hfl ih hi hsame hrun0
        · exact runSteps_invertJcmp setting hfl ih hpair hrun0
        · rcases hns0 with h | h <;> simp [h] at hprev
        · split at hjmp <;> try cases hjmp
          rename_i l hj
          simp only [runSteps, step_jmp setting hi] at hrun0
          obtain ⟨q, hfq, hrft⟩ := fallThroughTo_runs setting code' hjmp st
          have hfq0 : findLabel code l = some q := (hfl l).symm.trans hfq
          simp only [State.jump, hfq0, Option.map_some] at hrun0
          obtain ⟨ns, hns⟩ := ih s (Nat.lt_succ_self s) { st with pc := q }
            (notSecond_of_findLabel hfq0) hrun0
          refine ⟨((q - (st.pc + 1)) + ns) + 1, ?_⟩
          simp only [runSteps, step_mov setting hj, State.next, Operand.eval, setVal_self]
          rw [runSteps_add, hrft]
          exact hns

private theorem cleanCfg_keeps {width : Nat} (fn : Fn Nat) :
    Opt.Keeps width fn (Opt.withCode fn (cleanCfg fn.code)) := by
  refine (maskDead_keeps fn).trans ?_
  dsimp only [cleanCfg]
  split
  · exact Opt.Keeps.refl width _
  · split
    · exact Opt.keeps_of_runSteps fun setting st steps out hpc hrun =>
        runSteps_checkCfg setting ‹_› out steps st (.inl hpc) hrun
    · exact Opt.Keeps.refl width _

/-- **What a function returns, it returns after local peephole, branch fusion, control-flow
cleanup, and dead-definition optimization.** -/
public theorem rewriteCode_keeps (width : Nat) (fn : Fn Nat) :
    Opt.Keeps width fn (Opt.withCode fn (rewriteCode width fn.code)) :=
  (forwardCode_keeps width fn).trans
    ((cleanCfg_keeps (Opt.withCode fn (forwardCode width fn.code))).trans
      (dropDeadDefs_keeps (Opt.withCode fn (cleanCfg (forwardCode width fn.code)))))

/-- The verified optimiser pass for local peephole, branch fusion, and dead-definition
elimination. -/
@[expose] public def pass (width : Nat) : Opt.Pass width :=
  { name := "peephole"
    run := fun fn => rewriteCode width fn.code
    trust := .proved fun fn => rewriteCode_keeps width fn
    grows := false
    keepsTicks := true }

end Millipede.Backend.Peephole
