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
public abbrev Known :=
  List (Nat × Operand Nat)

/-- Association list mapping slots to comparisons whose 0/1 result they hold. -/
public abbrev Cmps :=
  List (Nat × Cmp × Operand Nat × Operand Nat)

/-- Per-block state tracked by the forward peephole pass. -/
public structure PeepState where
  /-- slots known equal to an operand -/
  known : Known := []
  /-- slots holding the 0/1 result of a comparison -/
  cmps : Cmps := []
  deriving Inhabited

/-- Maximum number of tracked equalities or comparisons per block to keep the pass linear. -/
@[expose]
public def knownLimit : Nat :=
  32

/-- Look up the value recorded for `s` in a slot association list. -/
public abbrev lookupKnown (known : Known) (s : Nat) : Option (Operand Nat) :=
  Opt.FactMap.lookup known s

/-- Look up the comparison recorded for `s`. -/
public abbrev lookupCmp (cmps : Cmps) (s : Nat) : Option (Cmp × Operand Nat × Operand Nat) :=
  Opt.FactMap.lookup cmps s

/-- Drop every equality mentioning `dst`. -/
@[expose]
public def killKnown (known : Known) (dst : Nat) : Known :=
  known.filter fun p => p.1 != dst && p.2 != .loc dst

/-- Drop every comparison mentioning `dst` as destination or operand. -/
@[expose]
public def killCmps (cmps : Cmps) (dst : Nat) : Cmps :=
  cmps.filter fun p => p.1 != dst && p.2.2.1 != .loc dst && p.2.2.2 != .loc dst

/-- Update `cmps` after writing `dst`, optionally recording a new comparison fact. -/
@[expose]
public def pushCmp (cmps : Cmps) (dst : Nat) (cmp? : Option (Cmp × Operand Nat × Operand Nat)) :
    Cmps :=
  let cmps1 := killCmps cmps dst
  match cmp? with
  | some (c, l, r) =>
    if l != .loc dst && r != .loc dst then ((dst, c, l, r) :: cmps1).take knownLimit else cmps1
  | none => cmps1

/-- Drop every fact mentioning `dst`. -/
@[expose]
public def PeepState.kill (st : PeepState) (dst : Nat) : PeepState :=
  { known := killKnown st.known dst, cmps := killCmps st.cmps dst }

/-- Whether `dst` is already known to hold the same word as `src`. -/
@[expose]
public def sameVal (known : Known) (dst : Nat) (src : Operand Nat) : Bool :=
  src == .loc dst || lookupKnown known dst == some src ||
    match src with
    | .loc s =>
      lookupKnown known s == some (.loc dst) ||
        match lookupKnown known dst, lookupKnown known s with
        | some a, some b => a == b
        | _, _ => false
    | .imm _ => false

/-- The conditional-jump comparison corresponding to a comparison `BinOp`, if any. -/
@[expose]
public def cmpOfOp : BinOp → Option Cmp
  | .eq => some .eq
  | .ne => some .ne
  | .ult => some .ult
  | .ule => some .ule
  | _ => none

/-- Simplify a binary operation to an operand when an algebraic identity applies. -/
@[expose]
public def simplifyBin (width : Nat) (op : BinOp) (lhs rhs : Operand Nat) : Option (Operand Nat) :=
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
@[expose]
public def emitMov (st : PeepState) (dst : Nat) (src : Operand Nat) : Instr Nat × PeepState :=
  if sameVal st.known dst src then (.tick 0, st)
  else
    let cmp? :=
      match src with
      | .loc s => lookupCmp st.cmps s
      | .imm _ => none
    (.mov dst src,
      { known := ((dst, src) :: killKnown st.known dst).take knownLimit
        cmps := pushCmp st.cmps dst cmp? })

/-- Rewrite one instruction under `st` and produce the updated block state. -/
@[expose]
public def stepInstr (width : Nat) (st : PeepState) (instr : Instr Nat) : Instr Nat × PeepState :=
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
      (instr,
        { known := killKnown st.known dst
          cmps := pushCmp st.cmps dst ((cmpOfOp op).map fun c => (c, lhs, rhs)) })

/-- Rewrite code forward from `st`, returning the rewritten instructions. -/
@[expose]
public def rewriteFrom (width : Nat) (st : PeepState) (code : List (Instr Nat)) :
    List (Instr Nat) :=
  Opt.forwardRewrite (stepInstr width) st code

/-- Run the forward peephole and branch-fusion pass on `code`. -/
@[expose]
public def forwardCode (width : Nat) (code : List (Instr Nat)) : List (Instr Nat) :=
  rewriteFrom width {} code

/-! ## Validated dead-definition elimination -/

/-- Destination slot of a pure register-defining instruction replaceable by `mov dst 0` when dead. -/
public abbrev pureDefOf : Instr Nat → Option Nat :=
  Opt.pureDefOf

/-- Slots live before `pc`, empty past the end of the list. -/
public abbrev liveAt (live : List (List Nat)) (pc : Nat) : List Nat :=
  Opt.liveAt live pc

/-- One backward sweep eliminating dead pure definitions while updating live sets on the fly. -/
@[expose]
public def elimDeadSweep (code : List (Instr Nat)) : List (Instr Nat) :=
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
@[expose]
public def elimDeadIter : Nat → List (Instr Nat) → List (Instr Nat)
  | 0, code => code
  | fuel + 1, code =>
    let next := elimDeadSweep code
    if next == code then code else elimDeadIter fuel next

/-- Validate that `code'` replaces only dead pure definitions of `code` by `mov dst 0`, witnessed
by the liveness sets `live`. -/
@[expose]
public def checkDeadDefs (code code' : List (Instr Nat)) (live : List (List Nat)) : Bool :=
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
            instr' == .mov dst (.imm 0) && !(liveAt live (pc + 1)).contains dst &&
              (liveAt live (pc + 1)).all here.contains
          | none => false
      | none => false

/-- Eliminate dead pure definitions from `code` when validated by `checkDeadDefs`. -/
@[expose]
public def dropDeadDefs (code : List (Instr Nat)) : List (Instr Nat) :=
  let code' := elimDeadIter 4 code
  if checkDeadDefs code code' (liveness code') then code' else code

/-! ## Control-flow cleanup: unreachable masking and branch inversion -/

/-- The negated comparison, which holds exactly when `cmp` does not. -/
@[expose]
public def invertCmp : Cmp → Cmp
  | .eq => .ne
  | .ne => .eq
  | .ult => .uge
  | .uge => .ult
  | .ule => .ugt
  | .ugt => .ule

/-- Whether falling through from `start` reaches `label l` via `tick 0`, `label`, or `mov 0 0`. -/
@[expose]
public def fallThroughTo (code : List (Instr Nat)) (start l : Nat) : Bool :=
  match findLabel code l with
  | some target =>
    start ≤ target &&
      ((code.drop start).take (target - start)).all fun
        | .tick 0 | .label _ | .mov 0 (.loc 0) => true
        | _ => false
  | none => false

/-- Invert `jcmp` + `jmp` when the taken branch falls through, and drop fall-through `jmp`. -/
@[expose]
public def invertFrom (code : List (Instr Nat)) : Nat → List (Instr Nat) → List (Instr Nat)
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
@[expose]
public def stepMask (dead : Bool) (instr : Instr Nat) : Instr Nat × Bool :=
  match instr with
  | .label _ => (instr, false)
  | .tick _ => (instr, dead)
  | .jmp _ | .ret _ => (if dead then .mov 0 (.loc 0) else instr, true)
  | _ => (if dead then .mov 0 (.loc 0) else instr, dead)

/-- Mask straight-line unreachable instructions after `jmp` or `ret` to `mov 0 (loc 0)`. -/
@[expose]
public def maskDead (code : List (Instr Nat)) : List (Instr Nat) :=
  Opt.forwardRewrite stepMask false code

/-- Target labels of a validated inverted `jcmp` + `jmp` pair at `pc`, if any. -/
@[expose]
public def invertedPairTargets (arr arr' : Array (Instr Nat)) (code' : List (Instr Nat))
    (pc : Nat) : Option (Nat × Nat) :=
  match arr[pc]?, arr[pc + 1]?, arr'[pc]?, arr'[pc + 1]? with
  | some (.jcmp cmp a b l1), some (.jmp l2), some (.jcmp cmp' a' b' l2'), some (.mov 0 (.loc 0)) =>
    if
        cmp' == invertCmp cmp && a' == a && b' == b && l2' == l2 &&
          fallThroughTo code' (pc + 2) l1 then
      some (l1, l2)
    else none
  | _, _, _, _ => none

/-- Validate that every instruction in `code'` matches `code`, belongs to an inverted
`jcmp` + `jmp` pair, or turns a fall-through `jmp` into `mov 0 (loc 0)`. -/
@[expose]
public def checkCfg (code code' : List (Instr Nat)) : Bool :=
  let arr := code.toArray
  let arr' := code'.toArray
  code'.length == code.length && code'.map labelOf == code.map labelOf &&
    code.zipIdx.all fun (instr, pc) =>
      arr'[pc]? == some instr || (invertedPairTargets arr arr' code' pc).isSome ||
        (0 < pc && (invertedPairTargets arr arr' code' (pc - 1)).isSome) ||
        match instr, arr'[pc]? with
        | .jmp l, some (.mov 0 (.loc 0)) => fallThroughTo code' (pc + 1) l
        | _, _ => false

/-- Mask dead straight-line code, invert `jcmp` + `jmp` branches, and drop fall-through jumps. -/
@[expose]
public def cleanCfg (code : List (Instr Nat)) : List (Instr Nat) :=
  let m1 := maskDead code
  let code' := invertFrom m1 0 m1
  if code' == m1 then m1 else if checkCfg m1 code' then code' else m1

/-- Run local peephole, branch fusion, control-flow cleanup, and dead-definition elimination. -/
@[expose]
public def rewriteCode (width : Nat) (code : List (Instr Nat)) : List (Instr Nat) :=
  dropDeadDefs (cleanCfg (forwardCode width code))

/-! ## Forward-pass structure and soundness -/

/-- `emitMov` never emits a label instruction. -/
private theorem labelOf_emitMov (st : PeepState) (dst : Nat) (src : Operand Nat) :
    labelOf (emitMov st dst src).1 = none := by
  simp only [emitMov]
  split <;> rfl

/-- `stepInstr` preserves `labelOf`. -/
private theorem labelOf_stepInstr (width : Nat) (st : PeepState) (instr : Instr Nat) :
    labelOf (stepInstr width st instr).1 = labelOf instr := by
  cases instr <;> simp only [stepInstr] <;>
    repeat
      (first
        | exact labelOf_emitMov st _ _
        | rfl
        | split
        | ( rename_i cond _
            cases cond))

/-- Every tracked equality `(dst, op)` holds under `vals`. -/
public def KnownHold {width : Nat} (vals : Nat → Word width) (known : Known) : Prop :=
  ∀ p ∈ known, vals p.1 = Operand.eval vals p.2

/-- Every tracked comparison `(dst, cmp, lhs, rhs)` holds as a 0/1 word under `vals`. -/
private def CmpHold {width : Nat} (vals : Nat → Word width) (cmps : Cmps) : Prop :=
  ∀ p ∈ cmps,
    vals p.1 = if p.2.1.eval (Operand.eval vals p.2.2.1) (Operand.eval vals p.2.2.2) then 1 else 0

/-- Combined block invariant for `PeepState`. This is proof-only evidence. -/
private structure StateHold {width : Nat} (vals : Nat → Word width) (st : PeepState) : Prop where
  /-- tracked equalities hold -/
  known : KnownHold vals st.known
  /-- tracked comparisons hold -/
  cmps : CmpHold vals st.cmps

/-- Killing `dst` preserves `KnownHold` after writing `dst`. -/
private theorem KnownHold.kill {width : Nat} {vals : Nat → Word width} {known : Known}
    (hold : KnownHold vals known) (dst : Nat) (v : Word width) :
    KnownHold (setVal vals dst v) (killKnown known dst) := fun p hp => by
  simp only [killKnown, List.mem_filter, Bool.and_eq_true, bne_iff_ne] at hp
  simp only [setVal, hp.2.1, ↓reduceIte, Opt.FactMap.eval_setVal_ne vals v hp.2.2]
  exact hold p hp.1

/-- Killing `dst` preserves `CmpHold` after writing `dst`. -/
private theorem CmpHold.kill {width : Nat} {vals : Nat → Word width} {cmps : Cmps}
    (hold : CmpHold vals cmps) (dst : Nat) (v : Word width) :
    CmpHold (setVal vals dst v) (killCmps cmps dst) := fun p hp => by
  simp only [killCmps, List.mem_filter, Bool.and_eq_true, bne_iff_ne] at hp
  simp only [setVal, hp.2.1.1, ↓reduceIte, Opt.FactMap.eval_setVal_ne vals v hp.2.1.2,
    Opt.FactMap.eval_setVal_ne vals v hp.2.2]
  exact hold p hp.1

/-- Pushing a verified comparison fact for `dst` preserves `CmpHold`. -/
private theorem CmpHold.push {width : Nat} {vals : Nat → Word width} {cmps : Cmps}
    (hold : CmpHold vals cmps) {dst : Nat} {val : Word width} :
    ∀ {cmp? : Option (Cmp × Operand Nat × Operand Nat)},
      (∀ c l r,
          cmp? = some (c, l, r) →
            val = if c.eval (Operand.eval vals l) (Operand.eval vals r) then 1 else 0) →
        CmpHold (setVal vals dst val) (pushCmp cmps dst cmp?) := by
  intro cmp? hcmp
  have hkill := hold.kill dst val
  cases cmp? with
  | none => exact hkill
  | some p =>
    rcases p with ⟨c, l, r⟩
    simp only [pushCmp]
    split
    · rename_i hne
      simp only [Bool.and_eq_true, bne_iff_ne] at hne
      refine Opt.FactMap.hold_cons_take ?_ hkill
      dsimp only
      rw [Opt.FactMap.eval_setVal_ne _ _ hne.1, Opt.FactMap.eval_setVal_ne _ _ hne.2]
      simpa [setVal] using hcmp c l r rfl
    · exact hkill

/-- Recording `dst = src` preserves `KnownHold` after writing `src` to `dst`. -/
private theorem KnownHold.push {width : Nat} {vals : Nat → Word width} {known : Known}
    (hold : KnownHold vals known) (dst : Nat) (src : Operand Nat) :
    KnownHold (setVal vals dst (Operand.eval vals src))
      (((dst, src) :: killKnown known dst).take knownLimit) :=
  Opt.FactMap.hold_cons_take
    (by
      cases src with
      | imm _ => simp [setVal, Operand.eval]
      | loc s => by_cases hsd : s = dst <;> simp [setVal, Operand.eval, hsd])
    (hold.kill dst (Operand.eval vals src))

/-- When `sameVal` succeeds under `KnownHold`, `src` already evaluates to `vals dst`. -/
private theorem sameVal_eq {width dst : Nat} {vals : Nat → Word width} {known : Known}
    (hold : KnownHold vals known) {src : Operand Nat} (h : sameVal known dst src = true) :
    Operand.eval vals src = vals dst := by
  simp only [sameVal, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ((rfl | hdst) | hmatch)
  · rfl
  · exact (hold (dst, src) (Opt.FactMap.lookup_mem hdst)).symm
  · cases src with
    | imm _ => simp at hmatch
    | loc s =>
      simp only [Bool.or_eq_true, beq_iff_eq] at hmatch
      rcases hmatch with hs | hboth
      · exact hold (s, .loc dst) (Opt.FactMap.lookup_mem hs)
      · split at hboth <;> try contradiction
        rename_i a b ha hb
        simp only [beq_iff_eq] at hboth
        subst hboth
        exact
          (hold (s, a) (Opt.FactMap.lookup_mem hb)).trans
            (hold (dst, a) (Opt.FactMap.lookup_mem ha)).symm

/-- Any integer congruent to `2 ^ width - 1` modulo `2 ^ width` converts to `BitVec.allOnes`. -/
private theorem bitvec_ofNat_allOnes {width m : Nat} (_hw : 0 < width)
    (hm : m % 2 ^ width = 2 ^ width - 1) : BitVec.ofNat width m = BitVec.allOnes width := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, hm, BitVec.toNat_allOnes]

/-- `BitVec.allOnes width` equals `BitVec.ofNat width (2 ^ width - 1)` for positive `width`. -/
private theorem bitvec_ofNat_allOnes_self (width : Nat) (hw : 0 < width) :
    BitVec.allOnes width = BitVec.ofNat width (2 ^ width - 1) :=
  (bitvec_ofNat_allOnes hw
      (Nat.mod_eq_of_lt (Nat.sub_lt (Nat.two_pow_pos width) Nat.zero_lt_one))).symm

/-- Simplifications of `band` and `bor` in `simplifyBin` preserve word evaluation. -/
private theorem simplifyBin_mask_eval {width : Nat} (vals : Nat → Word width) {op : BinOp}
    {lhs rhs res : Operand Nat} (hop : op = .band ∨ op = .bor)
    (h : simplifyBin width op lhs rhs = some res) :
    BinOp.eval op (Operand.eval vals lhs) (Operand.eval vals rhs) = Operand.eval vals res := by
  have step :
    ∀ {m : Nat} {out : Operand Nat},
      (if 0 < width && m % 2 ^ width == 2 ^ width - 1 then some out
          else if lhs == rhs then some lhs else none) =
          some res →
        (0 < width ∧ m % 2 ^ width = 2 ^ width - 1 ∧ res = out) ∨
          (Operand.eval vals lhs = Operand.eval vals rhs ∧ res = lhs) :=
    fun ho => by
    split at ho
    · rename_i hm
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm
      cases ho
      exact .inl ⟨hm.1, hm.2, rfl⟩
    · split at ho <;> cases ho
      exact .inr ⟨congrArg _ (beq_iff_eq.mp ‹_›), rfl⟩
  rcases hop with rfl | rfl <;> simp only [simplifyBin] at h <;>
    (rcases lhs with _ | (_ | _) <;> rcases rhs with _ | (_ | _) <;> simp only at h) <;>
    first
    | (cases h <;> simp [BinOp.eval, Operand.eval])
    | ( split at h <;> cases h
        rename_i heq
        rw [beq_iff_eq.mp heq]
        simp [BinOp.eval, Operand.eval])
    | ( rcases step h with ⟨h1, h2, rfl⟩ | ⟨heq, rfl⟩
        · simp only [BinOp.eval, Operand.eval, bitvec_ofNat_allOnes h1 h2]
          first
          | exact BitVec.and_allOnes
          | exact BitVec.allOnes_and
          | exact BitVec.or_allOnes.trans (bitvec_ofNat_allOnes_self width h1)
          | exact BitVec.allOnes_or.trans (bitvec_ofNat_allOnes_self width h1)
        · simp only [BinOp.eval, heq]
          simp)

/-- Every algebraic simplification in `simplifyBin` preserves word evaluation. -/
public theorem simplifyBin_eval {width : Nat} (vals : Nat → Word width) {op : BinOp}
    {lhs rhs res : Operand Nat} (h : simplifyBin width op lhs rhs = some res) :
    BinOp.eval op (Operand.eval vals lhs) (Operand.eval vals rhs) = Operand.eval vals res := by
  have hSelf :
    ∀ {out : Operand Nat},
      (if lhs == rhs then some out else none) = some res →
        Operand.eval vals lhs = Operand.eval vals rhs ∧ res = out :=
    fun ho => by
    split at ho <;> cases ho
    exact ⟨congrArg _ (beq_iff_eq.mp ‹_›), rfl⟩
  cases op
  case band => exact simplifyBin_mask_eval vals (.inl rfl) h
  case bor => exact simplifyBin_mask_eval vals (.inr rfl) h
  case rol32 => simp [simplifyBin] at h
  case eq | ule | sle | ne | ult | slt =>
    simp only [simplifyBin] at h
    obtain ⟨heq, rfl⟩ := hSelf h
    simp only [BinOp.eval, heq]
    simp [Operand.eval, BitVec.sle, BitVec.slt]
  case sdiv | srem =>
    simp only [simplifyBin] at h
    rcases lhs with _ | (_ | _) <;> cases h
    simp [BinOp.eval, Operand.eval]
  case sub | bxor =>
    simp only [simplifyBin] at h
    rcases lhs with _ | (_ | _) <;> rcases rhs with _ | (_ | _) <;> simp only at h <;>
      first
      | (cases h <;> simp [BinOp.eval, Operand.eval])
      | ( obtain ⟨heq, rfl⟩ := hSelf h
          simp only [BinOp.eval, heq]
          simp [Operand.eval])
  case add | shl | shr | sar | mulhu =>
    simp only [simplifyBin] at h
    rcases lhs with _ | (_ | _) <;> rcases rhs with _ | (_ | _) <;> cases h <;>
      simp [BinOp.eval, Operand.eval]
  case mul | udiv | urem =>
    simp only [simplifyBin] at h
    rcases lhs with _ | (_ | _ | _) <;> rcases rhs with _ | (_ | _ | _) <;> cases h <;>
      ( simp [BinOp.eval, Operand.eval]
        try (
            rintro rfl
            exact Subsingleton.elim _ _)
        try (
            by_cases hw : width = 0
            · subst hw
              exact Subsingleton.elim _ _
            · simp [hw]))

/-- When `cmpOfOp` matches a binary op to `cmp`, both evaluate to the same 0/1 word. -/
private theorem cmpOfOp_eval {width : Nat} {op : BinOp} {cmp : Cmp} (h : cmpOfOp op = some cmp)
    (a b : Word width) : BinOp.eval op a b = if cmp.eval a b then 1 else 0 := by
  cases op <;> cases h <;> simp [BinOp.eval, Cmp.eval]

/-- For positive `width`, a 0/1 word is nonzero exactly when its boolean condition is true. -/
private theorem cmp_ite_ne_zero {width : Nat} (hw : 0 < width) (b : Bool) :
    ((if b then (1 : Word width) else 0) ≠ 0) ↔ b = true := by
  cases b with
  | false => simp
  | true =>
    have h10 : (1 : Word width) ≠ 0 := fun heq => by
      have ht : (1 : Word width).toNat = (0 : Word width).toNat := congrArg BitVec.toNat heq
      simp [Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega : width ≠ 0))] at ht
    simp only [ite_true, iff_true]
    exact h10

/-- Valuation block domain for `Peephole.stepInstr`. -/
private def peepDom (width : Nat) : Opt.ValBlockDomain width PeepState where
  empty := {}
  stepInstr := stepInstr width
  kill := PeepState.kill
  ValHold := StateHold
  holdEmpty := fun _ => ⟨(fun _ hm => nomatch hm), (fun _ hm => nomatch hm)⟩
  holdKill := fun _ _ dst v h => ⟨h.known.kill dst v, h.cmps.kill dst v⟩
  labelOf_step := labelOf_stepInstr width
  labelReset := fun _ _ => rfl

/-- Stepping the instruction produced by `emitMov` writes `src` to `dst` and preserves
`StateHold`. -/
private theorem step_emitMov {width : Nat} (bs : Opt.BlockStep (peepDom width).toBlock) {dst : Nat}
    {src : Operand Nat}
    (hget' :
      ((peepDom width).toBlock.rewrite bs.code)[bs.state.pc]? = some (emitMov bs.abs dst src).1) :
    step bs.setting ((peepDom width).toBlock.rewrite bs.code) bs.state =
        some (bs.state.next (setVal bs.state.vals dst (Operand.eval bs.state.vals src))) ∧
      StateHold (setVal bs.state.vals dst (Operand.eval bs.state.vals src))
        (emitMov bs.abs dst src).2 := by
  simp only [emitMov] at hget' ⊢
  split
  · rename_i hsame
    simp only [hsame, ↓reduceIte] at hget'
    have heq := sameVal_eq bs.hold.known hsame
    rw [step_tick bs.setting hget']
    exact
      ⟨by simp only [State.next, Nat.add_zero, heq, Opt.FactMap.setVal_self], by
        have hhold : StateHold bs.state.vals bs.abs := bs.hold
        simpa [heq, Opt.FactMap.setVal_self] using hhold⟩
  · rename_i hsame
    simp only [hsame, Bool.false_eq_true, ↓reduceIte] at hget'
    rw [step_mov bs.setting hget']
    refine ⟨rfl, bs.hold.known.push dst src, bs.hold.cmps.push fun c l r hc => ?_⟩
    cases src with
    | imm _ => cases hc
    | loc s => exact bs.hold.cmps (s, c, l, r) (Opt.FactMap.lookup_mem hc)

/-- Branch fusion of `jnz (.loc c) l` into `jcmp` preserves step behavior and `StateHold`. -/
private theorem step_stepInstr_jnz_loc {width : Nat} (bs : Opt.BlockStep (peepDom width).toBlock)
    {c l : Nat} (hinstr : bs.instr = .jnz (.loc c) l) : bs.Preserves := by
  have hget := bs.oldAt hinstr
  have hget' :
    ((peepDom width).toBlock.rewrite bs.code)[bs.state.pc]? =
      some (stepInstr width bs.abs (.jnz (.loc c) l)).1 :=
    bs.newAt hinstr
  simp only [stepInstr] at hget'
  by_cases hw : 0 < width
  · simp only [hw, ↓reduceIte] at hget'
    cases hlk : lookupCmp bs.abs.cmps c with
    | none =>
      exact bs.reset (by simp [peepDom, Opt.ValBlockDomain.toBlock, hinstr, stepInstr, hw, hlk])
    | some p =>
      rcases p with ⟨cmp, lhs, rhs⟩
      simp only [hlk] at hget'
      have hcond :
        (Operand.eval bs.state.vals (.loc c) ≠ 0) ↔
          cmp.eval (Operand.eval bs.state.vals lhs) (Operand.eval bs.state.vals rhs) = true := by
        simp only [Operand.eval, bs.hold.cmps (c, cmp, lhs, rhs) (Opt.FactMap.lookup_mem hlk)]
        exact cmp_ite_ne_zero hw _
      refine ⟨?_, fun next h => ?_⟩
      · rw [step_jcmp bs.setting hget', step_jnz bs.setting hget]
        by_cases hb :
          cmp.eval (Operand.eval bs.state.vals lhs) (Operand.eval bs.state.vals rhs) = true
        · rw [ite_eq_left hb, ite_eq_left (hcond.mpr hb)]
          simp [State.jump, (peepDom width).toBlock.findLabel_rewrite bs.code]
        · rw [ite_eq_right hb, ite_eq_right fun h => hb (hcond.mp h)]
      · exact
          (step_pc bs.setting h).elim
            (fun hpc =>
              .inr
                ⟨hpc, by
                  simp only [peepDom, Opt.ValBlockDomain.toBlock, hinstr, stepInstr, hw, hlk]
                  exact (peepDom width).holdEmpty _⟩)
            fun ⟨l', hf⟩ => .inl ⟨l', findLabel_get hf⟩
  · exact bs.reset (by simp [peepDom, Opt.ValBlockDomain.toBlock, hinstr, stepInstr, hw])

/-- Rewriting a `bin` instruction preserves step behavior and `StateHold`. -/
private theorem step_stepInstr_bin {width dst : Nat} {op : BinOp} {lhs rhs : Operand Nat}
    (bs : Opt.BlockStep (peepDom width).toBlock) (hinstr : bs.instr = .bin dst op lhs rhs) :
    bs.Preserves := by
  have hget := bs.oldAt hinstr
  have hget' :
    ((peepDom width).toBlock.rewrite bs.code)[bs.state.pc]? =
      some (stepInstr width bs.abs (.bin dst op lhs rhs)).1 :=
    bs.newAt hinstr
  simp only [stepInstr] at hget'
  cases hsim : simplifyBin width op lhs rhs <;> simp only [hsim] at hget'
  · refine bs.ofSetVal (step_bin bs.setting hget) (step_bin bs.setting hget') ?_
    simp only [peepDom, Opt.ValBlockDomain.toBlock, hinstr, stepInstr, hsim]
    refine ⟨bs.hold.known.kill dst _, bs.hold.cmps.push fun c l r hc => ?_⟩
    obtain ⟨c', hc', heq⟩ := Option.map_eq_some_iff.mp hc
    cases heq
    exact cmpOfOp_eval hc' _ _
  · rename_i res
    obtain ⟨hstep, hhold⟩ := step_emitMov bs hget'
    refine
      bs.ofSetVal (step_bin bs.setting hget) (by rw [hstep, simplifyBin_eval bs.state.vals hsim]) ?_
    simpa only [peepDom, Opt.ValBlockDomain.toBlock, hinstr, stepInstr, hsim,
      simplifyBin_eval bs.state.vals hsim] using hhold

/-- One forward peephole step preserves execution and maintains `StateHold`. -/
private theorem step_stepInstr {width : Nat} (bs : Opt.BlockStep (peepDom width).toBlock) :
    bs.Preserves := by
  cases hI : bs.instr
  case tick | store | storeIdx =>
    exact
      Opt.ValBlockDomain.stepNoDef bs (by simp [peepDom, hI, stepInstr]) (by simp [hI, defsOf])
        (by simp [hI])
  case frameAddr dst off | load dst w a o | loadIdx dst w b idx sc o =>
    exact
      Opt.ValBlockDomain.stepKill bs (dst := dst) (by simp [peepDom, hI, stepInstr]) (by rw [hI])
  case label | call | syscall | jmp | jcmp | ret =>
    exact bs.reset (by simp [peepDom, Opt.ValBlockDomain.toBlock, hI, stepInstr])
  case jnz cond l =>
    cases cond with
    | imm _ => exact bs.reset (by simp [peepDom, Opt.ValBlockDomain.toBlock, hI, stepInstr])
    | loc c => exact step_stepInstr_jnz_loc bs hI
  case mov dst src =>
    obtain ⟨hstep, hhold⟩ := step_emitMov bs (bs.newAt hI)
    refine bs.ofSetVal (step_mov bs.setting (bs.oldAt hI)) hstep ?_
    simpa only [peepDom, Opt.ValBlockDomain.toBlock, hI, stepInstr] using hhold
  case bin dst op lhs rhs => exact step_stepInstr_bin bs hI

/-- Forward peephole and branch fusion preserves function behavior. -/
private theorem forwardCode_keeps (width : Nat) (fn : Fn Nat) :
    Opt.Keeps width fn (Opt.withCode fn (forwardCode width fn.code)) :=
  (peepDom width).keeps step_stepInstr fn

/-! ## Soundness of `dropDeadDefs` -/

/-- Agreement of two machine states on control state, memory, world, cost, call count, and all
slots live at `old.pc`. This is proof-only evidence. -/
private structure LiveAgree {width : Nat} (live : List (List Nat)) (old new : State Nat width) :
    Prop where
  /-- both states are at the same instruction index -/
  pc : new.pc = old.pc
  /-- both states have identical memory -/
  mem : new.mem = old.mem
  /-- both states have identical external world state -/
  world : new.world = old.world
  /-- both states have identical accumulated cost -/
  cost : new.cost = old.cost
  /-- both states have identical call counts -/
  calls : new.calls = old.calls
  /-- both states agree on every slot live at `old.pc` -/
  vals : ∀ x ∈ liveAt live old.pc, new.vals x = old.vals x

/-- Per-index verdict of `checkDeadDefs` for `instr` at `pc` and `instr'` in `code'`. This is
proof-only evidence. -/
private inductive DeadDefAt (code : List (Instr Nat)) (live : List (List Nat)) (pc : Nat)
    (instr instr' : Instr Nat) : Prop where
  /-- `instr` is kept unchanged with validated liveness -/
  |
  kept (eq : instr' = instr) (uses : ∀ x ∈ usesOf instr, x ∈ liveAt live pc)
    (succs :
      ∀ q ∈ successors code pc instr, ∀ x ∈ liveAt live q, x ∈ defsOf instr ∨ x ∈ liveAt live pc)
  /-- `instr` is a dead pure definition replaced by `mov dst 0` -/
  |
  dropped (dst : Nat) (rewritten : instr' = .mov dst (.imm 0))
    (pureDef : pureDefOf instr = some dst) (dead : dst ∉ liveAt live (pc + 1))
    (liveSub : ∀ x ∈ liveAt live (pc + 1), x ∈ liveAt live pc)

/-- Per-index verdict extracted from `checkDeadDefs` at `(pc, instr)`. -/
private theorem checkDeadDefs_at {code code' : List (Instr Nat)} {live : List (List Nat)}
    (ok : checkDeadDefs code code' live = true) {pc : Nat} {instr : Instr Nat}
    (hc : code[pc]? = some instr) :
    ∃ instr', code'[pc]? = some instr' ∧ DeadDefAt code live pc instr instr' := by
  simp only [checkDeadDefs, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
  have hpc := ok.2 (instr, pc) (List.mem_iff_getElem?.mpr ⟨pc, by simp [List.getElem?_zipIdx, hc]⟩)
  cases hc' : code'[pc]? with
  | none => simp [hc'] at hpc
  | some instr' =>
    refine ⟨instr', rfl, ?_⟩
    simp only [hc'] at hpc
    by_cases heq : instr' = instr
    · subst heq
      simp only [↓reduceIte, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
        List.contains_iff_mem] at hpc
      exact .kept rfl hpc.1 hpc.2
    · simp only [heq, ↓reduceIte] at hpc
      cases hpd : pureDefOf instr with
      | none => simp [hpd] at hpc
      | some
        dst =>
        simp only [hpd, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.all_eq_true,
          List.contains_iff_mem] at hpc
        exact
          .dropped dst hpc.1.1 hpd
            (fun hm => Bool.false_ne_true (hpc.1.2.symm.trans (List.contains_iff_mem.mpr hm))) hpc.2

/-- Validated dead-definition elimination preserves every label position. -/
private theorem checkDeadDefs_labels {code code' : List (Instr Nat)} {live : List (List Nat)}
    (ok : checkDeadDefs code code' live = true) : code'.map labelOf = code.map labelOf := by
  have hlen : code'.length = code.length := by
    simp only [checkDeadDefs, Bool.and_eq_true, beq_iff_eq] at ok
    exact ok.1
  refine List.ext_getElem? fun pc => ?_
  simp only [List.getElem?_map]
  cases hc : code[pc]? with
  | none => rw [List.getElem?_eq_none (by simpa [hlen] using List.getElem?_eq_none_iff.mp hc)]
  | some instr =>
    obtain ⟨instr', hc', verdict⟩ := checkDeadDefs_at ok hc
    rw [hc']
    cases verdict with
    | kept hEq => rw [hEq]
    | dropped _ hrew hpd => cases instr <;> simp_all [Opt.pureDefOf, labelOf]

/-- Validated dead-definition elimination preserves function behavior. -/
private theorem dropDeadDefs_keeps {width : Nat} (fn : Fn Nat) :
    Opt.Keeps width fn (Opt.withCode fn (dropDeadDefs fn.code)) := by
  simp only [dropDeadDefs]
  split
  · rename_i ok
    have hlabels : ∀ l, findLabel (elimDeadIter 4 fn.code) l = findLabel fn.code l :=
      findLabel_congr (checkDeadDefs_labels ok)
    refine Opt.keeps_of_runSteps fun setting state steps _ _ hrun => ?_
    let code' := elimDeadIter 4 fn.code
    let live := liveness code'
    let sim : Opt.CfgSim Nat Nat width :=
      { srcSetting := setting, dstSetting := setting, srcCode := fn.code, dstCode := code',
        Inv := LiveAgree live,
        stepSim := fun old new cfg agree hstep =>
          Opt.CfgSim.stepOne <| by
            cases hi : fn.code[old.pc]? with
            | none => simp [step_none setting hi] at hstep
            | some instr =>
              obtain ⟨instr', hj0, verdict⟩ := checkDeadDefs_at ok hi
              cases verdict with
              | kept heq huses hsuccs =>
                subst heq
                let c :=
                  Opt.LiveRelCtx.ofId id setting fn.code code' old new instr'
                    (fun x => x ∈ Opt.liveAfter fn.code live old.pc instr')
                have hOut :=
                  c.step_id ⟨rfl, rfl⟩
                    { mem := agree.mem, world := agree.world, cost := agree.cost,
                      calls := agree.calls, atOld := hi, atNew := by simpa [c, agree.pc] using hj0,
                      reads := fun x hx => agree.vals x (huses x hx),
                      labels := fun l p _ hp =>
                        ⟨p, by simpa only [c, code', id_eq, hlabels] using hp⟩,
                      closed := fun x hx => by
                        obtain ⟨q, hq, hxq⟩ := List.mem_flatMap.mp hx
                        exact (hsuccs q hq x hxq).imp_right (agree.vals x) }
                    hstep
                cases cfg with
                | returned out => exact ⟨.returned out, hOut, rfl⟩
                | running next =>
                  obtain ⟨next', out⟩ := hOut
                  exact
                    ⟨.running next', out.stepped, out.samePc rfl agree.pc hlabels, out.mem,
                      out.world, out.cost, out.calls, out.vals_liveAt rfl⟩
              | dropped dst hrew hpd hdead
                hsub =>
                rw [Opt.step_pureDef setting hi hpd] at hstep
                rw [← Option.some.inj hstep]
                exact
                  ⟨new.next (setVal new.vals dst (BitVec.ofNat width 0)),
                    step_mov setting
                      (by
                        rw [agree.pc, ← hrew]
                        exact hj0),
                    ⟨by simp [agree.pc], agree.mem, agree.world, agree.cost, agree.calls,
                      fun x hx => by
                      have hne : x ≠ dst := fun h => hdead (by rwa [← h])
                      simp [setVal, hne, agree.vals x (hsub x hx)]⟩⟩ }
    exact sim.runSteps_returned ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩ hrun
  · exact Opt.Keeps.refl width fn

/-! ## Soundness of `cleanCfg` -/

/-- `invertCmp` negates the boolean outcome of `Cmp.eval`. -/
private theorem invertCmp_eval {width : Nat} (c : Cmp) (a b : Word width) :
    (invertCmp c).eval a b = !c.eval a b := by
  cases c <;> simp [invertCmp, Cmp.eval, bne, ← decide_not, Nat.not_lt, Nat.not_le]

/-- Executing `d` consecutive no-op instructions advances `pc` by `d` without changing state. -/
private theorem runSteps_skipNops {width : Nat} (setting : Setting Nat width)
    (code : List (Instr Nat)) (st : State Nat width) :
    ∀ d s,
      s + d ≤ code.length →
        ((code.drop s).take d).all
            (fun
              | .tick 0 | .label _ | .mov 0 (.loc 0) => true
              | _ => false) =
          true →
        runSteps setting code d (.running { st with pc := s }) =
          some (.running { st with pc := s + d })
  | 0, _, _, _ => by simp [runSteps]
  | d + 1, s, hle, hall => by
    have hs : s < code.length := by omega
    rw [List.drop_eq_getElem_cons hs, List.take_succ_cons, List.all_cons, Bool.and_eq_true] at hall
    have hnext := runSteps_skipNops setting code st d (s + 1) (by omega) hall.2
    have hget : code[s]? = some code[s] := List.getElem?_eq_getElem hs
    have step1 :
      step setting code { st with pc := s } = some (.running { st with pc := s + 1 }) := by
      cases hci : code[s] with
      | label _ => exact step_label setting (state := { st with pc := s }) (by rwa [hci] at hget)
      | tick n =>
        cases n with
        | zero => exact step_tick setting (state := { st with pc := s }) (by rwa [hci] at hget)
        | succ _ => simp [hci] at hall
      | mov dst
        src =>
        rcases dst with _ | _ <;> rcases src with (_ | _) | _ <;> simp only [hci] at hall <;>
          try cases hall.1
        have hm := step_mov setting (state := { st with pc := s }) (by rwa [hci] at hget)
        simpa only [State.next, Operand.eval, Opt.FactMap.setVal_self] using hm
      | _ => simp [hci] at hall
    rw [runSteps, step1]
    simpa [Nat.add_assoc, Nat.add_comm 1 d] using hnext

/-- When `fallThroughTo code start l` holds, `runSteps` advances straight from `start` to `l`. -/
private theorem fallThroughTo_runs {width : Nat} (setting : Setting Nat width)
    (code : List (Instr Nat)) {start l : Nat} (h : fallThroughTo code start l = true)
    (st : State Nat width) :
    ∃ q,
      findLabel code l = some q ∧
        runSteps setting code (q - start) (.running { st with pc := start }) =
          some (.running { st with pc := q }) := by
  simp only [fallThroughTo] at h
  cases hf : findLabel code l with
  | none => simp [hf] at h
  | some q =>
    simp only [hf, Bool.and_eq_true, decide_eq_true_eq] at h
    exact
      ⟨q, rfl, by
        have := (List.getElem?_eq_some_iff.mp (findLabel_get hf)).1
        simpa [Nat.add_sub_of_le h.1] using
          runSteps_skipNops setting code st (q - start) start (by omega) h.2⟩

/-- `invertCmp c` is never equal to `c`. -/
private theorem invertCmp_ne (c : Cmp) : invertCmp c ≠ c := by cases c <;> decide

/-- Matching instructions at `pc` cannot start an inverted branch-jump pair. -/
private theorem invertedPair_none_of_same {code code' : List (Instr Nat)} {pc : Nat}
    (hsame : code'[pc]? = code[pc]?) :
    invertedPairTargets code.toArray code'.toArray code' pc = none := by
  unfold invertedPairTargets
  simp only [List.getElem?_toArray, hsame]
  split
  · next cmp a b l1 l2 cmp' a' b' l2' h1 _ h2
      _ =>
      cases h1.symm.trans h2
      simp [Ne.symm (invertCmp_ne cmp)]
  · rfl

/-- `stepMask` preserves `labelOf`. -/
private theorem labelOf_stepMask (d : Bool) (instr : Instr Nat) :
    labelOf (stepMask d instr).1 = labelOf instr := by
  cases instr <;> simp only [stepMask] <;> try split <;> rfl

/-- Block domain for `maskDead`. -/
private def maskDom (width : Nat) : Opt.BlockDomain width Bool where
  empty := false
  stepInstr := stepMask
  Hold := fun _ _ d => d = false
  holdEmpty := fun _ _ => rfl
  labelOf_step := labelOf_stepMask
  labelReset := fun _ _ => rfl

/-- Masking dead straight-line code preserves function behavior. -/
private theorem maskDead_keeps {width : Nat} (fn : Fn Nat) :
    Opt.Keeps width fn (Opt.withCode fn (maskDead fn.code)) := by
  refine (maskDom width).keeps (fun bs => ?_) fn
  have hd : bs.abs = false := bs.hold
  cases hI : bs.instr with
  | jmp
    l =>
    refine
      ⟨step_congr bs.setting
          (by
            rw [bs.atNew, bs.atOld, hI, hd]
            rfl)
          ((maskDom width).findLabel_rewrite bs.code),
        fun next hstep => ?_⟩
    rw [step_jmp bs.setting (bs.oldAt hI)] at hstep
    obtain ⟨_, hfq, heq⟩ := Option.map_eq_some_iff.mp hstep
    cases heq
    exact .inl ⟨l, findLabel_get hfq⟩
  | ret _ =>
    refine bs.unchanged (by simp [maskDom, hd, hI, stepMask]) fun _ _ hstep => ?_
    rw [step_ret bs.setting (bs.oldAt hI)] at hstep
    cases hstep
  | _ => exact bs.reset (by simp [maskDom, hd, hI, stepMask])

/-- Index `pc` is not the second instruction of an inverted `jcmp`/`jmp` pair. -/
private def NotSecond (code code' : List (Instr Nat)) (pc : Nat) : Prop :=
  pc = 0 ∨ invertedPairTargets code.toArray code'.toArray code' (pc - 1) = none

/-- Any label target satisfies `NotSecond`. -/
private theorem notSecond_of_findLabel {code code' : List (Instr Nat)} {l q : Nat}
    (hf : findLabel code l = some q) : NotSecond code code' q := by
  cases q with
  | zero => exact .inl rfl
  | succ k =>
    refine .inr ?_
    unfold invertedPairTargets
    simp only [List.getElem?_toArray, Nat.add_sub_cancel, findLabel_get hf]
    split <;>
      first
      | simp_all
      | rfl

/-- Shared simulation context for one step of `runSteps_checkCfg`. This is a mix: `setting`,
`code`, `code'`, and `out` are data, while `labelsEq` and `ih` are proofs. -/
private structure CfgSimCtx (width s : Nat) where
  /-- execution setting shared by original and cleaned code -/
  setting : Setting Nat width
  /-- original instruction sequence -/
  code : List (Instr Nat)
  /-- cleaned instruction sequence -/
  code' : List (Instr Nat)
  /-- expected return value and cost -/
  out : Returned width
  /-- both codes resolve every label to the same index -/
  labelsEq : ∀ l, findLabel code' l = findLabel code l
  /-- strong induction hypothesis for runs strictly shorter than `s + 1` -/
  ih :
    ∀ m,
      m < s + 1 →
        ∀ st',
          NotSecond code code' st'.pc →
            runSteps setting code m (.running st') = some (.returned out) →
            ∃ steps', runSteps setting code' steps' (.running st') = some (.returned out)

/-- Simulating an inverted `jcmp`/`jmp` pair preserves returning `ctx.out`. -/
private theorem runSteps_invertJcmp {width s : Nat} (ctx : CfgSimCtx width s) {st : State Nat width}
    (hp : (invertedPairTargets ctx.code.toArray ctx.code'.toArray ctx.code' st.pc).isSome = true)
    (hrun : runSteps ctx.setting ctx.code (s + 1) (.running st) = some (.returned ctx.out)) :
    ∃ steps', runSteps ctx.setting ctx.code' steps' (.running st) = some (.returned ctx.out) := by
  unfold invertedPairTargets at hp
  simp only [List.getElem?_toArray] at hp
  split at hp <;> try cases hp
  next cmp a b l1 l2 cmp' a' b' l2' h1 hc1 hj
    hc1' =>
    split at hp <;> try cases hp
    rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨hc12, hft⟩ := hc
    obtain ⟨hc1', rfl⟩ := hc12
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hc1'
    simp only [runSteps, step_jcmp ctx.setting h1] at hrun
    by_cases hc' : cmp.eval (Operand.eval st.vals a') (Operand.eval st.vals b') = true
    · rw [ite_eq_left hc'] at hrun
      obtain ⟨q, hfq, hrft⟩ := fallThroughTo_runs ctx.setting ctx.code' hft st
      have hfq0 : findLabel ctx.code l1 = some q := (ctx.labelsEq l1).symm.trans hfq
      simp only [State.jump, hfq0, Option.map_some] at hrun
      obtain ⟨ns, hns⟩ :=
        ctx.ih s (Nat.lt_succ_self s) { st with pc := q } (notSecond_of_findLabel hfq0) hrun
      refine ⟨((q - (st.pc + 2)) + ns) + 2, ?_⟩
      rw [runSteps, step_jcmp ctx.setting hj, invertCmp_eval, ite_eq_right (by simp [hc'])]
      simp only [State.next, runSteps,
        step_mov ctx.setting (state := { st with pc := st.pc + 1 }) hc1', Operand.eval,
        Opt.FactMap.setVal_self]
      rw [runSteps_add, hrft]
      exact hns
    · rw [ite_eq_right hc'] at hrun
      cases s with
      | zero => cases hrun
      | succ
        s' =>
        simp only [State.next, runSteps,
          step_jmp ctx.setting (state := { st with pc := st.pc + 1 }) hc1, State.jump] at hrun
        cases hf2 : findLabel ctx.code l2' with
        | none => simp [hf2] at hrun
        | some q =>
          simp only [hf2, Option.map_some] at hrun
          obtain ⟨ns, hns⟩ :=
            ctx.ih s' (by omega) { st with pc := q } (notSecond_of_findLabel hf2) hrun
          refine ⟨ns + 1, ?_⟩
          rw [runSteps, step_jcmp ctx.setting hj, invertCmp_eval, ite_eq_left (by simp [hc'])]
          simp [State.jump, ctx.labelsEq, hf2, hns]

/-- Simulating an unchanged instruction at `st.pc` preserves returning `ctx.out`. -/
private theorem runSteps_sameStep {width s : Nat} (ctx : CfgSimCtx width s) {st : State Nat width}
    (hsame : ctx.code'[st.pc]? = ctx.code[st.pc]?)
    (hrun : runSteps ctx.setting ctx.code (s + 1) (.running st) = some (.returned ctx.out)) :
    ∃ steps', runSteps ctx.setting ctx.code' steps' (.running st) = some (.returned ctx.out) := by
  have hstep := step_congr ctx.setting hsame ctx.labelsEq
  simp only [runSteps] at hrun
  cases hs : step ctx.setting ctx.code st with
  | none => simp [hs] at hrun
  | some cfg =>
    simp only [hs] at hrun
    cases cfg with
    | returned out' =>
      simp only [runSteps_returned, Option.some.injEq] at hrun
      cases hrun
      exact ⟨1, by simp [runSteps, hstep, hs]⟩
    | running
      nxt =>
      obtain ⟨ns, hns⟩ :=
        ctx.ih s (Nat.lt_succ_self s) nxt
          ((step_pc ctx.setting hs).elim
            (fun hpc => .inr (by simpa [hpc] using invertedPair_none_of_same hsame)) fun ⟨_, hf⟩ =>
            notSecond_of_findLabel hf)
          hrun
      exact ⟨ns + 1, by simp [runSteps, hstep, hs, hns]⟩

/-- Any code accepted by `checkCfg` reproduces every returning execution of `code`. -/
private theorem runSteps_checkCfg {width : Nat} (setting : Setting Nat width)
    {code code' : List (Instr Nat)} (ok : checkCfg code code' = true) (out : Returned width) :
    ∀ (steps : Nat) (st : State Nat width),
      NotSecond code code' st.pc →
        runSteps setting code steps (.running st) = some (.returned out) →
        ∃ steps', runSteps setting code' steps' (.running st) = some (.returned out) := by
  simp only [checkCfg, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
  have hfl : ∀ l, findLabel code' l = findLabel code l := findLabel_congr ok.1.2
  refine Opt.runSteps_strong fun s st hns0 hrun0 ih => ?_
  cases hi : code[st.pc]? with
  | none => simp [runSteps, step_none setting hi] at hrun0
  | some
    instr =>
    have hcheck :=
      ok.2 (instr, st.pc) (List.mem_iff_getElem?.mpr ⟨st.pc, by simp [List.getElem?_zipIdx, hi]⟩)
    simp only [Bool.or_eq_true, beq_iff_eq, List.getElem?_toArray] at hcheck
    let simCtx : CfgSimCtx width s := ⟨setting, code, code', out, hfl, ih⟩
    rcases hcheck with ((hsame | hpair) | hprev) | hjmp
    · exact runSteps_sameStep simCtx (hsame.trans hi.symm) hrun0
    · exact runSteps_invertJcmp simCtx hpair hrun0
    · rcases hns0 with h | h <;> simp [h] at hprev
    · split at hjmp <;> try cases hjmp
      rename_i l hj
      simp only [runSteps, step_jmp setting hi] at hrun0
      obtain ⟨q, hfq, hrft⟩ := fallThroughTo_runs setting code' hjmp st
      have hfq0 : findLabel code l = some q := (hfl l).symm.trans hfq
      simp only [State.jump, hfq0, Option.map_some] at hrun0
      obtain ⟨ns, hns⟩ :=
        ih s (Nat.lt_succ_self s) { st with pc := q } (notSecond_of_findLabel hfq0) hrun0
      refine ⟨((q - (st.pc + 1)) + ns) + 1, ?_⟩
      simp only [runSteps, step_mov setting hj, State.next, Operand.eval, Opt.FactMap.setVal_self]
      rw [runSteps_add, hrft]
      exact hns

/-- Control-flow cleanup preserves function behavior. -/
private theorem cleanCfg_keeps {width : Nat} (fn : Fn Nat) :
    Opt.Keeps width fn (Opt.withCode fn (cleanCfg fn.code)) := by
  refine (maskDead_keeps fn).trans ?_
  dsimp only [cleanCfg]
  split
  · exact Opt.Keeps.refl width _
  · split
    · exact
        Opt.keeps_of_runSteps fun setting st steps out hpc hrun =>
          runSteps_checkCfg setting ‹_› out steps st (.inl hpc) hrun
    · exact Opt.Keeps.refl width _

/-- What a function returns, it returns after local peephole, branch fusion, control-flow
cleanup, and dead-definition optimization. -/
public theorem rewriteCode_keeps (width : Nat) (fn : Fn Nat) :
    Opt.Keeps width fn (Opt.withCode fn (rewriteCode width fn.code)) :=
  (forwardCode_keeps width fn).trans
    ((cleanCfg_keeps (Opt.withCode fn (forwardCode width fn.code))).trans
      (dropDeadDefs_keeps (Opt.withCode fn (cleanCfg (forwardCode width fn.code)))))

/-- The verified optimiser pass for local peephole, branch fusion, and dead-definition
elimination. -/
@[expose]
public def pass (width : Nat) : Opt.Pass width :=
  { name := "peephole"
    run := fun fn => rewriteCode width fn.code
    trust := .proved fun fn => rewriteCode_keeps width fn
    grows := false
    keepsTicks := true }

end Millipede.Backend.Peephole
