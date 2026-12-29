module

public import Millipede.Backend.LinStep
public import Millipede.Backend.Pipeline.Opt
import Millipede.Backend.Pipeline.Pad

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
@[expose]
public def lookupKnown (known : Known) (s : Nat) : Option (Operand Nat) :=
  (known.find? (·.1 == s)).map (·.2)

/-- Look up the comparison recorded for `s`. -/
@[expose]
public def lookupCmp (cmps : Cmps) (s : Nat) : Option (Cmp × Operand Nat × Operand Nat) :=
  (cmps.find? (·.1 == s)).map (·.2)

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
@[expose]
public def pureDefOf : Instr Nat → Option Nat
  | .mov dst _ | .bin dst .. | .frameAddr dst _ => some dst
  | _ => none

/-- Slots live before `pc`, empty past the end of the list. -/
@[expose]
public def liveAt (live : List (List Nat)) (pc : Nat) : List Nat :=
  live.getD pc []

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

/-- `rewriteFrom` resolves every label at the same index as `code`. -/
private theorem rewriteFrom_findLabel (width : Nat) (st : PeepState) (code : List (Instr Nat))
    (l : Nat) : findLabel (rewriteFrom width st code) l = findLabel code l :=
  findLabel_congr (Opt.forwardRewrite_labels (stepInstr width) (labelOf_stepInstr width) st code) l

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

/-- A pair returned by association list lookup belongs to the list. -/
private theorem lookup_mem {α : Type} {m : List (Nat × α)} {s : Nat} {v : α}
    (h : (m.find? (·.1 == s)).map (·.2) = some v) : (s, v) ∈ m := by
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨entry, hfind, hv⟩ := h
  cases entry with
  | mk s' v' =>
    have hs : s' = s := by simpa using List.find?_some hfind
    have hp : (s', v') = (s, v) := Prod.ext hs hv
    rw [← hp]
    exact List.mem_of_find?_eq_some hfind

/-- Updating slot `dst` leaves operands not equal to `.loc dst` unchanged. -/
private theorem eval_setVal_ne {width : Nat} (vals : Nat → Word width) {dst : Nat} (v : Word width)
    {op : Operand Nat} (hne : op ≠ .loc dst) :
    Operand.eval (setVal vals dst v) op = Operand.eval vals op := by
  cases op with
  | imm _ => rfl
  | loc s => exact ite_eq_right fun h => hne (by rw [h])

/-- Killing `dst` preserves `KnownHold` after writing `dst`. -/
public theorem KnownHold.kill {width : Nat} {vals : Nat → Word width} {known : Known}
    (hold : KnownHold vals known) (dst : Nat) (v : Word width) :
    KnownHold (setVal vals dst v) (killKnown known dst) := fun p hp => by
  simp only [killKnown, List.mem_filter, Bool.and_eq_true, bne_iff_ne] at hp
  simp only [setVal, hp.2.1, ↓reduceIte, eval_setVal_ne vals v hp.2.2]
  exact hold p hp.1

/-- Killing `dst` preserves `CmpHold` after writing `dst`. -/
private theorem CmpHold.kill {width : Nat} {vals : Nat → Word width} {cmps : Cmps}
    (hold : CmpHold vals cmps) (dst : Nat) (v : Word width) :
    CmpHold (setVal vals dst v) (killCmps cmps dst) := fun p hp => by
  simp only [killCmps, List.mem_filter, Bool.and_eq_true, bne_iff_ne] at hp
  simp only [setVal, hp.2.1.1, ↓reduceIte, eval_setVal_ne vals v hp.2.1.2,
    eval_setVal_ne vals v hp.2.2]
  exact hold p hp.1

/-- Parameters for updating `cmps` after writing `val` to `dst`. This is data. -/
private structure CmpUpdate (width : Nat) where
  /-- destination slot written -/
  dst : Nat
  /-- word written to `dst` -/
  val : Word width
  /-- optional comparison computed into `dst` -/
  cmp? : Option (Cmp × Operand Nat × Operand Nat)

/-- Pushing a verified comparison fact for `upd.dst` preserves `CmpHold`. -/
private theorem CmpHold.push {width : Nat} {vals : Nat → Word width} {cmps : Cmps}
    (hold : CmpHold vals cmps) (upd : CmpUpdate width)
    (hcmp :
      ∀ c l r,
        upd.cmp? = some (c, l, r) →
          upd.val = if c.eval (Operand.eval vals l) (Operand.eval vals r) then 1 else 0) :
    CmpHold (setVal vals upd.dst upd.val) (pushCmp cmps upd.dst upd.cmp?) := by
  have hkill := hold.kill upd.dst upd.val
  cases ho : upd.cmp? with
  | none => simpa [pushCmp, ho] using hkill
  | some p =>
    rcases p with ⟨c, l, r⟩
    simp only [pushCmp]
    split
    · rename_i hne
      simp only [Bool.and_eq_true, bne_iff_ne] at hne
      intro q hq
      rcases List.mem_cons.mp (List.mem_of_mem_take hq) with rfl | hq'
      · dsimp only
        rw [eval_setVal_ne _ _ hne.1, eval_setVal_ne _ _ hne.2]
        simpa [setVal] using hcmp c l r ho
      · exact hkill q hq'
    · exact hkill

/-- Recording `dst = src` preserves `KnownHold` after writing `src` to `dst`. -/
public theorem KnownHold.push {width : Nat} {vals : Nat → Word width} {known : Known}
    (hold : KnownHold vals known) (dst : Nat) (src : Operand Nat) :
    KnownHold (setVal vals dst (Operand.eval vals src))
      (((dst, src) :: killKnown known dst).take knownLimit) :=
  fun p hp => by
  rcases List.mem_cons.mp (List.mem_of_mem_take hp) with rfl | hp'
  · cases src with
    | imm _ => simp [setVal, Operand.eval]
    | loc s => by_cases hsd : s = dst <;> simp [setVal, Operand.eval, hsd]
  · exact hold.kill dst (Operand.eval vals src) p hp'

/-- When `sameVal` succeeds under `KnownHold`, `src` already evaluates to `vals dst`. -/
private theorem sameVal_eq {width dst : Nat} {vals : Nat → Word width} {known : Known}
    (hold : KnownHold vals known) {src : Operand Nat} (h : sameVal known dst src = true) :
    Operand.eval vals src = vals dst := by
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
        rename_i a b ha hb
        simp only [beq_iff_eq] at hboth
        subst hboth
        exact (hold (s, a) (lookup_mem hb)).trans (hold (dst, a) (lookup_mem ha)).symm

/-- Writing `vals dst` back to `dst` leaves `vals` unchanged. -/
private theorem setVal_self {width : Nat} (vals : Nat → Word width) (dst : Nat) :
    setVal vals dst (vals dst) = vals := by
  funext k
  simp only [setVal]
  split <;> simp_all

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
      rename_i heq
      simp only [beq_iff_eq] at heq
      exact .inr ⟨congrArg _ heq, rfl⟩
  rcases hop with rfl | rfl <;> simp only [simplifyBin] at h <;>
    (rcases lhs with _ | (_ | _) <;> rcases rhs with _ | (_ | _) <;> simp only at h) <;>
    first
    | ( cases h
        simp [BinOp.eval, Operand.eval])
    | ( split at h <;> cases h
        rename_i heq
        simp only [beq_iff_eq] at heq
        rw [heq]
        simp [BinOp.eval, Operand.eval])
    | ( rcases step h with ⟨h1, h2, rfl⟩ | ⟨heq, rfl⟩
        · simp only [BinOp.eval, Operand.eval, bitvec_ofNat_allOnes h1 h2]
          first
          | ( simp
              done)
          | ( rw [BitVec.or_allOnes]
              exact bitvec_ofNat_allOnes_self width h1)
          | ( rw [BitVec.allOnes_or]
              exact bitvec_ofNat_allOnes_self width h1)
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
    rename_i heq
    simp only [beq_iff_eq] at heq
    exact ⟨congrArg _ heq, rfl⟩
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
  case sub =>
    simp only [simplifyBin] at h
    rcases rhs with _ | (_ | _) <;> simp only at h <;>
      first
      | ( cases h
          simp [BinOp.eval, Operand.eval])
      | ( obtain ⟨heq, rfl⟩ := hSelf h
          simp only [BinOp.eval, heq]
          simp [Operand.eval])
  case bxor =>
    simp only [simplifyBin] at h
    rcases lhs with _ | (_ | _) <;> rcases rhs with _ | (_ | _) <;> simp only at h <;>
      first
      | ( cases h
          simp [BinOp.eval, Operand.eval])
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

/-- Context for executing an instruction emitted by `emitMov`. This is data. -/
private structure EmitMovCtx (width : Nat) where
  /-- execution setting -/
  setting : Setting Nat width
  /-- rewritten instruction list -/
  code' : List (Instr Nat)
  /-- machine state before the instruction -/
  state : State Nat width
  /-- forward peephole state before the instruction -/
  st : PeepState
  /-- destination slot of the move -/
  dst : Nat
  /-- source operand of the move -/
  src : Operand Nat

/-- Stepping the instruction produced by `emitMov` writes `src` to `dst` and preserves
`StateHold`. -/
private theorem step_emitMov {width : Nat} (ctx : EmitMovCtx width)
    (hold : StateHold ctx.state.vals ctx.st)
    (hget' : ctx.code'[ctx.state.pc]? = some (emitMov ctx.st ctx.dst ctx.src).1) :
    step ctx.setting ctx.code' ctx.state =
        some
          (ctx.state.next (setVal ctx.state.vals ctx.dst (Operand.eval ctx.state.vals ctx.src))) ∧
      StateHold (setVal ctx.state.vals ctx.dst (Operand.eval ctx.state.vals ctx.src))
        (emitMov ctx.st ctx.dst ctx.src).2 := by
  simp only [emitMov] at hget' ⊢
  split
  · rename_i hsame
    simp only [hsame, ↓reduceIte] at hget'
    have heq := sameVal_eq hold.known hsame
    rw [step_tick ctx.setting hget']
    exact
      ⟨by simp only [State.next, Nat.add_zero, heq, setVal_self], by
        simpa [heq, setVal_self] using hold⟩
  · rename_i hsame
    simp only [hsame, Bool.false_eq_true, ↓reduceIte] at hget'
    rw [step_mov ctx.setting hget']
    refine ⟨rfl, hold.known.push ctx.dst ctx.src, hold.cmps.push ⟨ctx.dst, _, _⟩ fun c l r hc => ?_⟩
    cases hsrc : ctx.src with
    | imm _ => simp [hsrc] at hc
    | loc s =>
      simp only [hsrc] at hc ⊢
      exact hold.cmps (s, c, l, r) (lookup_mem hc)

/-- Data bundle for one forward peephole step between `code` and `code'`. This is data. -/
private structure PeepStepCtx (width : Nat) where
  /-- execution setting used to evaluate instructions -/
  setting : Setting Nat width
  /-- original function instruction list -/
  code : List (Instr Nat)
  /-- forward-rewritten instruction list -/
  code' : List (Instr Nat)
  /-- machine state before executing the current instruction -/
  state : State Nat width
  /-- forward peephole facts tracked before the current instruction -/
  st : PeepState
  /-- instruction fetched at `state.pc` in `code` -/
  instr : Instr Nat

/-- Preconditions for one forward peephole step. This is proof-only evidence. -/
private structure PeepStepPre {width : Nat} (ctx : PeepStepCtx width) : Prop where
  /-- tracked slot equalities and comparisons hold in `ctx.state.vals` -/
  hold : StateHold ctx.state.vals ctx.st
  /-- rewriting preserves every label target index -/
  hlabels : ∀ l, findLabel ctx.code' l = findLabel ctx.code l
  /-- `ctx.code` contains `ctx.instr` at `ctx.state.pc` -/
  hget : ctx.code[ctx.state.pc]? = some ctx.instr
  /-- `ctx.code'` contains the rewritten instruction at `ctx.state.pc` -/
  hget' : ctx.code'[ctx.state.pc]? = some (stepInstr width ctx.st ctx.instr).1

/-- Branch fusion of `jnz (.loc c) l` into `jcmp` preserves step behavior and `StateHold`. -/
private theorem step_stepInstr_jnz_loc {width : Nat} (ctx : PeepStepCtx width)
    (pre : PeepStepPre ctx) {c l : Nat} (hinstr : ctx.instr = .jnz (.loc c) l) :
    Opt.StepPreserves (fun s k => StateHold s.vals k) ctx.setting ctx.code ctx.code' ctx.state
      (stepInstr width ctx.st ctx.instr).2 := by
  have hEmpty : ∀ {vals : Nat → Word width}, StateHold vals {} :=
    ⟨(fun _ hm => nomatch hm), (fun _ hm => nomatch hm)⟩
  let sp : Opt.StepPair width := ⟨ctx.setting, ctx.code, ctx.code', ctx.state⟩
  have hget := pre.hget
  have hget' := pre.hget'
  rw [hinstr] at hget hget' ⊢
  simp only [Opt.StepPreserves, stepInstr] at hget' ⊢
  by_cases hw : 0 < width
  · simp only [hw, ↓reduceIte] at hget' ⊢
    cases hlk : lookupCmp ctx.st.cmps c with
    | none =>
      simp only [hlk] at hget'
      exact
        Opt.step_unchanged_empty sp (Opt.SameStep.of_gets pre.hlabels hget hget') fun _ => hEmpty
    | some p =>
      rcases p with ⟨cmp, lhs, rhs⟩
      simp only [hlk] at hget'
      have hcond :
        (Operand.eval ctx.state.vals (.loc c) ≠ 0) ↔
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
    exact Opt.step_unchanged_empty sp (Opt.SameStep.of_gets pre.hlabels hget hget') fun _ => hEmpty

/-- Rewriting a `bin` instruction preserves step behavior and `StateHold`. -/
private theorem step_stepInstr_bin {width dst : Nat} {op : BinOp} {lhs rhs : Operand Nat}
    (ctx : PeepStepCtx width) (pre : PeepStepPre ctx) (hinstr : ctx.instr = .bin dst op lhs rhs) :
    Opt.StepPreserves (fun s k => StateHold s.vals k) ctx.setting ctx.code ctx.code' ctx.state
      (stepInstr width ctx.st ctx.instr).2 := by
  have hget := pre.hget
  have hget' := pre.hget'
  rw [hinstr] at hget hget' ⊢
  simp only [Opt.StepPreserves, stepInstr] at hget' ⊢
  cases hsim : simplifyBin width op lhs rhs with
  | none =>
    simp only [hsim] at hget'
    refine ⟨by rw [step_bin ctx.setting hget, step_bin ctx.setting hget'], fun next h => ?_⟩
    rw [step_bin ctx.setting hget] at h
    cases h
    refine .inr ⟨rfl, pre.hold.known.kill dst _, pre.hold.cmps.push ⟨dst, _, _⟩ fun c l r hc => ?_⟩
    obtain ⟨c', hc', heq⟩ := Option.map_eq_some_iff.mp hc
    cases heq
    exact cmpOfOp_eval hc' _ _
  | some res =>
    simp only [hsim] at hget'
    obtain ⟨hstep, hhold⟩ :=
      step_emitMov ⟨ctx.setting, ctx.code', ctx.state, ctx.st, dst, res⟩ pre.hold hget'
    have hbin : step ctx.setting ctx.code' ctx.state = step ctx.setting ctx.code ctx.state := by
      rw [step_bin ctx.setting hget, hstep, simplifyBin_eval ctx.state.vals hsim]
    refine ⟨hbin, fun next h => ?_⟩
    rw [step_bin ctx.setting hget] at h
    cases h
    rw [simplifyBin_eval ctx.state.vals hsim]
    exact .inr ⟨rfl, hhold⟩

/-- Rewriting a `mov` instruction preserves step behavior and `StateHold`. -/
private theorem step_stepInstr_mov {width dst : Nat} {src : Operand Nat} (ctx : PeepStepCtx width)
    (pre : PeepStepPre ctx) (hinstr : ctx.instr = .mov dst src) :
    Opt.StepPreserves (fun s k => StateHold s.vals k) ctx.setting ctx.code ctx.code' ctx.state
      (stepInstr width ctx.st ctx.instr).2 := by
  have hget := pre.hget
  have hget' := pre.hget'
  rw [hinstr] at hget hget' ⊢
  simp only [Opt.StepPreserves, stepInstr] at hget' ⊢
  obtain ⟨hstep, hhold⟩ :=
    step_emitMov ⟨ctx.setting, ctx.code', ctx.state, ctx.st, dst, src⟩ pre.hold hget'
  refine ⟨by rw [step_mov ctx.setting hget, hstep], fun next h => ?_⟩
  rw [step_mov ctx.setting hget] at h
  cases h
  exact .inr ⟨rfl, hhold⟩

/-- Rewriting a `store` or `storeIdx` instruction preserves step behavior and `StateHold`. -/
private theorem step_stepInstr_store {width : Nat} (ctx : PeepStepCtx width) (pre : PeepStepPre ctx)
    (hKind :
      match ctx.instr with
      | .store .. | .storeIdx .. => True
      | _ => False) :
    Opt.StepPreserves (fun s k => StateHold s.vals k) ctx.setting ctx.code ctx.code' ctx.state
      (stepInstr width ctx.st ctx.instr).2 := by
  let sp : Opt.StepPair width := ⟨ctx.setting, ctx.code, ctx.code', ctx.state⟩
  have hget := pre.hget
  have hget' := pre.hget'
  cases hI : ctx.instr with
  | store w addr off src
  | storeIdx w base idx sc off src =>
    rw [hI] at hget hget'
    exact
      Opt.step_unchanged_keep sp (Opt.SameStep.of_gets pre.hlabels hget hget') fun next _ h => by
        first
        | rw [step_store ctx.setting hget] at h
        | rw [step_storeIdx ctx.setting hget] at h
        obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
        cases h
        exact pre.hold
  | _ =>
    rw [hI] at hKind
    exact False.elim hKind

/-- One forward peephole step preserves execution and maintains `StateHold`. -/
private theorem step_stepInstr {width : Nat} (ctx : PeepStepCtx width) (pre : PeepStepPre ctx) :
    Opt.StepPreserves (fun s k => StateHold s.vals k) ctx.setting ctx.code ctx.code' ctx.state
      (stepInstr width ctx.st ctx.instr).2 := by
  have hEmpty : ∀ {vals : Nat → Word width}, StateHold vals {} :=
    ⟨(fun _ hm => nomatch hm), (fun _ hm => nomatch hm)⟩
  let sp : Opt.StepPair width := ⟨ctx.setting, ctx.code, ctx.code', ctx.state⟩
  have hget := pre.hget
  have hget' := pre.hget'
  cases hI : ctx.instr
  case mov dst src =>
    rw [← hI]
    exact step_stepInstr_mov ctx pre hI
  case bin dst op lhs rhs =>
    rw [← hI]
    exact step_stepInstr_bin ctx pre hI
  case jnz cond l =>
    cases cond with
    | imm _ =>
      rw [hI] at hget hget'
      exact
        Opt.step_unchanged_empty sp (Opt.SameStep.of_gets pre.hlabels hget hget') fun _ => hEmpty
    | loc c =>
      rw [← hI]
      exact step_stepInstr_jnz_loc ctx pre hI
  case frameAddr dst _ =>
    rw [hI] at hget hget'
    exact
      Opt.step_unchanged_keep sp (Opt.SameStep.of_gets pre.hlabels hget hget') fun next _ h => by
        rw [step_frameAddr ctx.setting hget] at h
        cases h
        exact ⟨pre.hold.known.kill dst _, pre.hold.cmps.kill dst _⟩
  case load dst w addr off | loadIdx dst w base idx sc
    off =>
    rw [hI] at hget hget'
    exact
      Opt.step_unchanged_keep sp (Opt.SameStep.of_gets pre.hlabels hget hget') fun next _ h => by
        first
        | rw [step_load ctx.setting hget] at h
        | rw [step_loadIdx ctx.setting hget] at h
        obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
        cases h
        exact ⟨pre.hold.known.kill dst _, pre.hold.cmps.kill dst _⟩
  case tick _ =>
    rw [hI] at hget hget'
    exact
      Opt.step_unchanged_keep sp (Opt.SameStep.of_gets pre.hlabels hget hget') fun next _ h => by
        rw [step_tick ctx.setting hget] at h
        cases h
        exact pre.hold
  case store w addr off src | storeIdx w base idx sc off
    src =>
    rw [← hI]
    exact
      step_stepInstr_store ctx pre
        (by
          rw [hI]
          trivial)
  case label _ | call sym args dsts cCall | syscall args dst | jmp _ | jcmp cmp a b l | ret
    _ =>
    rw [hI] at hget hget'
    exact Opt.step_unchanged_empty sp (Opt.SameStep.of_gets pre.hlabels hget hget') fun _ => hEmpty

/-- Forward simulation bundle for `Peephole.stepInstr`. -/
private def peepSim (width : Nat) : Opt.ForwardSim width PeepState where
  pass := { empty := {}, stepInstr := stepInstr width }
  Hold := fun _ st k => StateHold st.vals k
  holdEmpty := fun _ _ => ⟨(fun _ hm => nomatch hm), (fun _ hm => nomatch hm)⟩
  labelReset := fun _ _ => rfl

/-- Forward peephole and branch fusion preserves function behavior. -/
private theorem forwardCode_keeps (width : Nat) (fn : Fn Nat) :
    Opt.Keeps width fn (Opt.withCode fn (forwardCode width fn.code)) :=
  Opt.forwardRewrite_keeps (peepSim width)
    (fun setting code state k instr hold hget hget' =>
      step_stepInstr ⟨setting, code, rewriteFrom width {} code, state, k, instr⟩
        ⟨hold, rewriteFrom_findLabel width {} code, hget, hget'⟩)
    fn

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

private def CfgAgree {width : Nat} (live : List (List Nat)) :
    Config Nat width → Config Nat width → Prop
  | .running o', .running n' => LiveAgree live o' n'
  | .returned out, .returned out' => out' = out
  | _, _ => False

/-- Two valuations agreeing on `here` evaluate any operand whose slots lie in `here` identically. -/
private theorem eval_of_live {width : Nat} {v1 v2 : Nat → Word width} {here : List Nat}
    (h : ∀ x ∈ here, v2 x = v1 x) {op : Operand Nat} (hu : ∀ x ∈ operandLocs op, x ∈ here) :
    Operand.eval v2 op = Operand.eval v1 op := by
  cases op with
  | imm _ => rfl
  | loc s => exact h s (hu s (List.mem_singleton.mpr rfl))

/-- Two valuations agreeing on `here` evaluate any operand list whose slots lie in `here`
identically. -/
private theorem evalList_of_live {width : Nat} {v1 v2 : Nat → Word width} {here : List Nat}
    (h : ∀ x ∈ here, v2 x = v1 x) {ops : List (Operand Nat)}
    (hu : ∀ x ∈ ops.flatMap operandLocs, x ∈ here) :
    Operand.evalList v2 ops = Operand.evalList v1 ops := by
  induction ops with
  | nil => rfl
  | cons op rest ih =>
    simp only [Operand.evalList, List.map_cons, List.cons.injEq]
    refine
      ⟨eval_of_live h fun x hx => hu x (List.mem_flatMap.mpr ⟨op, .head _, hx⟩),
        ih fun x hx => hu x ?_⟩
    obtain ⟨o, ho, hxo⟩ := List.mem_flatMap.mp hx
    exact List.mem_flatMap.mpr ⟨o, .tail _ ho, hxo⟩

/-- Liveness properties verified by `checkDeadDefs` for a kept instruction at `pc`. This is
proof-only evidence. -/
private structure KeptDefCheck (code : List (Instr Nat)) (live : List (List Nat)) (pc : Nat)
    (instr : Instr Nat) : Prop where
  /-- every slot read by `instr` is live at `pc` -/
  uses : ∀ x ∈ usesOf instr, (liveAt live pc).contains x = true
  /-- every slot live at a successor is either defined by `instr` or live at `pc` -/
  succs :
    ∀ q ∈ successors code pc instr,
      ∀ x ∈ liveAt live q, ((defsOf instr).contains x || (liveAt live pc).contains x) = true

/-- Properties verified by `checkDeadDefs` when a dead pure definition at `pc` is replaced by
`mov dst 0`. This is proof-only evidence. -/
private structure DroppedDefCheck (live : List (List Nat)) (pc : Nat) (instr instr' : Instr Nat)
    (dst : Nat) : Prop where
  /-- the rewritten instruction zeroes `dst` -/
  rewritten : instr' = .mov dst (.imm 0)
  /-- `instr` is a pure single-slot definition of `dst` -/
  pureDef : pureDefOf instr = some dst
  /-- `dst` is not live after `pc` -/
  dead : (liveAt live (pc + 1)).contains dst = false
  /-- every slot live after `pc` is already live at `pc` -/
  liveSub : ∀ x ∈ liveAt live (pc + 1), (liveAt live pc).contains x = true

/-- Per-index verdict of `checkDeadDefs` for `instr` at `pc` and `instr'` in `code'`. This is
proof-only evidence. -/
private inductive DeadDefAt (code : List (Instr Nat)) (live : List (List Nat)) (pc : Nat)
    (instr instr' : Instr Nat) : Prop where
  /-- `instr` is kept unchanged with validated liveness -/
  | kept (eq : instr' = instr) (chk : KeptDefCheck code live pc instr)
  /-- `instr` is a dead pure definition replaced by `mov dst 0` -/
  | dropped (dst : Nat) (chk : DroppedDefCheck live pc instr instr' dst)

/-- Extract the per-index check established by `checkDeadDefs` at `(pc, instr)`. -/
private theorem checkDeadDefs_at {code code' : List (Instr Nat)} {live : List (List Nat)}
    (ok : checkDeadDefs code code' live = true) {pc : Nat} {instr : Instr Nat}
    (hc : code[pc]? = some instr) :
    ∃ instr', code'[pc]? = some instr' ∧ DeadDefAt code live pc instr instr' := by
  simp only [checkDeadDefs, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
  have hpc :=
    ok.2 (instr, pc)
      (by
        simp only [List.mem_iff_getElem?, List.getElem?_zipIdx, Option.map_eq_some_iff,
          Prod.mk.injEq]
        exact ⟨pc, instr, hc, rfl, by simp⟩)
  cases hc' : code'[pc]? with
  | none => simp [hc'] at hpc
  | some instr' =>
    refine ⟨instr', rfl, ?_⟩
    simp only [hc'] at hpc
    by_cases heq : instr' = instr
    · subst heq
      simp only [↓reduceIte, Bool.and_eq_true, List.all_eq_true] at hpc
      exact .kept rfl ⟨hpc.1, hpc.2⟩
    · simp only [heq, ↓reduceIte] at hpc
      cases hpd : pureDefOf instr with
      | none => simp [hpd] at hpc
      | some dst =>
        rw [hpd] at hpc
        dsimp only at hpc
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.all_eq_true] at hpc
        exact .dropped dst ⟨hpc.1.1, hpd, hpc.1.2, hpc.2⟩

/-- Validated dead-definition elimination preserves every label position. -/
private theorem checkDeadDefs_labels {code code' : List (Instr Nat)} {live : List (List Nat)}
    (ok : checkDeadDefs code code' live = true) : code'.map labelOf = code.map labelOf := by
  have hlen : code'.length = code.length := by
    simp only [checkDeadDefs, Bool.and_eq_true, beq_iff_eq] at ok
    exact ok.1
  apply List.ext_getElem?
  intro pc
  simp only [List.getElem?_map]
  cases hc : code[pc]? with
  | none =>
    have hge : code'.length ≤ pc := by
      rw [hlen]
      exact List.getElem?_eq_none_iff.mp hc
    rw [List.getElem?_eq_none hge]
  | some instr =>
    obtain ⟨instr', hc', verdict⟩ := checkDeadDefs_at ok hc
    cases verdict with
    | kept hEq _ =>
      subst hEq
      rw [hc']
    | dropped dst chk =>
      rw [hc', chk.rewritten]
      have hpd := chk.pureDef
      cases instr <;>
        first
        | rfl
        | simp [pureDefOf] at hpd

/-- Parameters for one `call` or `syscall` result update in `step_deadDefs_kept`. This is data. -/
private structure EffectStep (width : Nat) where
  /-- valuation before writing call results in the old code -/
  base1 : Nat → Word width
  /-- valuation before writing call results in the new code -/
  base2 : Nat → Word width
  /-- valuation after writing call results in the old code -/
  v1' : Nat → Word width
  /-- destination slots written by the call or syscall -/
  dsts : List Nat
  /-- result words returned by the call or syscall -/
  rs : List (Word width)
  /-- memory after the call or syscall -/
  mem' : Memory
  /-- world state after the call or syscall -/
  world' : World
  /-- step result of the new code -/
  step' : Option (Config Nat width)

/-- Proof obligations for `step_deadDefs_effect`. This is proof-only evidence. -/
private structure EffectStepOk {width : Nat} (live : List (List Nat)) (old new : State Nat width)
    (eff : EffectStep width) : Prop where
  /-- writing `eff.rs` into `eff.base1` yields `eff.v1'` -/
  setOld : setVals eff.base1 eff.dsts eff.rs = some eff.v1'
  /-- writing `eff.rs` into `eff.base2` determines `eff.step'` -/
  setNew :
    ∀ v2',
      setVals eff.base2 eff.dsts eff.rs = some v2' →
        eff.step' =
          some
            (.running
              { pc := new.pc + 1
                vals := v2'
                mem := eff.mem'
                world := eff.world'
                cost := new.cost
                calls := new.calls + 1 })
  /-- `eff.base1` and `eff.base2` agree on live slots not overwritten by `eff.dsts` -/
  baseAgree : ∀ x ∈ liveAt live (old.pc + 1), x ∉ eff.dsts → eff.base2 x = eff.base1 x

/-- Shared helper for `call` and `syscall` in `step_deadDefs_kept`. -/
private theorem step_deadDefs_effect {width : Nat} {live : List (List Nat)}
    {old new : State Nat width} (agree : LiveAgree live old new) (eff : EffectStep width)
    (ok : EffectStepOk live old new eff) :
    ∃ cfg',
      eff.step' = some cfg' ∧
        CfgAgree live
          (.running
            { old with
              pc := old.pc + 1
              vals := eff.v1'
              mem := eff.mem'
              world := eff.world'
              calls := old.calls + 1 })
          cfg' := by
  obtain ⟨v2', hv2'⟩ := setVals_isSome eff.base2 eff.dsts eff.rs (Backend.setVals_lengths ok.setOld)
  refine
    ⟨_, ok.setNew v2' hv2',
      ⟨by simp [agree.pc], rfl, rfl, agree.cost, by simp [agree.calls], fun x hx => ?_⟩⟩
  refine Backend.setVals_agree ok.setOld hv2' x ?_
  by_cases hd : x ∈ eff.dsts
  · exact .inr hd
  · exact .inl (ok.baseAgree x hx hd)

/-- Context for simulating one step of `dropDeadDefs`. This is data. -/
private structure DeadDefsCtx (width : Nat) where
  /-- execution setting -/
  setting : Setting Nat width
  /-- original instruction list -/
  code : List (Instr Nat)
  /-- rewritten instruction list -/
  code' : List (Instr Nat)
  /-- liveness sets validated by `checkDeadDefs` -/
  live : List (List Nat)
  /-- state of the original code -/
  old : State Nat width
  /-- state of the rewritten code -/
  new : State Nat width
  /-- resulting configuration of the original code -/
  cfg : Config Nat width

/-- Shared step hypotheses for a kept instruction in `dropDeadDefs`. This is a mix: `ctx` and
`instr` are data, while the remaining fields are proofs. -/
private structure KeptStepCtx (width : Nat) where
  /-- step states and codes -/
  ctx : DeadDefsCtx width
  /-- instruction executed at `ctx.old.pc` -/
  instr : Instr Nat
  /-- both codes agree on all label indices -/
  hlabels : ∀ l, findLabel ctx.code' l = findLabel ctx.code l
  /-- `ctx.old` and `ctx.new` agree on live slots -/
  agree : LiveAgree ctx.live ctx.old ctx.new
  /-- `instr` sits at `ctx.old.pc` in `ctx.code` -/
  hi : ctx.code[ctx.old.pc]? = some instr
  /-- `instr` sits at `ctx.new.pc` in `ctx.code'` -/
  hj : ctx.code'[ctx.new.pc]? = some instr
  /-- liveness check at `ctx.old.pc` -/
  chk : KeptDefCheck ctx.code ctx.live ctx.old.pc instr
  /-- original code steps to `ctx.cfg` -/
  hstep : step ctx.setting ctx.code ctx.old = some ctx.cfg

/-- Any operand whose slots are in `usesOf ks.instr` evaluates alike in `ks.ctx.old` and
`ks.ctx.new`. -/
private theorem KeptStepCtx.eval_eq {width : Nat} (ks : KeptStepCtx width) (op : Operand Nat)
    (hm : ∀ x ∈ operandLocs op, x ∈ usesOf ks.instr) :
    Operand.eval ks.ctx.new.vals op = Operand.eval ks.ctx.old.vals op :=
  eval_of_live ks.agree.vals fun x hx => List.contains_iff_mem.mp (ks.chk.uses x (hm x hx))

/-- Any operand list whose slots are in `usesOf ks.instr` evaluates alike in `ks.ctx.old` and
`ks.ctx.new`. -/
private theorem KeptStepCtx.evalList_eq {width : Nat} (ks : KeptStepCtx width)
    (ops : List (Operand Nat)) (hm : ∀ x ∈ ops.flatMap operandLocs, x ∈ usesOf ks.instr) :
    Operand.evalList ks.ctx.new.vals ops = Operand.evalList ks.ctx.old.vals ops :=
  evalList_of_live ks.agree.vals fun x hx => List.contains_iff_mem.mp (ks.chk.uses x (hm x hx))

/-- Post-step valuation agreement conditions for `KeptStepCtx.live_eq`. This is proof-only
evidence. -/
private structure PostValsOk {width : Nat} (ks : KeptStepCtx width) (q : Nat)
    (v1 v2 : Nat → Word width) : Prop where
  /-- both post-step valuations agree on slots defined by `ks.instr` -/
  onDef : ∀ x ∈ liveAt ks.ctx.live q, x ∈ defsOf ks.instr → v2 x = v1 x
  /-- slots not defined by `ks.instr` retain their pre-step values -/
  onOther :
    ∀ x ∈ liveAt ks.ctx.live q,
      x ∉ defsOf ks.instr → v2 x = ks.ctx.new.vals x ∧ v1 x = ks.ctx.old.vals x

/-- Two post-step valuations agree on every slot live at successor `q` when they agree on defined
slots and preserve undefined slots. -/
private theorem KeptStepCtx.live_eq {width : Nat} (ks : KeptStepCtx width) {q : Nat}
    (hq : q ∈ successors ks.ctx.code ks.ctx.old.pc ks.instr) {v1 v2 : Nat → Word width}
    (ok : PostValsOk ks q v1 v2) : ∀ x ∈ liveAt ks.ctx.live q, v2 x = v1 x := by
  intro x hx
  by_cases hd : x ∈ defsOf ks.instr
  · exact ok.onDef x hx hd
  · obtain ⟨h2, h1⟩ := ok.onOther x hx hd
    have hm :=
      (Bool.or_eq_true_iff.mp (ks.chk.succs q hq x hx)).resolve_left
        (by simpa [List.contains_iff_mem] using hd)
    rw [h2, h1, ks.agree.vals x (List.contains_iff_mem.mp hm)]

/-- Proof obligations for a single-slot defining step in `step_deadDefs_kept`. This is proof-only
evidence. -/
private structure Set1Ok {width : Nat} (ks : KeptStepCtx width) (dst : Nat) (val : Word width) :
    Prop where
  /-- `ks.instr` defines only slot `dst` -/
  defs : defsOf ks.instr = [dst]
  /-- the rewritten code writes `val` to `dst` and advances `pc` -/
  newStep :
    step ks.ctx.setting ks.ctx.code' ks.ctx.new =
      some (ks.ctx.new.next (setVal ks.ctx.new.vals dst val))
  /-- the original step produced the matching single-slot update -/
  oldCfg : ks.ctx.old.next (setVal ks.ctx.old.vals dst val) = ks.ctx.cfg

/-- Shared step conclusion for single-slot definitions in `step_deadDefs_kept`. -/
private theorem KeptStepCtx.finish_set1 {width : Nat} (ks : KeptStepCtx width) {dst : Nat}
    {val : Word width} (ok : Set1Ok ks dst val) :
    ∃ cfg',
      step ks.ctx.setting ks.ctx.code' ks.ctx.new = some cfg' ∧
        CfgAgree ks.ctx.live ks.ctx.cfg cfg' := by
  rw [← ok.oldCfg]
  refine
    ⟨ks.ctx.new.next (setVal ks.ctx.new.vals dst val), ok.newStep,
      ⟨by simp [ks.agree.pc], ks.agree.mem, ks.agree.world, ks.agree.cost, ks.agree.calls,
        ks.live_eq
          (by
            have hdefs := ok.defs
            cases hI : ks.instr <;> simp_all [successors, defsOf])
          ⟨fun _ _ hd => by
            rw [ok.defs, List.mem_singleton] at hd
            simp [setVal, hd], fun _ _ hd => by
            rw [ok.defs, List.mem_singleton] at hd
            simp [setVal, hd]⟩⟩⟩

/-- Proof obligations for a no-def fallthrough step in `step_deadDefs_kept`. This is proof-only
evidence. -/
private structure KeepOk {width : Nat} (ks : KeptStepCtx width) (m' : Memory) (c' : Nat) :
    Prop where
  /-- `ks.instr` defines no slots -/
  nodefs : defsOf ks.instr = []
  /-- the fallthrough index is a successor of `ks.instr` -/
  fallSucc : ks.ctx.old.pc + 1 ∈ successors ks.ctx.code ks.ctx.old.pc ks.instr
  /-- the rewritten code updates memory and cost and advances `pc` -/
  newStep :
    step ks.ctx.setting ks.ctx.code' ks.ctx.new =
      some
        (.running
          { ks.ctx.new with
            pc := ks.ctx.new.pc + 1, mem := m', cost := c' })
  /-- the original step produced the matching memory and cost update -/
  oldCfg :
    Config.running
        { ks.ctx.old with
          pc := ks.ctx.old.pc + 1, mem := m', cost := c' } =
      ks.ctx.cfg

/-- Shared step conclusion for no-def fallthrough steps in `step_deadDefs_kept`. -/
private theorem KeptStepCtx.finish_keep {width : Nat} (ks : KeptStepCtx width) {m' : Memory}
    {c' : Nat} (ok : KeepOk ks m' c') :
    ∃ cfg',
      step ks.ctx.setting ks.ctx.code' ks.ctx.new = some cfg' ∧
        CfgAgree ks.ctx.live ks.ctx.cfg cfg' := by
  rw [← ok.oldCfg]
  exact
    ⟨_, ok.newStep,
      ⟨by simp [ks.agree.pc], rfl, ks.agree.world, rfl, ks.agree.calls,
        ks.live_eq ok.fallSucc
          ⟨(fun _ _ h => by
              rw [ok.nodefs] at h
              cases h),
            (fun _ _ _ => ⟨rfl, rfl⟩)⟩⟩⟩

/-- Helper for `step_deadDefs_kept` covering value-defining straight-line instructions. -/
private theorem step_deadDefs_defs {width : Nat} (ks : KeptStepCtx width)
    (hkind :
      match ks.instr with
      | .mov .. | .bin .. | .frameAddr .. | .load .. | .loadIdx .. => True
      | _ => False) :
    ∃ cfg',
      step ks.ctx.setting ks.ctx.code' ks.ctx.new = some cfg' ∧
        CfgAgree ks.ctx.live ks.ctx.cfg cfg' := by
  have hstep := ks.hstep
  have hi := ks.hi
  have hj := ks.hj
  cases hI : ks.instr with
  | mov dst src =>
    rw [hI] at hi hj
    rw [step_mov ks.ctx.setting hi] at hstep
    exact
      ks.finish_set1
        ⟨by simp [hI, defsOf], by
          rw [step_mov ks.ctx.setting hj, ks.eval_eq src fun _ h => by simpa [hI, usesOf] using h],
          Option.some.inj hstep⟩
  | bin dst op lhs rhs =>
    rw [hI] at hi hj
    rw [step_bin ks.ctx.setting hi] at hstep
    exact
      ks.finish_set1
        ⟨by simp [hI, defsOf], by
          rw [step_bin ks.ctx.setting hj,
            ks.eval_eq lhs fun _ h => by simpa [hI, usesOf] using List.mem_append_left _ h,
            ks.eval_eq rhs fun _ h => by simpa [hI, usesOf] using List.mem_append_right _ h],
          Option.some.inj hstep⟩
  | frameAddr dst off =>
    rw [hI] at hi hj
    rw [step_frameAddr ks.ctx.setting hi] at hstep
    exact
      ks.finish_set1 ⟨by simp [hI, defsOf], step_frameAddr ks.ctx.setting hj, Option.some.inj hstep⟩
  | load dst w addr off =>
    rw [hI] at hi hj
    rw [step_load ks.ctx.setting hi] at hstep
    obtain ⟨v, hld, hcfg⟩ := Option.map_eq_some_iff.mp hstep
    exact
      ks.finish_set1
        ⟨by simp [hI, defsOf], by
          rw [step_load ks.ctx.setting hj, ks.agree.mem,
            ks.eval_eq addr fun _ h => by simpa [hI, usesOf] using h, hld]
          rfl, hcfg⟩
  | loadIdx dst w b idx sc off =>
    rw [hI] at hi hj
    rw [step_loadIdx ks.ctx.setting hi] at hstep
    obtain ⟨v, hld, hcfg⟩ := Option.map_eq_some_iff.mp hstep
    exact
      ks.finish_set1
        ⟨by simp [hI, defsOf], by
          rw [step_loadIdx ks.ctx.setting hj, ks.agree.mem,
            ks.eval_eq b fun _ h => by simpa [hI, usesOf] using List.mem_append_left _ h,
            ks.eval_eq idx fun _ h => by simpa [hI, usesOf] using List.mem_append_right _ h, hld]
          rfl, hcfg⟩
  | _ => simp [hI] at hkind

/-- Helper for `step_deadDefs_kept` covering `store`, `storeIdx`, `label`, and `tick`. -/
private theorem step_deadDefs_mem {width : Nat} (ks : KeptStepCtx width)
    (hkind :
      match ks.instr with
      | .store .. | .storeIdx .. | .label _ | .tick _ => True
      | _ => False) :
    ∃ cfg',
      step ks.ctx.setting ks.ctx.code' ks.ctx.new = some cfg' ∧
        CfgAgree ks.ctx.live ks.ctx.cfg cfg' := by
  have hstep := ks.hstep
  have hi := ks.hi
  have hj := ks.hj
  cases hI : ks.instr with
  | store w addr off src =>
    rw [hI] at hi hj
    rw [step_store ks.ctx.setting hi] at hstep
    obtain ⟨m', hst, hcfg⟩ := Option.map_eq_some_iff.mp hstep
    exact
      ks.finish_keep
        ⟨by simp [hI, defsOf], by simp [hI, successors], by
          rw [step_store ks.ctx.setting hj, ks.agree.mem,
            ks.eval_eq addr fun _ h => by simp [hI, usesOf, h],
            ks.eval_eq src fun _ h => by simp [hI, usesOf, h], hst, Option.map_some, ks.agree.cost],
          hcfg⟩
  | storeIdx w b idx sc off src =>
    rw [hI] at hi hj
    rw [step_storeIdx ks.ctx.setting hi] at hstep
    obtain ⟨m', hst, hcfg⟩ := Option.map_eq_some_iff.mp hstep
    exact
      ks.finish_keep
        ⟨by simp [hI, defsOf], by simp [hI, successors], by
          rw [step_storeIdx ks.ctx.setting hj, ks.agree.mem,
            ks.eval_eq b fun _ h => by simp [hI, usesOf, h],
            ks.eval_eq idx fun _ h => by simp [hI, usesOf, h],
            ks.eval_eq src fun _ h => by simp [hI, usesOf, h], hst, Option.map_some, ks.agree.cost],
          hcfg⟩
  | label _ =>
    rw [hI] at hi hj
    rw [step_label ks.ctx.setting hi] at hstep
    exact
      ks.finish_keep
        ⟨by simp [hI, defsOf], by simp [hI, successors], by
          rw [step_label ks.ctx.setting hj]
          simp [State.next, ks.agree.mem, ks.agree.cost], Option.some.inj hstep⟩
  | tick n =>
    rw [hI] at hi hj
    rw [step_tick ks.ctx.setting hi] at hstep
    exact
      ks.finish_keep
        ⟨by simp [hI, defsOf], by simp [hI, successors], by
          rw [step_tick ks.ctx.setting hj, ks.agree.mem, ks.agree.cost], Option.some.inj hstep⟩
  | _ => simp [hI] at hkind

/-- Helper for `step_deadDefs_kept` at a jump target. -/
private theorem step_deadDefs_jump {width : Nat} (ks : KeptStepCtx width) {l : Nat}
    (hd : defsOf ks.instr = []) (hjp : ks.ctx.old.jump ks.ctx.code l = some ks.ctx.cfg)
    (hqs :
      ∀ q, findLabel ks.ctx.code l = some q → q ∈ successors ks.ctx.code ks.ctx.old.pc ks.instr) :
    ∃ cfg', ks.ctx.new.jump ks.ctx.code' l = some cfg' ∧ CfgAgree ks.ctx.live ks.ctx.cfg cfg' := by
  obtain ⟨q, hf, hcfg⟩ := Option.map_eq_some_iff.mp hjp
  rw [← hcfg]
  exact
    ⟨.running { ks.ctx.new with pc := q }, by simp [State.jump, ks.hlabels, hf],
      ⟨rfl, ks.agree.mem, ks.agree.world, ks.agree.cost, ks.agree.calls,
        ks.live_eq (hqs q hf)
          ⟨(fun _ _ h => by
              rw [hd] at h
              cases h),
            (fun _ _ _ => ⟨rfl, rfl⟩)⟩⟩⟩

/-- Proof obligations for a conditional branch step in `step_deadDefs_kept`. This is proof-only
evidence. -/
private structure KeptBranchOk {width : Nat} (ks : KeptStepCtx width) (cond : Prop) [Decidable cond]
    (l : Nat) : Prop where
  /-- `ks.instr` defines no slots -/
  nodefs : defsOf ks.instr = []
  /-- stepping the old code branches on `cond` -/
  oldBranch :
    (if cond then ks.ctx.old.jump ks.ctx.code l else some (ks.ctx.old.next ks.ctx.old.vals)) =
      some ks.ctx.cfg
  /-- stepping the new code branches on the same `cond` -/
  newBranch :
    step ks.ctx.setting ks.ctx.code' ks.ctx.new =
      (if cond then ks.ctx.new.jump ks.ctx.code' l else some (ks.ctx.new.next ks.ctx.new.vals))
  /-- the fallthrough index is a successor of `ks.instr` -/
  fallSucc : ks.ctx.old.pc + 1 ∈ successors ks.ctx.code ks.ctx.old.pc ks.instr
  /-- any resolved jump target of `l` is a successor of `ks.instr` -/
  jumpSucc :
    ∀ q, findLabel ks.ctx.code l = some q → q ∈ successors ks.ctx.code ks.ctx.old.pc ks.instr

/-- Helper for `step_deadDefs_kept` at a conditional branch instruction. -/
private theorem step_deadDefs_branch {width : Nat} (ks : KeptStepCtx width) {cond : Prop}
    [Decidable cond] {l : Nat} (ok : KeptBranchOk ks cond l) :
    ∃ cfg',
      step ks.ctx.setting ks.ctx.code' ks.ctx.new = some cfg' ∧
        CfgAgree ks.ctx.live ks.ctx.cfg cfg' := by
  have hs := ok.oldBranch
  by_cases hc : cond
  · rw [ite_eq_left hc] at hs
    rw [ok.newBranch, ite_eq_left hc]
    exact step_deadDefs_jump ks ok.nodefs hs ok.jumpSucc
  · rw [ite_eq_right hc] at hs
    rw [← Option.some.inj hs]
    exact
      ⟨ks.ctx.new.next ks.ctx.new.vals, by rw [ok.newBranch, ite_eq_right hc],
        ⟨by simp [ks.agree.pc], ks.agree.mem, ks.agree.world, ks.agree.cost, ks.agree.calls,
          ks.live_eq ok.fallSucc
            ⟨(fun _ _ h => by
                rw [ok.nodefs] at h
                cases h),
              (fun _ _ _ => ⟨rfl, rfl⟩)⟩⟩⟩

/-- Helper for `step_deadDefs_kept` covering `call` and `syscall`. -/
private theorem step_deadDefs_calls {width : Nat} (ks : KeptStepCtx width)
    (hkind :
      match ks.instr with
      | .call .. | .syscall .. => True
      | _ => False) :
    ∃ cfg',
      step ks.ctx.setting ks.ctx.code' ks.ctx.new = some cfg' ∧
        CfgAgree ks.ctx.live ks.ctx.cfg cfg' := by
  have hstep := ks.hstep
  have hi := ks.hi
  have hj := ks.hj
  cases hI : ks.instr with
  | call sym args dsts cCall =>
    rw [hI] at hi hj
    rw [step_call ks.ctx.setting hi] at hstep
    obtain ⟨out, hout, hset⟩ := Option.bind_eq_some_iff.mp hstep
    obtain ⟨v1', hv1', hcfg⟩ := Option.map_eq_some_iff.mp hset
    rw [← hcfg]
    exact
      step_deadDefs_effect ks.agree
        ⟨fun l =>
          if ks.ctx.setting.clobbered l then ks.ctx.setting.junk (ks.ctx.old.calls + 1) l
          else ks.ctx.old.vals l,
          fun l =>
          if ks.ctx.setting.clobbered l then ks.ctx.setting.junk (ks.ctx.new.calls + 1) l
          else ks.ctx.new.vals l,
          v1', dsts, out.results, out.mem, out.world, step ks.ctx.setting ks.ctx.code' ks.ctx.new⟩
        ⟨hv1', fun v2' hv2' => by
          rw [step_call ks.ctx.setting hj, ks.agree.world, ks.agree.mem,
            ks.evalList_eq args fun _ h => by simpa [hI, usesOf] using h, hout, Option.bind_some,
            hv2', Option.map_some],
          fun x hx hd => by
          have hm :=
            (Bool.or_eq_true_iff.mp
                  (ks.chk.succs (ks.ctx.old.pc + 1) (by simp [hI, successors]) x hx)).resolve_left
              (by simpa [hI, defsOf, List.contains_iff_mem] using hd)
          simp only [ks.agree.calls, ks.agree.vals x (List.contains_iff_mem.mp hm)]⟩
  | syscall args dst =>
    rw [hI] at hi hj
    rw [step_syscall ks.ctx.setting hi] at hstep
    obtain ⟨out, hout, hset⟩ := Option.bind_eq_some_iff.mp hstep
    obtain ⟨v1', hv1', hcfg⟩ := Option.map_eq_some_iff.mp hset
    rw [← hcfg]
    exact
      step_deadDefs_effect ks.agree
        ⟨_, _, v1', [dst], out.results, out.mem, out.world,
          step ks.ctx.setting ks.ctx.code' ks.ctx.new⟩
        ⟨hv1', fun v2' hv2' => by
          rw [step_syscall ks.ctx.setting hj, ks.agree.world, ks.agree.mem,
            ks.evalList_eq args fun _ h => by simpa [hI, usesOf] using h, hout, Option.bind_some,
            hv2', Option.map_some],
          fun x hx hd => by
          have hm :=
            (Bool.or_eq_true_iff.mp
                  (ks.chk.succs (ks.ctx.old.pc + 1) (by simp [hI, successors]) x hx)).resolve_left
              (by simpa [hI, defsOf, List.contains_iff_mem] using hd)
          exact ks.agree.vals x (List.contains_iff_mem.mp hm)⟩
  | _ => simp [hI] at hkind

/-- Helper for `step_deadDefs` when the instruction at `old.pc` is kept unchanged. -/
private theorem step_deadDefs_kept {width : Nat} (ks : KeptStepCtx width) :
    ∃ cfg',
      step ks.ctx.setting ks.ctx.code' ks.ctx.new = some cfg' ∧
        CfgAgree ks.ctx.live ks.ctx.cfg cfg' := by
  have hstep := ks.hstep
  have hi := ks.hi
  have hj := ks.hj
  cases hI : ks.instr
  case jmp l =>
    rw [hI] at hi hj
    rw [step_jmp ks.ctx.setting hi] at hstep
    rw [step_jmp ks.ctx.setting hj]
    exact
      step_deadDefs_jump ks (by simp [hI, defsOf]) hstep fun q hq => by simp [hI, successors, hq]
  case jnz cond l =>
    rw [hI] at hi hj
    rw [step_jnz ks.ctx.setting hi] at hstep
    exact
      step_deadDefs_branch ks
        ⟨by simp [hI, defsOf], hstep, by
          rw [step_jnz ks.ctx.setting hj, ks.eval_eq cond fun _ h => by simpa [hI, usesOf] using h],
          by simp [hI, successors], fun q hq => by simp [hI, successors, hq]⟩
  case jcmp cmp lhs rhs l =>
    rw [hI] at hi hj
    rw [step_jcmp ks.ctx.setting hi] at hstep
    exact
      step_deadDefs_branch ks
        ⟨by simp [hI, defsOf], hstep, by
          rw [step_jcmp ks.ctx.setting hj,
            ks.eval_eq lhs fun _ h => by simpa [hI, usesOf] using List.mem_append_left _ h,
            ks.eval_eq rhs fun _ h => by simpa [hI, usesOf] using List.mem_append_right _ h],
          by simp [hI, successors], fun q hq => by simp [hI, successors, hq]⟩
  case ret vals =>
    rw [hI] at hi hj
    rw [step_ret ks.ctx.setting hi] at hstep
    rw [← Option.some.inj hstep]
    exact
      ⟨_, step_ret ks.ctx.setting hj, by
        simp [CfgAgree, ks.agree.mem, ks.agree.world, ks.agree.cost,
          ks.evalList_eq vals fun _ h => by simpa [hI, usesOf] using h]⟩
  all_goals
    first
    |
      exact
        step_deadDefs_calls ks
          (by
            rw [hI]
            exact trivial)
    |
      exact
        step_deadDefs_defs ks
          (by
            rw [hI]
            exact trivial)
    |
      exact
        step_deadDefs_mem ks
          (by
            rw [hI]
            exact trivial)

/-- One step of the rewritten code follows one step of the old code under `checkDeadDefs`. -/
private theorem step_deadDefs {width : Nat} (ctx : DeadDefsCtx width)
    (ok : checkDeadDefs ctx.code ctx.code' ctx.live = true)
    (agree : LiveAgree ctx.live ctx.old ctx.new)
    (hstep : step ctx.setting ctx.code ctx.old = some ctx.cfg) :
    ∃ cfg', step ctx.setting ctx.code' ctx.new = some cfg' ∧ CfgAgree ctx.live ctx.cfg cfg' := by
  have hlabels : ∀ l, findLabel ctx.code' l = findLabel ctx.code l :=
    findLabel_congr (checkDeadDefs_labels ok)
  cases hi : ctx.code[ctx.old.pc]? with
  | none =>
    rw [step_none ctx.setting hi] at hstep
    cases hstep
  | some instr =>
    obtain ⟨instr', hj0, verdict⟩ := checkDeadDefs_at ok hi
    cases verdict with
    | kept hEq chk =>
      subst instr'
      have hj : ctx.code'[ctx.new.pc]? = some instr := by
        rw [agree.pc]
        exact hj0
      exact step_deadDefs_kept ⟨ctx, instr, hlabels, agree, hi, hj, chk, hstep⟩
    | dropped dst
      chk =>
      have hj : ctx.code'[ctx.new.pc]? = some (.mov dst (.imm 0)) := by
        rw [agree.pc, ← chk.rewritten]
        exact hj0
      have hstep' :
        step ctx.setting ctx.code' ctx.new =
          some (ctx.new.next (setVal ctx.new.vals dst (BitVec.ofNat width 0))) := by
        rw [step_mov ctx.setting hj]
        rfl
      have finish :
        ∀ {val : Word width},
          ctx.old.next (setVal ctx.old.vals dst val) = ctx.cfg →
            ∃ cfg',
              step ctx.setting ctx.code' ctx.new = some cfg' ∧ CfgAgree ctx.live ctx.cfg cfg' :=
        fun hcfg => by
        rw [← hcfg]
        refine
          ⟨ctx.new.next (setVal ctx.new.vals dst (BitVec.ofNat width 0)), hstep',
            ⟨by simp [agree.pc], agree.mem, agree.world, agree.cost, agree.calls, fun x hx => ?_⟩⟩
        have hne : x ≠ dst := fun h => by
          subst h
          have hnd := chk.dead
          rw [List.contains_iff_mem.mpr hx] at hnd
          cases hnd
        simp only [setVal, hne, ↓reduceIte]
        exact agree.vals x (List.contains_iff_mem.mp (chk.liveSub x hx))
      have hpd := chk.pureDef
      cases instr <;> simp only [pureDefOf, Option.some.injEq, reduceCtorEq] at hpd
      · subst hpd
        rw [step_mov ctx.setting hi] at hstep
        exact finish (Option.some.inj hstep)
      · subst hpd
        rw [step_bin ctx.setting hi] at hstep
        exact finish (Option.some.inj hstep)
      · subst hpd
        rw [step_frameAddr ctx.setting hi] at hstep
        exact finish (Option.some.inj hstep)

/-- Multi-step lockstep simulation for validated dead-definition elimination. -/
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
    | some
      cfg =>
      obtain ⟨cfg', hs', hagr⟩ :=
        step_deadDefs ⟨setting, code, code', live, old, new, cfg⟩ ok agree hs
      rw [hs']
      cases cfg with
      | running _ =>
        cases cfg' with
        | running _ => exact runSteps_deadDefs setting ok out steps _ _ hagr (by simpa [hs] using h)
        | returned _ => cases hagr
      | returned _ =>
        cases cfg' with
        | running _ => cases hagr
        | returned _ =>
          cases hagr
          simpa [hs] using h

/-- Validated dead-definition elimination preserves function behavior. -/
private theorem dropDeadDefs_keeps {width : Nat} (fn : Fn Nat) :
    Opt.Keeps width fn (Opt.withCode fn (dropDeadDefs fn.code)) := by
  simp only [dropDeadDefs]
  split
  · rename_i ok
    exact
      Opt.keeps_of_runSteps fun setting state steps out _ hrun =>
        ⟨steps,
          runSteps_deadDefs setting ok out steps state state
            ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩ hrun⟩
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
    | mov dst
      src =>
      rcases dst with _ | _ <;> rcases src with (_ | _) | _ <;> simp only [hci] at hall
      · rw [hci] at hget
        rw [runSteps, step_mov setting hget]
        simpa [State.next, Operand.eval, setVal_self, Nat.add_assoc, Nat.add_comm 1 d] using hnext
      all_goals cases hall.1
    | _ => simp [hci] at hall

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

/-- Forward simulation bundle for `maskDead`. -/
private def maskSim (width : Nat) : Opt.ForwardSim width Bool where
  pass := { empty := false, stepInstr := stepMask }
  Hold := fun _ _ d => d = false
  holdEmpty := fun _ _ => rfl
  labelReset := fun _ _ => rfl

/-- Masking dead straight-line code preserves function behavior. -/
private theorem maskDead_keeps {width : Nat} (fn : Fn Nat) :
    Opt.Keeps width fn (Opt.withCode fn (maskDead fn.code)) := by
  refine Opt.forwardRewrite_keeps (maskSim width) ?_ fn
  intro setting code state d instr hd hget hget'
  dsimp only [maskSim, Opt.StepPreserves] at hd hget' ⊢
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
  split at hp
  · next cmp a b l1 l2 cmp' a' b' l2' h1 hc1 hj
      hc1' =>
      split at hp
      · rename_i hc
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
            setVal_self]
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
      · cases hp
  · cases hp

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
      have hnsNxt : NotSecond ctx.code ctx.code' nxt.pc := by
        rcases step_pc ctx.setting hs with hpc | ⟨_, hf⟩
        · right
          rw [hpc]
          exact invertedPair_none_of_same hsame
        · exact notSecond_of_findLabel hf
      obtain ⟨ns, hns⟩ := ctx.ih s (Nat.lt_succ_self s) nxt hnsNxt hrun
      exact ⟨ns + 1, by simp [runSteps, hstep, hs, hns]⟩

/-- Any code accepted by `checkCfg` reproduces every returning execution of `code`. -/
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
      | some
        instr =>
        have hcheck :=
          hok.2 (instr, st.pc)
            (List.mem_iff_getElem?.mpr ⟨st.pc, by simp [List.getElem?_zipIdx, hi]⟩)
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
          simp only [runSteps, step_mov setting hj, State.next, Operand.eval, setVal_self]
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
