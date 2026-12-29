module

public import Millipede.Backend.LinStep
public import Millipede.Compile.LinTicks

/-!
# The checker of loop-invariant code motion

`checkStep` validates one loop-hoisting step proposed for a Lin function's code. Given a
`LoopPlan` naming a loop region `[headerPc, backPc]`, a boolean `mask` separating instructions to
keep in the loop from instructions to hoist into its preheader, and a liveness table `live`, it
checks that the header is a label, `live` is valid over the code, no external instruction jumps into
the loop, no label inside the loop shadows one before it, the loop contains no `call`, every
hoisted instruction is pure (`mov`, `bin`, or `frameAddr`), no hoisted destination is live at the
loop header or written again in the loop, and every operand read by a hoisted instruction is either
invariant in the loop or defined by an earlier hoisted instruction.

The checker constructs `pre ++ hoisted ++ loop' ++ post` only when all checks succeed, leaving the
length of the code and every nonzero `tick` unchanged. Structural lemmas in this file relate the
instructions, labels, and indices of the split code to the original code for `LicmSound`.
-/

namespace Millipede.Backend.LicmCheck

open Millipede.Lin

/-- A proposed single-loop hoisting transformation for `code`. This is data. -/
public structure LoopPlan where
  /-- index in `code` of the loop header label -/
  headerPc : Nat
  /-- index in `code` of the last instruction of the loop region -/
  backPc : Nat
  /-- per-instruction mask over `[headerPc, backPc]`: `true` keeps, `false` hoists -/
  mask : List Bool
  /-- slots live before each instruction of `code` -/
  live : List (List Nat)
  deriving Repr

/-- The destination slot of a pure, non-trapping instruction that LICM may hoist, or `none`. -/
@[expose]
public def dstOf : Instr Nat → Option Nat
  | .mov dst _ | .bin dst _ _ _ | .frameAddr dst _ => some dst
  | _ => none

/-- The label an instruction may jump to, if it is a jump. -/
@[expose]
public def jumpTarget : Instr Nat → Option Nat
  | .jmp l | .jnz _ l | .jcmp _ _ _ l => some l
  | _ => none

/-- Whether an instruction does not jump to any label in `labels`. -/
@[expose]
public def noJumpTo (labels : List Nat) (instr : Instr Nat) : Bool :=
  match jumpTarget instr with
  | some l => !labels.contains l
  | none => true

/-- Whether an instruction is not a `call`, which in Lin may clobber arbitrary slots. -/
@[expose]
public def noCall : Instr Nat → Bool
  | .call _ _ _ _ => false
  | _ => true

/-- The slots live before the instruction at `pc`, or `[]` past the end. -/
@[expose]
public def liveAt (live : List (List Nat)) (pc : Nat) : List Nat :=
  live.getD pc []

/-- Check that `live` covers all uses and is closed backward along every control-flow edge. -/
@[expose]
public def checkLiveValid (code : List (Instr Nat)) (live : List (List Nat)) : Bool :=
  live.length == code.length &&
    code.zipIdx.all fun (instr, pc) =>
      let inn := liveAt live pc
      (usesOf instr).all inn.contains &&
        (successors code pc instr).all fun q =>
          (liveAt live q).all fun x => (defsOf instr).contains x || inn.contains x

/-- Extract either the kept (`keep = true`) or hoisted (`keep = false`) instructions of a loop
according to `mask`. -/
@[expose]
public def filterMask (keep : Bool) : List (Instr Nat) → List Bool → List (Instr Nat)
  | instr :: rest, k :: ks =>
    if k = keep then instr :: filterMask keep rest ks else filterMask keep rest ks
  | _, _ => []

/-- Number of kept (`true`) entries in `mask` strictly before index `i`. -/
@[expose]
public def keptBefore (mask : List Bool) (i : Nat) : Nat :=
  (mask.take i).count true

/-- Original loop index corresponding to kept instruction index `j` under `mask`. -/
@[expose]
public def origIndex : List Bool → Nat → Nat
  | [], j => j
  | true :: _, 0 => 0
  | true :: ks, j + 1 => origIndex ks j + 1
  | false :: ks, j => origIndex ks j + 1

/-- Check that each instruction in a hoisted sequence is pure, defines a fresh slot not live at the
loop header and not written in the remaining loop body, and reads only invariant slots or slots
defined earlier in the hoisted sequence. -/
@[expose]
public def checkHoistedSeq (remDefs liveHeader defined : List Nat) : List (Instr Nat) → Bool
  | [] => true
  | instr :: rest =>
    match dstOf instr with
    | none => false
    | some dst =>
      !defined.contains dst && !remDefs.contains dst && !liveHeader.contains dst &&
        (usesOf instr).all
          (fun u => !remDefs.contains u && (defined.contains u || liveHeader.contains u)) &&
        checkHoistedSeq remDefs liveHeader (dst :: defined) rest

/-- The prefix of `code` before the loop header. -/
@[expose]
public def preOf (code : List (Instr Nat)) (plan : LoopPlan) : List (Instr Nat) :=
  code.take plan.headerPc

/-- The loop slice of `code` from `headerPc` through `backPc`. -/
@[expose]
public def loopOf (code : List (Instr Nat)) (plan : LoopPlan) : List (Instr Nat) :=
  (code.drop plan.headerPc).take (plan.backPc + 1 - plan.headerPc)

/-- The suffix of `code` after `backPc`. -/
@[expose]
public def postOf (code : List (Instr Nat)) (plan : LoopPlan) : List (Instr Nat) :=
  code.drop (plan.backPc + 1)

/-- The hoisted instructions extracted from `loopOf code plan` according to `plan.mask`. -/
@[expose]
public def hoistedOf (code : List (Instr Nat)) (plan : LoopPlan) : List (Instr Nat) :=
  filterMask false (loopOf code plan) plan.mask

/-- The kept instructions remaining in the loop according to `plan.mask`. -/
@[expose]
public def loop'Of (code : List (Instr Nat)) (plan : LoopPlan) : List (Instr Nat) :=
  filterMask true (loopOf code plan) plan.mask

/-- Validate `plan` against `code` and build the transformed code on acceptance. -/
@[expose]
public def checkStep (code : List (Instr Nat)) (plan : LoopPlan) :
    Except String (List (Instr Nat)) :=
  if !(plan.headerPc ≤ plan.backPc ∧ plan.backPc < code.length) then .error "invalid loop bounds"
  else
    if !(plan.mask.length == plan.backPc + 1 - plan.headerPc) then .error "mask length mismatch"
    else
      match code[plan.headerPc]? with
      | some (.label _) =>
        if !checkLiveValid code plan.live then .error "invalid liveness table"
        else
          let pre : List (Instr Nat) := preOf code plan
          let loop : List (Instr Nat) := loopOf code plan
          let post : List (Instr Nat) := postOf code plan
          let hoisted : List (Instr Nat) := filterMask false loop plan.mask
          let loop' : List (Instr Nat) := filterMask true loop plan.mask
          let preLabels : List Nat := pre.filterMap labelOf
          let loopLabels : List Nat := loop.filterMap labelOf
          if !loopLabels.all (!preLabels.contains ·) then
            .error "loop label shadows a label before the loop"
          else
            if !(pre ++ post).all (noJumpTo loopLabels) then .error "external jump enters the loop"
            else
              if !loop'.all noCall then .error "call inside loop"
              else
                if !(plan.mask.getLast? == some true) then
                  .error "loop must end with a non-hoisted instruction"
                else
                  if
                      !checkHoistedSeq (loop'.flatMap defsOf) (liveAt plan.live plan.headerPc) []
                          hoisted then
                    .error "hoisted instruction is not pure, invariant, and dead at header"
                  else .ok (pre ++ hoisted ++ loop' ++ post)
      | _ => .error "loop header is not a label"

/-! ## Evidence established by `checkStep` -/

/-- The properties established when `checkStep` accepts a loop hoist. This is proof-only
evidence. -/
public structure Checked (code : List (Instr Nat)) (plan : LoopPlan) (code' : List (Instr Nat)) :
    Prop where
  /-- `pre` has length `plan.headerPc` -/
  preLen : (preOf code plan).length = plan.headerPc
  /-- `loop` has length `plan.backPc + 1 - plan.headerPc` -/
  loopLen : (loopOf code plan).length = plan.backPc + 1 - plan.headerPc
  /-- `plan.mask` matches `loop` in length -/
  maskLen : plan.mask.length = (loopOf code plan).length
  /-- original code decomposition -/
  codeEq : code = preOf code plan ++ loopOf code plan ++ postOf code plan
  /-- new code decomposition -/
  code'Eq : code' = preOf code plan ++ hoistedOf code plan ++ loop'Of code plan ++ postOf code plan
  /-- the loop starts with a label -/
  headerLabel : ∃ l, (loopOf code plan)[0]? = some (.label l)
  /-- liveness is valid on `code` -/
  liveValid : checkLiveValid code plan.live = true
  /-- no label in `loop` shadows one in `pre` -/
  disjointLabels :
    ∀ l ∈ (loopOf code plan).filterMap labelOf, l ∉ (preOf code plan).filterMap labelOf
  /-- nothing in `pre` or `post` jumps to a label defined in `loop` -/
  noEntryJump :
    ∀ instr ∈ preOf code plan ++ postOf code plan,
      noJumpTo ((loopOf code plan).filterMap labelOf) instr = true
  /-- no `call` remains in `loop'` -/
  noCallInLoop : ∀ instr ∈ loop'Of code plan, noCall instr = true
  /-- the last instruction of `loop` is kept -/
  lastKept : plan.mask.getLast? = some true
  /-- the hoisted sequence passes `checkHoistedSeq` -/
  hoistedOk :
    checkHoistedSeq ((loop'Of code plan).flatMap defsOf) (liveAt plan.live plan.headerPc) []
        (hoistedOf code plan) =
      true

/-- A guarded `Except` branch succeeding implies the guard is `true` and the continuation
succeeds. -/
private theorem ite_ok {α : Type} {c : Bool} {e : String} {x : Except String α} {v : α}
    (h : (if !c then .error e else x) = .ok v) : c = true ∧ x = .ok v := by cases c <;> simp_all

/-- Unpack `Checked` from a successful `checkStep`. -/
public theorem checkStep_ok {code : List (Instr Nat)} {plan : LoopPlan} {code' : List (Instr Nat)}
    (ok : checkStep code plan = .ok code') : Checked code plan code' := by
  unfold checkStep at ok
  obtain ⟨hBounds, ok⟩ := ite_ok ok
  obtain ⟨hMask, ok⟩ := ite_ok ok
  cases hHdr : code[plan.headerPc]? with
  | none => simp [hHdr] at ok
  | some instr =>
    cases instr with
    | label l =>
      rw [hHdr] at ok
      dsimp only at ok
      obtain ⟨hLive, ok⟩ := ite_ok ok
      obtain ⟨hDisj, ok⟩ := ite_ok ok
      obtain ⟨hNoEntry, ok⟩ := ite_ok ok
      obtain ⟨hNoCall, ok⟩ := ite_ok ok
      obtain ⟨hLast, ok⟩ := ite_ok ok
      obtain ⟨hHoist, ok⟩ := ite_ok ok
      simp only [Except.ok.injEq] at ok
      subst ok
      simp only [decide_eq_true_eq, beq_iff_eq] at hBounds hMask hLast
      obtain ⟨hLe, hLt⟩ := hBounds
      have hPre : (preOf code plan).length = plan.headerPc := by
        rw [preOf, List.length_take]
        omega
      have hLoop : (loopOf code plan).length = plan.backPc + 1 - plan.headerPc := by
        rw [loopOf, List.length_take, List.length_drop]
        omega
      have hDecomp : code = preOf code plan ++ loopOf code plan ++ postOf code plan := by
        simp only [preOf, loopOf, postOf, List.append_assoc]
        have h2 := List.take_append_drop (plan.backPc + 1 - plan.headerPc) (code.drop plan.headerPc)
        rw [List.drop_drop,
          show plan.headerPc + (plan.backPc + 1 - plan.headerPc) = plan.backPc + 1 by omega] at h2
        rw [h2, List.take_append_drop]
      have hHdr' : ∃ l, (loopOf code plan)[0]? = some (.label l) := by
        simp only [loopOf, List.getElem?_take,
          show (0 : Nat) < plan.backPc + 1 - plan.headerPc by omega, ↓reduceIte, List.getElem?_drop,
          Nat.add_zero]
        exact ⟨l, hHdr⟩
      exact
        { preLen := hPre, loopLen := hLoop, maskLen := by rw [hMask, hLoop]
          codeEq := hDecomp, code'Eq := rfl, headerLabel := hHdr', liveValid := hLive
          disjointLabels := fun l hl => by simpa using List.all_eq_true.mp hDisj l hl
          noEntryJump := fun instr hi => List.all_eq_true.mp hNoEntry instr hi
          noCallInLoop := fun instr hi => List.all_eq_true.mp hNoCall instr hi
          lastKept := hLast, hoistedOk := hHoist }
    | _ => simp [hHdr] at ok

/-! ## Structural lemmas for `filterMask`, `keptBefore`, `origIndex`, and `findLabel` -/

/-- Pure hoistable instructions define no label, charge nothing, never call, and fall through. -/
public theorem dstOf_isSome_props {instr : Instr Nat} (h : (dstOf instr).isSome = true) :
    labelOf instr = none ∧
      instr.charge = 0 ∧ noCall instr = true ∧ ∀ code pc, instr.succs code pc = [pc + 1] := by
  cases instr <;>
    first
    | exact ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
    | exact absurd h (by simp [dstOf])

/-- A pure hoistable instruction defines no label. -/
public theorem dstOf_isSome_labelOf {instr : Instr Nat} (h : (dstOf instr).isSome = true) :
    labelOf instr = none := by
  cases instr <;>
    first
    | rfl
    | exact absurd h (by simp [dstOf])

/-- A pure hoistable instruction has zero tick charge. -/
public theorem dstOf_isSome_charge {instr : Instr Nat} (h : (dstOf instr).isSome = true) :
    instr.charge = 0 := by
  cases instr <;>
    first
    | rfl
    | exact absurd h (by simp [dstOf])

/-- A pure hoistable instruction has only the fallthrough successor `pc + 1`. -/
public theorem dstOf_isSome_succs {instr : Instr Nat} (h : (dstOf instr).isSome = true)
    (code : List (Instr Nat)) (pc : Nat) : instr.succs code pc = [pc + 1] := by
  cases instr <;>
    first
    | rfl
    | exact absurd h (by simp [dstOf])

/-- Length sum of kept and hoisted slices equals the loop slice length. -/
public theorem filterMask_length (xs : List (Instr Nat)) (mask : List Bool)
    (h : mask.length = xs.length) :
    (filterMask false xs mask).length + (filterMask true xs mask).length = xs.length := by
  induction xs generalizing mask with
  | nil => cases mask <;> simp_all [filterMask]
  | cons x xs ih =>
    cases mask with
    | nil => simp at h
    | cons k ks =>
      have ih' := ih ks (by simpa using h)
      cases k <;> simp [filterMask] <;> omega

/-- Hoisted pure instructions define no labels and have zero tick charge. -/
public theorem filterMask_pure_false_none {xs : List (Instr Nat)} {mask : List Bool}
    (h : ∀ instr ∈ filterMask false xs mask, (dstOf instr).isSome) :
    ∀ instr ∈ filterMask false xs mask, labelOf instr = none ∧ instr.charge = 0 := fun instr hi =>
  ⟨dstOf_isSome_labelOf (h instr hi), dstOf_isSome_charge (h instr hi)⟩

/-- Every instruction accepted by `checkHoistedSeq` has `dstOf` defined. -/
public theorem checkHoistedSeq_dsts {remDefs liveHeader defined : List Nat} {xs : List (Instr Nat)}
    (ok : checkHoistedSeq remDefs liveHeader defined xs = true) :
    ∀ instr ∈ xs, (dstOf instr).isSome := by
  induction xs generalizing defined with
  | nil =>
    intro _ h
    cases h
  | cons x rest ih =>
    simp only [checkHoistedSeq] at ok
    cases hx : dstOf x with
    | none => simp [hx] at ok
    | some d =>
      simp only [hx, Bool.and_eq_true] at ok
      intro instr hi
      rcases List.mem_cons.mp hi with rfl | hi
      · simp [hx]
      · exact ih ok.2 instr hi

/-- No instructions precede index 0 in a kept-mask count. -/
@[simp]
public theorem keptBefore_zero (mask : List Bool) : keptBefore mask 0 = 0 := by simp [keptBefore]

/-- Keeping instruction `i` increments `keptBefore` by one. -/
public theorem keptBefore_succ_true {mask : List Bool} {i : Nat} (h : mask[i]? = some true) :
    keptBefore mask (i + 1) = keptBefore mask i + 1 := by simp [keptBefore, List.take_add_one, h]

/-- Dropping instruction `i` leaves `keptBefore` unchanged. -/
public theorem keptBefore_succ_false {mask : List Bool} {i : Nat} (h : mask[i]? = some false) :
    keptBefore mask (i + 1) = keptBefore mask i := by simp [keptBefore, List.take_add_one, h]

/-- The kept count across the full slice equals the length of `filterMask true`. -/
public theorem keptBefore_len {xs : List (Instr Nat)} {mask : List Bool}
    (h : mask.length = xs.length) :
    keptBefore mask xs.length = (filterMask true xs mask).length := by
  induction xs generalizing mask with
  | nil => cases mask <;> simp_all [keptBefore, filterMask]
  | cons _ xs ih =>
    cases mask with
    | nil => simp at h
    | cons k ks =>
      have ih' := ih (by simpa using h)
      cases k <;> simpa [keptBefore, filterMask, List.take_succ_cons] using ih'

/-- An instruction slice paired with a same-length boolean selection mask. This is a mix: `xs`
and `mask` are data, and `lenEq` is a proof. -/
public structure MaskedCode where
  /-- loop instruction slice -/
  xs : List (Instr Nat)
  /-- selection mask over `xs` -/
  mask : List Bool
  /-- `mask` and `xs` have equal length -/
  lenEq : mask.length = xs.length

/-- Indexing `filterMask true` at `keptBefore mask i` retrieves the kept instruction at `i`. -/
public theorem filterMask_get_keptBefore (m : MaskedCode) {i : Nat} {instr : Instr Nat}
    (hi : m.xs[i]? = some instr) (hk : m.mask[i]? = some true) :
    (filterMask true m.xs m.mask)[keptBefore m.mask i]? = some instr := by
  cases m with
  | mk xs mask hlen =>
    dsimp only at hi hk ⊢
    induction xs generalizing mask i with
    | nil => simp at hi
    | cons x xs ih =>
      cases mask with
      | nil => simp at hlen
      | cons k ks =>
        have hk' : ks.length = xs.length := by simpa using hlen
        cases i with
        | zero =>
          cases hi
          cases hk
          simp [filterMask, keptBefore]
        | succ
          i =>
          cases k <;>
            simp only [filterMask, Bool.false_eq_true, ↓reduceIte, keptBefore, List.take_succ_cons,
              List.count_cons, beq_iff_eq]
          · exact ih ks hk' hi hk
          · rw [List.getElem?_cons_succ]
            exact ih ks hk' hi hk

/-- An instruction at an index with `mask[i]? = some false` belongs to `filterMask false`. -/
public theorem filterMask_get_false (m : MaskedCode) {i : Nat} {instr : Instr Nat}
    (hi : m.xs[i]? = some instr) (hk : m.mask[i]? = some false) :
    instr ∈ filterMask false m.xs m.mask := by
  cases m with
  | mk xs mask hlen =>
    dsimp only at hi hk ⊢
    induction xs generalizing mask i with
    | nil => simp at hi
    | cons x xs ih =>
      cases mask with
      | nil => simp at hlen
      | cons k ks =>
        have hk' : ks.length = xs.length := by simpa using hlen
        cases i with
        | zero =>
          cases hi
          cases hk
          simp [filterMask]
        | succ i =>
          cases k <;> simp only [filterMask, Bool.true_eq_false, ↓reduceIte]
          · exact .tail _ (ih ks hk' hi hk)
          · exact ih ks hk' hi hk

/-- Any valid index into `filterMask true` maps via `origIndex` to a valid index in `xs`. -/
public theorem origIndex_lt {xs : List (Instr Nat)} {mask : List Bool} {j : Nat}
    (hlen : mask.length = xs.length) (hj : j < (filterMask true xs mask).length) :
    origIndex mask j < xs.length := by
  induction xs generalizing mask j with
  | nil => simp [filterMask] at hj
  | cons _ xs ih =>
    cases mask with
    | nil => simp at hlen
    | cons k ks =>
      have hk' : ks.length = xs.length := by simpa using hlen
      cases k <;> cases j <;> simp_all [filterMask, origIndex] <;>
        exact Nat.succ_lt_succ (ih hk' (by omega))

/-- `origIndex mask j` locates a kept entry matching `(filterMask true xs mask)[j]?` and inverts
`keptBefore`. -/
public theorem origIndex_spec {xs : List (Instr Nat)} {mask : List Bool} {j : Nat}
    (hlen : mask.length = xs.length) (hj : j < (filterMask true xs mask).length) :
    mask[origIndex mask j]? = some true ∧
      (filterMask true xs mask)[j]? = xs[origIndex mask j]? ∧
      keptBefore mask (origIndex mask j) = j := by
  induction xs generalizing mask j with
  | nil => simp [filterMask] at hj
  | cons x xs ih =>
    cases mask with
    | nil => simp at hlen
    | cons k ks =>
      have hk' : ks.length = xs.length := by simpa using hlen
      cases k
      · simp only [filterMask, Bool.false_eq_true, ↓reduceIte] at hj
        obtain ⟨hm, heq, hkb⟩ := ih hk' hj
        exact ⟨hm, heq, by simpa [origIndex, keptBefore, List.take_succ_cons] using hkb⟩
      · cases j with
        | zero => simp [origIndex, filterMask, keptBefore]
        | succ j =>
          simp only [filterMask, ↓reduceIte, List.length_cons] at hj
          obtain ⟨hm, heq, hkb⟩ := ih hk' (Nat.lt_of_succ_lt_succ hj)
          refine ⟨hm, heq, ?_⟩
          simpa [origIndex, keptBefore, List.take_succ_cons] using hkb

/-- `origIndex` is strictly increasing in the kept index. -/
public theorem origIndex_lt_succ {mask : List Bool} (j : Nat) :
    origIndex mask j < origIndex mask (j + 1) := by
  induction mask generalizing j with
  | nil => simp [origIndex]
  | cons k ks ih => cases k <;> cases j <;> simp [origIndex, ih]

/-- `origIndex` is a left inverse to `keptBefore` on kept indices. -/
public theorem origIndex_keptBefore {mask : List Bool} {i : Nat} (h : mask[i]? = some true) :
    origIndex mask (keptBefore mask i) = i := by
  induction mask generalizing i with
  | nil => simp at h
  | cons k ks ih =>
    cases i with
    | zero =>
      cases h
      simp [keptBefore, origIndex]
    | succ i =>
      simp only [List.getElem?_cons_succ] at h
      have ih' := ih h
      cases k <;> simpa [keptBefore, List.take_succ_cons, origIndex] using ih'

/-- Every index strictly before `origIndex mask 0` is marked `false`. -/
private theorem origIndex_zero_false {mask : List Bool} {k : Nat} (hk : k < origIndex mask 0) :
    mask[k]? = some false := by
  induction mask generalizing k with
  | nil => simp [origIndex] at hk
  | cons b ks ih =>
    cases b
    · cases k with
      | zero => rfl
      | succ k => exact ih (by simpa [origIndex] using hk)
    · simp [origIndex] at hk

/-- Every index strictly between consecutive `origIndex` positions is marked `false`. -/
public theorem origIndex_gap_false {mask : List Bool} {j k : Nat} (hlo : origIndex mask j < k)
    (hhi : k < origIndex mask (j + 1)) : mask[k]? = some false := by
  induction mask generalizing j k with
  | nil =>
    simp [origIndex] at hlo hhi
    omega
  | cons b ks ih =>
    cases k with
    | zero => cases b <;> cases j <;> simp [origIndex] at hlo
    | succ k =>
      cases b
      · exact ih (by simpa [origIndex] using hlo) (by simpa [origIndex] using hhi)
      · cases j with
        | zero => exact origIndex_zero_false (mask := ks) (by simpa [origIndex] using hhi)
        | succ j => exact ih (by simpa [origIndex] using hlo) (by simpa [origIndex] using hhi)

/-- Keeping the last entry of `mask` makes `filterMask true` nonempty and places its final entry at
the end of `xs`. -/
public theorem origIndex_last {xs : List (Instr Nat)} {mask : List Bool}
    (hlen : mask.length = xs.length) (hlast : mask.getLast? = some true) :
    0 < (filterMask true xs mask).length ∧
      origIndex mask ((filterMask true xs mask).length - 1) + 1 = xs.length := by
  induction xs generalizing mask with
  | nil => cases mask <;> simp at hlen hlast
  | cons x xs ih =>
    cases mask with
    | nil => simp at hlen
    | cons b ks =>
      have hk' : ks.length = xs.length := by simpa using hlen
      cases ks with
      | nil =>
        obtain rfl := List.eq_nil_of_length_eq_zero hk'.symm
        obtain rfl : b = true := by simpa using hlast
        simp [filterMask, origIndex]
      | cons b2 ks2 =>
        obtain ⟨hne, hlastIdx⟩ := ih hk' (by simpa using hlast)
        cases b
        · simp only [filterMask, Bool.false_eq_true, ↓reduceIte, origIndex, List.length_cons]
          exact ⟨hne, by omega⟩
        · simp only [filterMask, ↓reduceIte, List.length_cons]
          cases hlen' : (filterMask true xs (b2 :: ks2)).length with
          | zero => omega
          | succ m =>
            rw [hlen', Nat.add_sub_cancel] at hlastIdx
            simp only [origIndex, Nat.add_sub_cancel]
            exact ⟨by omega, by omega⟩

/-- Label lookup across an appended list checks `xs` before offsetting a match in `ys`. -/
public theorem findLabel_append {L : Type} (xs ys : List (Instr L)) (l : Nat) :
    findLabel (xs ++ ys) l =
      match findLabel xs l with
      | some p => some p
      | none => (findLabel ys l).map (xs.length + ·) := by
  induction xs with
  | nil => simp [findLabel]
  | cons x xs ih =>
    rw [List.cons_append, findLabel_cons, findLabel_cons, ih]
    split
    · rfl
    · cases findLabel xs l <;>
        simp [Option.map_map, Function.comp_def, Nat.add_assoc, Nat.add_comm 1]

/-- `findLabel` returns `none` on any slice containing no labels. -/
public theorem findLabel_none_of_noLabel {L : Type} {xs : List (Instr L)}
    (h : ∀ instr ∈ xs, labelOf instr = none) (l : Nat) : findLabel xs l = none := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [findLabel_cons, h x (.head _), ih fun y hy => h y (.tail _ hy)]

/-- `findLabel` succeeds if and only if `l` appears in `xs.filterMap labelOf`. -/
private theorem findLabel_isSome_iff {L : Type} (xs : List (Instr L)) (l : Nat) :
    (findLabel xs l).isSome ↔ l ∈ xs.filterMap labelOf := by
  induction xs with
  | nil => simp [findLabel]
  | cons x xs ih =>
    rw [findLabel_cons]
    cases hx : labelOf x with
    | none => simp [hx, ← ih]
    | some l' => by_cases eq : l' = l <;> simp_all [Ne.symm]

/-- Dropping only label-free instructions preserves `filterMap labelOf`. -/
private theorem filterMap_labelOf_filterMask_true {xs : List (Instr Nat)} {mask : List Bool}
    (hlen : mask.length = xs.length)
    (noLabel : ∀ instr ∈ filterMask false xs mask, labelOf instr = none) :
    (filterMask true xs mask).filterMap labelOf = xs.filterMap labelOf := by
  induction xs generalizing mask with
  | nil => cases mask <;> simp_all [filterMask]
  | cons x xs ih =>
    cases mask with
    | nil => simp at hlen
    | cons k ks =>
      have hk' : ks.length = xs.length := by simpa using hlen
      cases k <;>
        simp only [filterMask, Bool.false_eq_true, ↓reduceIte, List.filterMap_cons] at noLabel ⊢
      · rw [noLabel x (.head _)]
        exact ih hk' fun y hy => noLabel y (.tail _ hy)
      · cases labelOf x <;> simp [ih hk' noLabel]

/-- Label lookup in `filterMask true` translates found positions via `keptBefore` when no label is
dropped. -/
public theorem findLabel_filterMask_true {xs : List (Instr Nat)} {mask : List Bool}
    (hlen : mask.length = xs.length)
    (noLabel : ∀ instr ∈ filterMask false xs mask, labelOf instr = none) {l i : Nat}
    (h : findLabel xs l = some i) :
    findLabel (filterMask true xs mask) l = some (keptBefore mask i) := by
  induction xs generalizing mask i with
  | nil => simp [findLabel] at h
  | cons x xs ih =>
    cases mask with
    | nil => simp at hlen
    | cons k ks =>
      have hk' : ks.length = xs.length := by simpa using hlen
      rw [findLabel_cons] at h
      cases k <;> simp only [filterMask, Bool.false_eq_true, ↓reduceIte] at noLabel ⊢
      · simp only [noLabel x (.head _), reduceCtorEq, ↓reduceIte, Option.map_eq_some_iff] at h
        obtain ⟨q, hq, rfl⟩ := h
        simpa [keptBefore, List.take_succ_cons] using ih hk' (fun y hy => noLabel y (.tail _ hy)) hq
      · rw [findLabel_cons]
        split at h
        · cases h
          simp_all [keptBefore]
        · obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
          simp [*, ih hk' noLabel hq, keptBefore, List.take_succ_cons]

/-- Missing labels remain missing in `filterMask true` when no label is dropped. -/
public theorem findLabel_none_filterMask_true {xs : List (Instr Nat)} {mask : List Bool}
    (hlen : mask.length = xs.length)
    (noLabel : ∀ instr ∈ filterMask false xs mask, labelOf instr = none) {l : Nat}
    (h : findLabel xs l = none) : findLabel (filterMask true xs mask) l = none := by
  have h1 : ¬(findLabel xs l).isSome := by simp [h]
  rw [findLabel_isSome_iff, ← filterMap_labelOf_filterMask_true hlen noLabel, ←
    findLabel_isSome_iff] at h1
  cases h2 : findLabel (filterMask true xs mask) l <;> simp_all

/-- Validated liveness information covers every use of `instr` and propagates successor liveness
across `instr`. -/
public theorem checkLiveValid_at {code : List (Instr Nat)} {live : List (List Nat)}
    (ok : checkLiveValid code live = true) {pc : Nat} {instr : Instr Nat}
    (h : code[pc]? = some instr) :
    (∀ x ∈ usesOf instr, x ∈ liveAt live pc) ∧
      (∀ q ∈ successors code pc instr,
        ∀ x ∈ liveAt live q, x ∈ defsOf instr ∨ x ∈ liveAt live pc) := by
  simp only [checkLiveValid, Bool.and_eq_true, List.all_eq_true] at ok
  have hmem : (instr, pc) ∈ code.zipIdx := by
    simp only [List.mem_iff_getElem?, List.getElem?_zipIdx, Option.map_eq_some_iff, Prod.mk.injEq]
    exact ⟨pc, instr, h, rfl, by simp⟩
  have hAt := ok.2 (instr, pc) hmem
  simp only [Bool.or_eq_true] at hAt
  exact ⟨fun x hx => by simpa using hAt.1 x hx, fun q hq x hx => by simpa using hAt.2 q hq x hx⟩

end Millipede.Backend.LicmCheck
