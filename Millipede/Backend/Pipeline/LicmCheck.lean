module

public import Millipede.Backend.LinStep
public import Millipede.Backend.Pipeline.Opt
import Millipede.Backend.Pipeline.CodeSlice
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
public abbrev dstOf : Instr Nat → Option Nat :=
  Opt.pureDefOf

/-- The label an instruction may jump to, if it is a jump. -/
public abbrev jumpTarget : Instr Nat → Option Nat :=
  Opt.jumpTarget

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
public abbrev liveAt (live : List (List Nat)) (pc : Nat) : List Nat :=
  Opt.liveAt live pc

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
      cases ok
      simp only [decide_eq_true_eq, beq_iff_eq] at hBounds hMask hLast
      have hLoop : (loopOf code plan).length = plan.backPc + 1 - plan.headerPc := by
        rw [loopOf, List.length_take, List.length_drop]
        omega
      refine
        { preLen := by
            rw [preOf, List.length_take]
            omega
          loopLen := hLoop, maskLen := by rw [hMask, hLoop]
          codeEq := by
            simp only [preOf, loopOf, postOf, List.append_assoc]
            have h2 :=
              List.take_append_drop (plan.backPc + 1 - plan.headerPc) (code.drop plan.headerPc)
            rw [List.drop_drop,
              show plan.headerPc + (plan.backPc + 1 - plan.headerPc) = plan.backPc + 1 by
                omega] at h2
            rw [h2, List.take_append_drop]
          code'Eq := rfl
          headerLabel :=
            ⟨l, by
              simpa [loopOf, List.getElem?_take,
                show (0 : Nat) < plan.backPc + 1 - plan.headerPc by omega, List.getElem?_drop] using
                hHdr⟩
          liveValid := hLive
          disjointLabels := fun l hl => by simpa using List.all_eq_true.mp hDisj l hl
          noEntryJump := fun instr hi => List.all_eq_true.mp hNoEntry instr hi
          noCallInLoop := fun instr hi => List.all_eq_true.mp hNoCall instr hi
          lastKept := hLast, hoistedOk := hHoist }
    | _ => simp [hHdr] at ok

/-! ## Structural lemmas for `filterMask`, `keptBefore`, `origIndex`, and `findLabel` -/

/-- A pure hoistable instruction defines no label. -/
public theorem dstOf_isSome_labelOf {instr : Instr Nat} (h : (dstOf instr).isSome = true) :
    labelOf instr = none := by cases instr <;> simp_all [Opt.pureDefOf, labelOf]

/-- A pure hoistable instruction has zero tick charge. -/
public theorem dstOf_isSome_charge {instr : Instr Nat} (h : (dstOf instr).isSome = true) :
    instr.charge = 0 := by cases instr <;> simp_all [Opt.pureDefOf, Instr.charge]

/-- A pure hoistable instruction has only the fallthrough successor `pc + 1`. -/
public theorem dstOf_isSome_succs {instr : Instr Nat} (h : (dstOf instr).isSome = true)
    (code : List (Instr Nat)) (pc : Nat) : instr.succs code pc = [pc + 1] := by
  cases instr <;> simp_all [Opt.pureDefOf, Instr.succs]

/-- Length sum of kept and hoisted slices equals the loop slice length. -/
public theorem filterMask_length :
    ∀ (xs : List (Instr Nat)) (mask : List Bool),
      mask.length = xs.length →
        (filterMask false xs mask).length + (filterMask true xs mask).length = xs.length
  | [], [], _ => rfl
  | _ :: xs, k :: ks, h => by
    have ih := filterMask_length xs ks (by simpa using h)
    cases k <;> simp [filterMask] <;> omega
  | [], _ :: _, h | _ :: _, [], h => by simp at h

/-- Every instruction accepted by `checkHoistedSeq` has `dstOf` defined. -/
public theorem checkHoistedSeq_dsts {remDefs liveHeader : List Nat} :
    ∀ {defined : List Nat} {xs : List (Instr Nat)},
      checkHoistedSeq remDefs liveHeader defined xs = true → ∀ instr ∈ xs, (dstOf instr).isSome
  | _, [], _, _, hi => nomatch hi
  | defined, x :: rest, ok, instr, hi => by
    simp only [checkHoistedSeq] at ok
    cases hx : dstOf x with
    | none => simp [hx] at ok
    | some d =>
      simp only [hx, Bool.and_eq_true] at ok
      rcases List.mem_cons.mp hi with rfl | hi
      · simp [hx]
      · exact checkHoistedSeq_dsts ok.2 instr hi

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
public theorem keptBefore_len :
    ∀ {xs : List (Instr Nat)} {mask : List Bool},
      mask.length = xs.length → keptBefore mask xs.length = (filterMask true xs mask).length
  | [], [], _ => rfl
  | _ :: xs, k :: ks, h => by
    have ih := keptBefore_len (xs := xs) (mask := ks) (by simpa using h)
    cases k <;> simpa [keptBefore, filterMask, List.take_succ_cons] using ih
  | [], _ :: _, h | _ :: _, [], h => by simp at h

/-- Indexing `filterMask true` at `keptBefore mask i` retrieves the kept instruction at `i`. -/
public theorem filterMask_get_keptBefore :
    ∀ {xs : List (Instr Nat)} {mask : List Bool} {i : Nat} {instr : Instr Nat},
      mask.length = xs.length →
        xs[i]? = some instr →
        mask[i]? = some true → (filterMask true xs mask)[keptBefore mask i]? = some instr
  | _ :: _, true :: _, 0, _, _, hi, _ => by
    cases hi
    rfl
  | _ :: _, false :: _, 0, _, _, _, hk => by cases hk
  | _ :: xs, k :: ks, i + 1, _, hlen, hi, hk => by
    cases k <;>
      simpa [filterMask, keptBefore, List.take_succ_cons, List.count_cons] using
        filterMask_get_keptBefore (xs := xs) (mask := ks) (i := i) (by simpa using hlen) hi hk
  | [], _, _, _, _, hi, _ => by simp at hi
  | _ :: _, [], _, _, hlen, _, _ => by simp at hlen

/-- An instruction at an index with `mask[i]? = some false` belongs to `filterMask false`. -/
public theorem filterMask_get_false :
    ∀ {xs : List (Instr Nat)} {mask : List Bool} {i : Nat} {instr : Instr Nat},
      mask.length = xs.length →
        xs[i]? = some instr → mask[i]? = some false → instr ∈ filterMask false xs mask
  | _ :: _, false :: _, 0, _, _, hi, _ => by
    cases hi
    exact .head _
  | _ :: _, true :: _, 0, _, _, _, hk => by cases hk
  | _ :: xs, false :: ks, i + 1, _, hlen, hi, hk =>
    .tail _ (filterMask_get_false (xs := xs) (mask := ks) (i := i) (by simpa using hlen) hi hk)
  | _ :: xs, true :: ks, i + 1, _, hlen, hi, hk =>
    filterMask_get_false (xs := xs) (mask := ks) (i := i) (by simpa using hlen) hi hk
  | [], _, _, _, _, hi, _ => by simp at hi
  | _ :: _, [], _, _, hlen, _, _ => by simp at hlen

/-- Any valid index into `filterMask true` maps via `origIndex` to a valid index in `xs`. -/
public theorem origIndex_lt :
    ∀ {xs : List (Instr Nat)} {mask : List Bool} {j : Nat},
      mask.length = xs.length → j < (filterMask true xs mask).length → origIndex mask j < xs.length
  | [], _, _, _, hj => by simp [filterMask] at hj
  | _ :: _, [], _, hlen, _ => by simp at hlen
  | _ :: xs, false :: ks, j, hlen, hj =>
    Nat.succ_lt_succ
      (origIndex_lt (xs := xs) (mask := ks) (j := j) (by simpa using hlen)
        (by simpa [filterMask] using hj))
  | _ :: _, true :: _, 0, _, _ => Nat.zero_lt_succ _
  | _ :: xs, true :: ks, j + 1, hlen, hj =>
    Nat.succ_lt_succ
      (origIndex_lt (xs := xs) (mask := ks) (j := j) (by simpa using hlen)
        (by simpa [filterMask] using hj))

/-- `origIndex mask j` locates a kept entry matching `(filterMask true xs mask)[j]?` and inverts
`keptBefore`. -/
public theorem origIndex_spec :
    ∀ {xs : List (Instr Nat)} {mask : List Bool} {j : Nat},
      mask.length = xs.length →
        j < (filterMask true xs mask).length →
        mask[origIndex mask j]? = some true ∧
          (filterMask true xs mask)[j]? = xs[origIndex mask j]? ∧
          keptBefore mask (origIndex mask j) = j
  | [], _, _, _, hj => by simp [filterMask] at hj
  | _ :: _, [], _, hlen, _ => by simp at hlen
  | _ :: _, true :: _, 0, _, _ => by simp [origIndex, filterMask, keptBefore]
  | _ :: xs, false :: ks, j, hlen, hj => by
    obtain ⟨hm, heq, hkb⟩ :=
      origIndex_spec (xs := xs) (mask := ks) (j := j) (by simpa using hlen)
        (by simpa [filterMask] using hj)
    exact ⟨hm, heq, by simpa [origIndex, keptBefore, List.take_succ_cons] using hkb⟩
  | _ :: xs, true :: ks, j + 1, hlen, hj => by
    obtain ⟨hm, heq, hkb⟩ :=
      origIndex_spec (xs := xs) (mask := ks) (j := j) (by simpa using hlen)
        (by simpa [filterMask] using hj)
    exact ⟨hm, heq, by simpa [origIndex, keptBefore, List.take_succ_cons] using hkb⟩

/-- `origIndex` is strictly increasing in the kept index. -/
public theorem origIndex_lt_succ :
    ∀ {mask : List Bool} (j : Nat), origIndex mask j < origIndex mask (j + 1)
  | [], _ => Nat.lt_succ_self _
  | false :: ks, j => Nat.succ_lt_succ (origIndex_lt_succ (mask := ks) j)
  | true :: _, 0 => Nat.zero_lt_succ _
  | true :: ks, j + 1 => Nat.succ_lt_succ (origIndex_lt_succ (mask := ks) j)

/-- `origIndex` is a left inverse to `keptBefore` on kept indices. -/
public theorem origIndex_keptBefore :
    ∀ {mask : List Bool} {i : Nat}, mask[i]? = some true → origIndex mask (keptBefore mask i) = i
  | [], _, h => by simp at h
  | true :: _, 0, _ => rfl
  | false :: _, 0, h => by cases h
  | k :: ks, i + 1, h => by
    have ih := origIndex_keptBefore (mask := ks) (i := i) h
    cases k <;> simpa [keptBefore, List.take_succ_cons, origIndex] using ih

/-- Every index strictly before `origIndex mask 0` is marked `false`. -/
private theorem origIndex_zero_false :
    ∀ {mask : List Bool} {k : Nat}, k < origIndex mask 0 → mask[k]? = some false
  | [], _, hk => by simp [origIndex] at hk
  | true :: _, _, hk => by simp [origIndex] at hk
  | false :: _, 0, _ => rfl
  | false :: ks, k + 1, hk =>
    origIndex_zero_false (mask := ks) (k := k) (by simpa [origIndex] using hk)

/-- Every index strictly between consecutive `origIndex` positions is marked `false`. -/
public theorem origIndex_gap_false :
    ∀ {mask : List Bool} {j k : Nat},
      origIndex mask j < k → k < origIndex mask (j + 1) → mask[k]? = some false
  | [], _, _, hlo, hhi => by
    simp [origIndex] at hlo hhi
    omega
  | false :: _, _, 0, hlo, _ | true :: _, 0, 0, hlo, _ | true :: _, _ + 1, 0, hlo, _ => by
    simp [origIndex] at hlo
  | false :: ks, j, k + 1, hlo, hhi =>
    origIndex_gap_false (mask := ks) (j := j) (k := k) (by simpa [origIndex] using hlo)
      (by simpa [origIndex] using hhi)
  | true :: ks, 0, k + 1, _, hhi =>
    origIndex_zero_false (mask := ks) (k := k) (by simpa [origIndex] using hhi)
  | true :: ks, j + 1, k + 1, hlo, hhi =>
    origIndex_gap_false (mask := ks) (j := j) (k := k) (by simpa [origIndex] using hlo)
      (by simpa [origIndex] using hhi)

/-- Keeping the last entry of `mask` makes `filterMask true` nonempty and places its final entry at
the end of `xs`. -/
public theorem origIndex_last :
    ∀ {xs : List (Instr Nat)} {mask : List Bool},
      mask.length = xs.length →
        mask.getLast? = some true →
        0 < (filterMask true xs mask).length ∧
          origIndex mask ((filterMask true xs mask).length - 1) + 1 = xs.length
  | [], [], _, hlast | _ :: _, [], _, hlast => by simp at hlast
  | [], _ :: _, hlen, _ | [_], _ :: _ :: _, hlen, _ | _ :: _ :: _, [_], hlen, _ => by simp at hlen
  | [_], [true], _, _ => by simp [filterMask, origIndex]
  | [_], [false], _, hlast => by simp at hlast
  | _ :: x2 :: xs, b :: b2 :: ks2, hlen, hlast => by
    obtain ⟨hne, hlastIdx⟩ :=
      origIndex_last (xs := x2 :: xs) (mask := b2 :: ks2) (by simpa using hlen)
        (by simpa using hlast)
    cases b
    · exact ⟨hne, by simpa [filterMask, origIndex] using hlastIdx⟩
    · cases hlen' : (filterMask true (x2 :: xs) (b2 :: ks2)).length with
      | zero => omega
      | succ m =>
        rw [hlen', Nat.add_sub_cancel] at hlastIdx
        rw [show (filterMask true (_ :: x2 :: xs) (true :: b2 :: ks2)).length = (m + 1) + 1
            by
            change (filterMask true (x2 :: xs) (b2 :: ks2)).length + 1 = (m + 1) + 1
            omega,
          Nat.add_sub_cancel]
        simp only [origIndex, List.length_cons] at hlastIdx ⊢
        omega

/-- Label lookup in `filterMask true` translates found positions via `keptBefore` when no label is
dropped. -/
public theorem findLabel_filterMask_true :
    ∀ {xs : List (Instr Nat)} {mask : List Bool},
      mask.length = xs.length →
        (∀ instr ∈ filterMask false xs mask, labelOf instr = none) →
        ∀ {l i : Nat},
          findLabel xs l = some i → findLabel (filterMask true xs mask) l = some (keptBefore mask i)
  | [], _, _, _, _, _, h => by simp [findLabel] at h
  | _ :: _, [], hlen, _, _, _, _ => by simp at hlen
  | x :: xs, false :: ks, hlen, noLabel, l, i, h => by
    simp only [filterMask, Bool.false_eq_true, ↓reduceIte] at noLabel ⊢
    rw [findLabel_cons, noLabel x (.head _)] at h
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp (by simpa using h)
    simpa [keptBefore, List.take_succ_cons] using
      findLabel_filterMask_true (xs := xs) (mask := ks) (by simpa using hlen)
        (fun y hy => noLabel y (.tail _ hy)) hq
  | x :: xs, true :: ks, hlen, noLabel, l, i, h => by
    simp only [filterMask, ↓reduceIte] at noLabel ⊢
    rw [findLabel_cons] at h ⊢
    split at h
    · cases h
      simp_all [keptBefore]
    · obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
      simp [*, findLabel_filterMask_true (xs := xs) (mask := ks) (by simpa using hlen) noLabel hq,
        keptBefore, List.take_succ_cons]

/-- Missing labels remain missing in `filterMask true` when no label is dropped. -/
public theorem findLabel_none_filterMask_true :
    ∀ {xs : List (Instr Nat)} {mask : List Bool},
      mask.length = xs.length →
        (∀ instr ∈ filterMask false xs mask, labelOf instr = none) →
        ∀ {l : Nat}, findLabel xs l = none → findLabel (filterMask true xs mask) l = none
  | [], _, _, _, _, _ => rfl
  | _ :: _, [], hlen, _, _, _ => by simp at hlen
  | x :: xs, false :: ks, hlen, noLabel, l, h => by
    simp only [filterMask, Bool.false_eq_true, ↓reduceIte] at noLabel ⊢
    rw [findLabel_cons, noLabel x (.head _)] at h
    exact
      findLabel_none_filterMask_true (xs := xs) (mask := ks) (by simpa using hlen)
        (fun y hy => noLabel y (.tail _ hy)) (by simpa using h)
  | x :: xs, true :: ks, hlen, noLabel, l, h => by
    simp only [filterMask, ↓reduceIte] at noLabel ⊢
    rw [findLabel_cons] at h ⊢
    split at h <;> try cases h
    simp [*,
      findLabel_none_filterMask_true (xs := xs) (mask := ks) (by simpa using hlen) noLabel
          (by simpa using h)]

/-- Validated liveness information covers every use of `instr` and propagates successor liveness
across `instr`. -/
public theorem checkLiveValid_at {code : List (Instr Nat)} {live : List (List Nat)}
    (ok : checkLiveValid code live = true) {pc : Nat} {instr : Instr Nat}
    (h : code[pc]? = some instr) :
    (∀ x ∈ usesOf instr, x ∈ liveAt live pc) ∧
      (∀ q ∈ successors code pc instr,
        ∀ x ∈ liveAt live q, x ∈ defsOf instr ∨ x ∈ liveAt live pc) := by
  simp only [checkLiveValid, Bool.and_eq_true, List.all_eq_true] at ok
  have hAt := ok.2 (instr, pc) (List.mem_iff_getElem?.mpr ⟨pc, by simp [List.getElem?_zipIdx, h]⟩)
  simp only [Bool.or_eq_true] at hAt
  exact ⟨fun x hx => by simpa using hAt.1 x hx, fun q hq x hx => by simpa using hAt.2 q hq x hx⟩

end Millipede.Backend.LicmCheck
