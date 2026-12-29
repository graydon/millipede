module

public import Millipede.Backend.LinStep
public import Millipede.Backend.Pipeline.Opt

/-!
# Loop unrolling: syntax, rewriting and checker

`UnrollCore` defines the constant-bound loop pattern matched in Lin after `ConstFold`, the
rewriter `unrollCode`, and the validator `checkUnroll` along with parser and checker-shape
soundness lemmas.
-/

namespace Millipede.Backend.Unroll

open Millipede.Lin

/-! ## Caps and loop patterns -/

/-- The largest trip count a loop may have to be unrolled. -/
public abbrev maxTripCount : Nat :=
  16

/-- The largest number of non-tick body instructions a loop may have to be unrolled. -/
public abbrev maxBodyInstrs : Nat :=
  64

/-- The largest expanded non-tick body size (`count * bodyNonTick`) for one unrolled loop. -/
public abbrev maxLoopExpanded : Nat :=
  640

/-- The maximum total number of instructions unrolling may add to a function. -/
public abbrev maxTotalGrowth : Nat :=
  1024

/-- The labels defined in a list of instructions, in order. -/
@[expose]
public def labelsOf (code : List (Instr Nat)) : List Nat :=
  code.filterMap Backend.labelOf

/-- The labels an instruction may jump to. -/
@[expose]
public def jumpTargetsInstr : Instr Nat → List Nat
  | .jmp l | .jnz _ l | .jcmp _ _ _ l => [l]
  | _ => []

/-- All jump targets appearing in a code slice, in order. -/
@[expose]
public def jumpTargets (code : List (Instr Nat)) : List Nat :=
  code.flatMap jumpTargetsInstr

/-- Apply `f` to every label defined or targeted by an instruction. -/
public abbrev renameInstrLabels (f : Nat → Nat) : Instr Nat → Instr Nat :=
  Backend.mapInstrLabels f

/-- A constant-bound loop slice in Lin after the branch pass: initialization, guard, body and
exit label. All fields are data. -/
public structure Loop where
  /-- optional register holding the constant upper bound -/
  bound : Option Nat
  /-- loop counter slot incremented by one on each iteration -/
  counter : Nat
  /-- temporary slot receiving the guard comparison result -/
  test : Nat
  /-- initial constant value of the loop counter -/
  lo : Nat
  /-- exclusive upper bound tested by the loop guard -/
  hi : Nat
  /-- label at the loop header -/
  lHead : Nat
  /-- label at the entry of the loop body -/
  lThen : Nat
  /-- optional intermediate join label between the guard and body -/
  lAfter : Option Nat
  /-- label immediately following the loop back-edge -/
  lExit : Nat
  /-- instructions forming the loop body between the guard and increment -/
  body : List (Instr Nat)
  deriving DecidableEq, Repr

/-- The bound operand tested by the loop guard. -/
@[expose]
public def Loop.boundOp (lp : Loop) : Operand Nat :=
  match lp.bound with
  | some b => .loc b
  | none => .imm lp.hi

/-- The initialization instructions of `lp`. -/
@[expose]
public def Loop.initInstrs (lp : Loop) : List (Instr Nat) :=
  (match lp.bound with
    | some b => [.mov b (.imm lp.hi)]
    | none => []) ++
    [.mov lp.counter (.imm lp.lo)]

/-- The guard instructions of `lp`. -/
@[expose]
public def Loop.guardInstrs (lp : Loop) : List (Instr Nat) :=
  [.label lp.lHead, .bin lp.test .ult (.loc lp.counter) lp.boundOp,
      .jcmp .ult (.loc lp.counter) lp.boundOp lp.lThen, .jmp lp.lExit] ++
    match lp.lAfter with
    | some la => [.jmp la, .label lp.lThen, .label la]
    | none => [.label lp.lThen]

/-- The step instructions at the end of `lp`'s body. -/
@[expose]
public def Loop.stepInstrs (lp : Loop) : List (Instr Nat) :=
  [.bin lp.counter .add (.loc lp.counter) (.imm 1), .jmp lp.lHead]

/-- The full instruction sequence of `lp` (ending just before `.label lp.lExit`). -/
@[expose]
public def Loop.toInstrs (lp : Loop) : List (Instr Nat) :=
  lp.initInstrs ++ lp.guardInstrs ++ lp.body ++ lp.stepInstrs

/-- Split at the first matching loop back-edge followed immediately by `.label lExit`. -/
@[expose]
public def splitLoopEnd (counter lHead lExit : Nat) :
    List (Instr Nat) → Option (List (Instr Nat) × List (Instr Nat))
  | [] => none
  | i :: rest =>
    let fallback := (splitLoopEnd counter lHead lExit rest).map fun (b, p) => (i :: b, p)
    match i, rest with
    | .bin c1 .add (.loc c2) (.imm 1), .jmp lh :: .label le :: tail =>
      if c1 == counter && c2 == counter && lh == lHead && le == lExit then
        some ([], .label le :: tail)
      else fallback
    | _, _ => fallback

/-- Parse the guard tail, body and exit label of a constant-bound loop. -/
@[expose]
public def parseAfterInit (bound : Option Nat) (counter test lo hi lHead : Nat)
    (boundOp : Operand Nat) : List (Instr Nat) → Option (Loop × List (Instr Nat))
  |
  .jcmp .ult (.loc c2) bop2 lThen ::
      .jmp lExit :: .jmp la :: .label lThen2 :: .label la2 :: after =>
    if c2 == counter && bop2 == boundOp && lThen2 == lThen && la2 == la then
      (splitLoopEnd counter lHead lExit after).map fun (body, post) =>
        ({ bound, counter, test, lo, hi, lHead, lThen, lAfter := some la, lExit, body }, post)
    else none
  | .jcmp .ult (.loc c2) bop2 lThen :: .jmp lExit :: .label lThen2 :: after =>
    if c2 == counter && bop2 == boundOp && lThen2 == lThen then
      (splitLoopEnd counter lHead lExit after).map fun (body, post) =>
        ({ bound, counter, test, lo, hi, lHead, lThen, lAfter := none, lExit, body }, post)
    else none
  | _ => none

/-- Try to match a constant-bound loop at the front of `code`. -/
@[expose]
public def parseLoop : List (Instr Nat) → Option (Loop × List (Instr Nat))
  |
  .mov b (.imm hi) ::
      .mov counter (.imm lo) :: .label lHead :: .bin test .ult (.loc c1) (.loc b1) :: rest =>
    if c1 == counter && b1 == b then parseAfterInit (some b) counter test lo hi lHead (.loc b) rest
    else none
  | .mov counter (.imm lo) :: .label lHead :: .bin test .ult (.loc c1) (.imm hi) :: rest =>
    if c1 == counter then parseAfterInit none counter test lo hi lHead (.imm hi) rest else none
  | _ => none

/-- Header fields parsed from the initialization and guard prefix before `parseAfterInit`. All
fields are data. -/
private structure InitHeader where
  /-- optional register holding the constant upper bound -/
  bound : Option Nat
  /-- loop counter slot -/
  counter : Nat
  /-- guard comparison destination slot -/
  test : Nat
  /-- initial constant counter value -/
  lo : Nat
  /-- constant upper bound -/
  hi : Nat
  /-- loop header label -/
  lHead : Nat

/-- The guard bound operand determined by `hdr`. -/
private def InitHeader.boundOp (hdr : InitHeader) : Operand Nat :=
  match hdr.bound with
  | some b => .loc b
  | none => .imm hdr.hi

/-- Decomposition produced by `parseAfterInit` when it matches a loop. All fields are proofs. -/
private structure AfterInitOut (hdr : InitHeader) (rest : List (Instr Nat)) (lp : Loop)
    (post : List (Instr Nat)) : Prop where
  /-- the guard prefix and `rest` reconstruct the parsed guard, body, step, and suffix -/
  codeEq :
    [.label hdr.lHead, .bin hdr.test .ult (.loc hdr.counter) hdr.boundOp] ++ rest =
      lp.guardInstrs ++ lp.body ++ lp.stepInstrs ++ post
  /-- the parsed bound slot matches `hdr.bound` -/
  boundEq : lp.bound = hdr.bound
  /-- the parsed counter slot matches `hdr.counter` -/
  counterEq : lp.counter = hdr.counter
  /-- the parsed test slot matches `hdr.test` -/
  testEq : lp.test = hdr.test
  /-- the parsed lower bound matches `hdr.lo` -/
  loEq : lp.lo = hdr.lo
  /-- the parsed upper bound matches `hdr.hi` -/
  hiEq : lp.hi = hdr.hi
  /-- the parsed header label matches `hdr.lHead` -/
  lHeadEq : lp.lHead = hdr.lHead
  /-- the remaining suffix begins with `lp.lExit` -/
  hasExit : ∃ tail, post = .label lp.lExit :: tail

/-- A successful `splitLoopEnd` splits `xs` around the back-edge before `.label lExit`. -/
private theorem splitLoopEnd_eq {counter lHead lExit : Nat} {xs body post : List (Instr Nat)}
    (h : splitLoopEnd counter lHead lExit xs = some (body, post)) :
    xs = body ++ [.bin counter .add (.loc counter) (.imm 1), .jmp lHead] ++ post ∧
      ∃ tail, post = .label lExit :: tail := by
  induction xs generalizing body post with
  | nil => simp [splitLoopEnd] at h
  | cons i rest ih =>
    unfold splitLoopEnd at h
    have hfb :
      Option.map (fun (b, p) => (i :: b, p)) (splitLoopEnd counter lHead lExit rest) =
          some (body, post) →
        i :: rest = body ++ [.bin counter .add (.loc counter) (.imm 1), .jmp lHead] ++ post ∧
          ∃ tail, post = .label lExit :: tail :=
      fun hm => by
      obtain ⟨pair, hp, hEq⟩ := Option.map_eq_some_iff.mp hm
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
      exact ⟨by simp [(ih hp).1], (ih hp).2⟩
    split at h
    · split at h
      · rename_i hcond
        cases h
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        refine ⟨by simp [hcond], _, by rw [hcond.2]⟩
      · exact hfb h
    · exact hfb h

/-- A successful `parseAfterInit` reconstructs the guard, body, step, and exit suffix. -/
private theorem parseAfterInit_eq {hdr : InitHeader} {rest : List (Instr Nat)} {lp : Loop}
    {post : List (Instr Nat)}
    (h :
      parseAfterInit hdr.bound hdr.counter hdr.test hdr.lo hdr.hi hdr.lHead hdr.boundOp rest =
        some (lp, post)) :
    AfterInitOut hdr rest lp post := by
  unfold parseAfterInit at h
  split at h <;> (try simp at h)
  all_goals
    have hcond := h.1
    obtain ⟨b, hp, hlp⟩ := h.2
    subst hlp
    obtain ⟨hsplit, tail, rfl⟩ := splitLoopEnd_eq hp
    refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, tail, rfl⟩
    simp [Loop.guardInstrs, Loop.stepInstrs, Loop.boundOp, InitHeader.boundOp, hcond, hsplit,
      List.append_assoc]

/-- A successful `parseLoop` splits `code` into `lp.toInstrs` followed by a suffix starting at
`lp.lExit`. -/
public theorem parseLoop_eq {code : List (Instr Nat)} {lp : Loop} {post : List (Instr Nat)}
    (h : parseLoop code = some (lp, post)) :
    code = lp.toInstrs ++ post ∧ ∃ tail, post = .label lp.lExit :: tail := by
  unfold parseLoop at h
  split at h <;> (try simp at h)
  · rename_i b hi counter lo lHead test c1 b1 rest
    obtain ⟨hcond, hp⟩ := h
    obtain ⟨rfl, rfl⟩ := hcond
    have out := parseAfterInit_eq (hdr := ⟨some b1, c1, test, lo, hi, lHead⟩) hp
    refine ⟨?_, out.hasExit⟩
    simpa [Loop.toInstrs, Loop.initInstrs, InitHeader.boundOp, out.boundEq, out.counterEq, out.loEq,
      out.hiEq, List.append_assoc] using out.codeEq
  · rename_i counter lo lHead test c1 hi rest
    obtain ⟨rfl, hp⟩ := h
    have out := parseAfterInit_eq (hdr := ⟨none, c1, test, lo, hi, lHead⟩) hp
    refine ⟨?_, out.hasExit⟩
    simpa [Loop.toInstrs, Loop.initInstrs, InitHeader.boundOp, out.boundEq, out.counterEq, out.loEq,
      out.hiEq, List.append_assoc] using out.codeEq

/-- A parsed loop consumes at least one instruction, so `post` is strictly shorter than `code`. -/
public theorem parseLoop_length_lt {code : List (Instr Nat)} {lp : Loop} {post : List (Instr Nat)}
    (h : parseLoop code = some (lp, post)) : post.length < code.length := by
  obtain ⟨rfl, _⟩ := parseLoop_eq h
  simp [Loop.toInstrs, Loop.initInstrs, Loop.guardInstrs, Loop.stepInstrs]
  omega

/-! ## Safety and unrolling -/

/-- The guard slots `lp` uses internally and hides from the body and surroundings. -/
@[expose]
public def guardRegs (lp : Loop) : List Nat :=
  [lp.test] ++ lp.bound.toList

/-- All slots owned by `lp`, combining the counter and its guard slots. -/
@[expose]
public def scratch (lp : Loop) : List Nat :=
  lp.counter :: guardRegs lp

/-- Internal control labels introduced by `lp`'s guard. -/
@[expose]
public def loopLabels (lp : Loop) : List Nat :=
  [lp.lHead, lp.lThen] ++ lp.lAfter.toList

/-- Whether `body` contains a backward jump to an earlier label defined in `body`. -/
@[expose]
public def hasBackEdge (body : List (Instr Nat)) : Bool :=
  go [] body
where go (seen : List Nat) : List (Instr Nat) → Bool
    | [] => false
    | .label l :: rest => go (l :: seen) rest
    | i :: rest => (jumpTargetsInstr i).any (seen.contains ·) || go seen rest

/-- Check that `lp` is safely isolated from `done`, `post` and its own body, and fits `width`. -/
@[expose]
public def loopSafeOk (width : Nat) (done : List (Instr Nat)) (lp : Loop)
    (post : List (Instr Nat)) : Bool :=
  let gr := guardRegs lp
  let sc := scratch lp
  let ll := loopLabels lp
  let internal := labelsOf lp.body
  decide (lp.lo < 2 ^ width ∧ lp.hi < 2 ^ width) && decide (lp.counter ≠ lp.test) &&
    (match lp.bound with
    | some b => decide (b ≠ lp.counter ∧ b ≠ lp.test)
    | none => true) &&
    (lp.body.all fun i =>
      (match i with
        | .call _ _ _ _ => false
        | _ => true) &&
        (Backend.usesOf i).all (fun r => decide (r ∉ gr)) &&
        (Backend.defsOf i).all (fun r => decide (r ∉ sc)) &&
        (jumpTargetsInstr i).all (fun t => decide (t ∉ ll))) &&
    ((done ++ post).all fun i =>
      (Backend.usesOf i).all (fun r => decide (r ∉ sc)) &&
        (jumpTargetsInstr i).all (fun t => decide (t ∉ ll ∧ t ∉ internal)))

/-- Semantic isolation conditions checked by `loopSafeOk`. All fields are proofs. -/
public structure LoopSafe (width : Nat) (pre : List (Instr Nat)) (lp : Loop)
    (post : List (Instr Nat)) : Prop where
  /-- the initial counter fits in `width` bits -/
  loLt : lp.lo < 2 ^ width
  /-- the exclusive upper bound fits in `width` bits -/
  hiLt : lp.hi < 2 ^ width
  /-- the counter slot and guard test slot are distinct -/
  counterNeTest : lp.counter ≠ lp.test
  /-- any bound slot is distinct from both the counter and guard test slots -/
  boundNe : ∀ b, lp.bound = some b → b ≠ lp.counter ∧ b ≠ lp.test
  /-- the loop body contains no call instructions -/
  bodyNoCall :
    ∀ i ∈ lp.body,
      match i with
      | .call _ _ _ _ => False
      | _ => True
  /-- no body instruction reads a guard slot -/
  bodyUses : ∀ i ∈ lp.body, ∀ r ∈ Backend.usesOf i, r ∉ guardRegs lp
  /-- no body instruction writes a loop scratch slot -/
  bodyDefs : ∀ i ∈ lp.body, ∀ r ∈ Backend.defsOf i, r ∉ scratch lp
  /-- no body instruction jumps to an internal guard label -/
  bodyJumps : ∀ i ∈ lp.body, ∀ t ∈ jumpTargetsInstr i, t ∉ loopLabels lp
  /-- no surrounding instruction reads a loop scratch slot -/
  outerUses : ∀ i ∈ pre ++ post, ∀ r ∈ Backend.usesOf i, r ∉ scratch lp
  /-- no surrounding instruction jumps into the loop guard or body -/
  outerJumps : ∀ i ∈ pre ++ post, ∀ t ∈ jumpTargetsInstr i, t ∉ loopLabels lp ∧ t ∉ labelsOf lp.body

/-- A passing `loopSafeOk` check implies the semantic `LoopSafe` conditions. -/
public theorem loopSafeOk_sound {width : Nat} {pre : List (Instr Nat)} {lp : Loop}
    {post : List (Instr Nat)} (h : loopSafeOk width pre lp post = true) :
    LoopSafe width pre lp post := by
  simp only [loopSafeOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine
    { loLt := by simp [h]
      hiLt := by simp [h]
      counterNeTest := by simp [h]
      boundNe := fun b hbeq => by
        have hb := h.1.1.2
        rw [hbeq] at hb
        simpa using hb
      bodyNoCall := fun i hi => by
        have hbi := h.1.2 i hi
        cases i <;> simp_all
      bodyUses := fun i hi r hr => by simp [h.1.2 i hi, hr]
      bodyDefs := fun i hi r hr => by simp [h.1.2 i hi, hr]
      bodyJumps := fun i hi t ht => by simp [h.1.2 i hi, ht]
      outerUses := fun i hi r hr => by simp [h.2 i hi, hr]
      outerJumps := fun i hi t ht => by simp [h.2 i hi, ht] }

/-- Map labels in `internal` to `base + idx`, keeping external labels unchanged. -/
@[expose]
public def renameForBase (internal : List Nat) (base l : Nat) : Nat :=
  match internal.idxOf? l with
  | some idx => base + idx
  | none => l

/-- Emit iterations `k .. k + rem - 1` of `lp` with fresh labels starting at `fresh`. -/
@[expose]
public def unrollFromIter (lp : Loop) (internal : List Nat) (fresh k : Nat) : Nat → List (Instr Nat)
  | 0 => []
  | rem + 1 =>
    let f := renameForBase internal (fresh + k * internal.length)
    .mov lp.counter (.imm (lp.lo + k)) :: lp.body.map (renameInstrLabels f) ++
      unrollFromIter lp internal fresh (k + 1) rem

/-- Count instructions other than `tick` in a list. -/
@[expose]
public def nonTickCount (code : List (Instr Nat)) : Nat :=
  (code.filter fun
      | .tick _ => false
      | _ => true).length

/-- Unroll eligible constant-bound loops in `xs` given previously scanned code `done`. -/
@[expose]
public def unrollScan (width fresh extraUsed : Nat) (done xs : List (Instr Nat)) :
    List (Instr Nat) :=
  match xs with
  | [] => []
  | i :: rest =>
    match _hParse : parseLoop (i :: rest) with
    | some (lp, post) =>
      let count := lp.hi - lp.lo
      let nonTick := nonTickCount lp.body
      let expanded := count * (lp.body.length + 1)
      let added := if expanded > lp.toInstrs.length then expanded - lp.toInstrs.length else 0
      let ok :=
        count ≤ maxTripCount && nonTick ≤ maxBodyInstrs && count * nonTick ≤ maxLoopExpanded &&
          extraUsed + added ≤ maxTotalGrowth &&
          !hasBackEdge lp.body &&
          loopSafeOk width done lp post
      if ok then
        let internal := labelsOf lp.body
        let unrolled := unrollFromIter lp internal fresh 0 count
        let fresh' := fresh + count * internal.length
        unrolled ++ unrollScan width fresh' (extraUsed + added) (done ++ unrolled) post
      else i :: unrollScan width fresh extraUsed (done ++ [i]) rest
    | none => i :: unrollScan width fresh extraUsed (done ++ [i]) rest
termination_by xs.length
decreasing_by
  · exact parseLoop_length_lt _hParse
  · simp_all
  · simp_all

/-- Unroll small loops with constant bounds in `code` for word width `width`. -/
@[expose]
public def unrollCode (width : Nat) (code : List (Instr Nat)) : List (Instr Nat) :=
  if !(labelsOf code).Nodup then code
  else
    let fresh := (labelsOf code ++ jumpTargets code).foldl max 0 + 1
    unrollScan width fresh 0 [] code

/-! ## Validation -/

/-- `UnrollBody lp k f slice` says `slice` is iteration `k` of `lp` with internal labels
renamed by `f`, leaving labels outside `labelsOf lp.body` unchanged. -/
@[expose]
public def UnrollBody (lp : Loop) (k : Nat) (f : Nat → Nat) (slice : List (Instr Nat)) : Prop :=
  slice = .mov lp.counter (.imm (lp.lo + k)) :: lp.body.map (renameInstrLabels f) ∧
    (∀ l, l ∉ labelsOf lp.body → f l = l) ∧ ((labelsOf lp.body).map f).Nodup

/-- `UnrollTail lp k count xs` holds when `xs` is the concatenation of iterations `k .. count - 1`
of `lp`. -/
public inductive UnrollTail (lp : Loop) : Nat → Nat → List (Instr Nat) → Prop where
  | done (k count : Nat) (h : count ≤ k) : UnrollTail lp k count []
  |
  more {k count : Nat} {f : Nat → Nat} {body rest : List (Instr Nat)} (h : k < count)
    (hb : UnrollBody lp k f body) (hr : UnrollTail lp (k + 1) count rest) :
    UnrollTail lp k count (body ++ rest)

/-- Check that `xs` consists of iterations `k .. count - 1` of `lp`. -/
@[expose]
public def checkUnrollTail (lp : Loop) (k count : Nat) (xs : List (Instr Nat)) :
    Except String Unit :=
  if _hk : count ≤ k then
    if xs == [] then .ok () else .error "trailing instructions in unrolled loop"
  else
    match xs with
    | .mov c (.imm v) :: tail =>
      if _hcv : c = lp.counter ∧ v = lp.lo + k ∧ lp.body.length ≤ tail.length then
        let bodySlice := tail.take lp.body.length
        let rest := tail.drop lp.body.length
        let internal := labelsOf lp.body
        let pairs := internal.zip (labelsOf bodySlice)
        let f : Nat → Nat := fun l =>
          if l ∈ internal then (pairs.find? (·.1 == l)).map (·.2) |>.getD l else l
        if _hb : bodySlice = lp.body.map (renameInstrLabels f) then
          if _hnodup : ((labelsOf lp.body).map f).Nodup then checkUnrollTail lp (k + 1) count rest
          else .error "duplicate internal labels in unrolled iteration"
        else .error "body mismatch in unrolled iteration"
      else .error "bad counter or length in unrolled iteration"
    | _ => .error "missing counter assignment in unrolled iteration"
termination_by count - k

/-- A passing `checkUnrollTail` check establishes the inductive `UnrollTail` specification. -/
public theorem checkUnrollTail_sound {lp : Loop} {k count : Nat} {xs : List (Instr Nat)}
    (h : checkUnrollTail lp k count xs = .ok ()) : UnrollTail lp k count xs := by
  unfold checkUnrollTail at h
  dsimp only at h
  split at h
  · rename_i hk
    split at h <;> (try contradiction)
    rename_i heq
    rw [beq_iff_eq.mp heq]
    exact .done k count hk
  · rename_i hk
    have hlt : k < count := Nat.lt_of_not_ge hk
    iterate 4 (split at h <;> try contradiction)
    rename_i c v tail hcv hb hnodup
    obtain ⟨rfl, rfl, _⟩ := hcv
    have heq :
      Instr.mov lp.counter (.imm (lp.lo + k)) :: tail =
        (.mov lp.counter (.imm (lp.lo + k)) :: tail.take lp.body.length) ++
          tail.drop lp.body.length := by
      simp [List.cons_append]
    rw [heq]
    exact .more hlt ⟨congrArg _ hb, fun l hl => by simp [hl], hnodup⟩ (checkUnrollTail_sound h)
termination_by count - k

/-- Check that `unrolled` is a valid unrolling of `lp` surrounded by `done` and `post`. -/
@[expose]
public def checkLoopStep (width : Nat) (done : List (Instr Nat)) (lp : Loop)
    (post unrolled : List (Instr Nat)) : Except String Unit :=
  if _hsafe : loopSafeOk width done lp post = true then
    let oldLabels := labelsOf (done ++ lp.toInstrs ++ post)
    let oldTargets := jumpTargets (done ++ lp.toInstrs ++ post)
    if _hnodup : (labelsOf unrolled).Nodup then
      if _hfresh : ∀ l' ∈ labelsOf unrolled, l' ∉ oldLabels ∧ l' ∉ oldTargets then
        checkUnrollTail lp 0 (lp.hi - lp.lo) unrolled
      else .error "unrolled label collides with existing label or target"
    else .error "unrolled code has duplicate labels"
  else .error "loop is not isolated for unrolling"

/-- Check `oldRest` against `newRest` given already-verified prefix `done`. -/
@[expose]
public def checkFrom (width : Nat) (done oldRest newRest : List (Instr Nat)) : Except String Unit :=
  match oldRest, newRest with
  | [], [] => .ok ()
  | [], _ :: _ => .error "extra instructions after loop unrolling"
  | _ :: _, [] => .error "missing instructions after loop unrolling"
  | oi :: oldTail, ni :: newTail =>
    let stepHead : Except String Unit :=
      if oi == ni then checkFrom width (done ++ [oi]) oldTail newTail
      else .error "instruction mismatch during unrolling validation"
    match _hParse : parseLoop (oi :: oldTail) with
    | some (lp, post) =>
      let uLen := (lp.hi - lp.lo) * (lp.body.length + 1)
      if uLen ≤ newRest.length && newRest[uLen]? == some (.label lp.lExit) then
        let unrolled := newRest.take uLen
        let newPost := newRest.drop uLen
        match checkLoopStep width done lp post unrolled with
        | .ok () => checkFrom width (done ++ unrolled) post newPost
        | .error _ => stepHead
      else stepHead
    | none => stepHead
termination_by oldRest.length
decreasing_by
  · simp_all
  · exact parseLoop_length_lt _hParse

/-- Validate that `code'` is a sound unrolling of `fn.code` for word width `width`. -/
@[expose]
public def checkUnroll (width : Nat) (fn : Fn Nat) (code' : List (Instr Nat)) :
    Except String Unit :=
  if code' == fn.code then .ok ()
  else
    if !(labelsOf fn.code).Nodup then .error "the function defines duplicate labels"
    else checkFrom width [] fn.code code'

end Millipede.Backend.Unroll
